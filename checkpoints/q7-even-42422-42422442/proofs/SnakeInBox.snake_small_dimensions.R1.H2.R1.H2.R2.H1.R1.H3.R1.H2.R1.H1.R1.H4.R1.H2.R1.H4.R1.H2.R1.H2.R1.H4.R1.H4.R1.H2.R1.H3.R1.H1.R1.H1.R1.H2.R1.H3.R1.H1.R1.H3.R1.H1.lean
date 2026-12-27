import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s16770 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 1044939576281907208) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 97318390292621) (lf 679955) (lf 3318163)) (node (node (lf 95117487743115) (lf 765702107344224292) (lf 95117487743115) (lf 95117487743115)) (lf 101717107957927) (lf 2056403) (lf 8264952076524132401176)) (node (node (lf 5704687637) (lf 7010591507102250238000) (lf 5704687637) (lf 5704687637)) (lf 105015911309471) (lf 16846266603) (lf 1638472)) (node (lf 8191075032088930599054) (lf 13758980235) (lf 17114816755) (lf 123159530176596))) (node (node (node (lf 13221601413) (lf 1098966279404814348) (lf 13221601413) (lf 13221601413)) (lf 532529) (lf 729111) (lf 3449251)) (node (node (lf 113809185431687) (lf 855780696961564720) (lf 113809185431687) (lf 113809185431687)) (lf 3825655861) (lf 794719) (lf 98966650126366)) (node (lf 1677910023) (lf 106115288670369) (lf 130307833036972) (lf 9371765743541136310324)) (node (lf 1008894837821472912) (lf 8117504253868195217548) (lf 2080960) (lf 122606553661476))) (node (node (node (lf 1677860873) (lf 7674638245168773726220) (lf 1677860873) (lf 1677860873)) (lf 1089973376486105234) (lf 2023575) (lf 8264852992934283558928)) (node (node (lf 10035389090457605750796) (lf 1044926384021225508) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106115288703129) (lf 8302034753247350751392) (lf 116558836432926)) (node (lf 10330573028832560988168) (lf 1026937276696404100) (lf 16577896691) (lf 7527109351664846848054)) (node (lf 126456052375686) (lf 8191291231262545068174) (lf 3522841) (lf 1004399485335765034))) (node (node (node (lf 900803498022609028) (lf 792721505279934484) (lf 900803498022609028) (lf 900803498022609028)) (lf 134702322573477) (lf 15101272265) (lf 123154966773776)) (node (node (lf 114910844690577) (lf 1071984265669754916) (lf 114910844690577) (lf 114910844690577)) (lf 483373) (lf 16443547845) (lf 105565330604086)) (node (lf 253979) (lf 114912455614601) (lf 2023543) (lf 8265069188806141919290)) (node (lf 128655344107691) (lf 53331750363153) (lf 3408201) (lf 6789032397843495747592)))) (node (node (node (node (lf 1138823) (lf 6272559594774731063308) (lf 1138823) (lf 1138823)) (lf 130303739125901) (lf 1744981) (lf 3473761)) (node (node (lf 112709673787525) (lf 882795697656070180) (lf 112709673787525) (lf 112709673787525)) (lf 101717107859607) (lf 2056347) (lf 7600878297068635340824)) (node (node (lf 99516071190661) (lf 8707800048277673082928) (lf 99516071190661) (lf 99516071190661)) (lf 1144019871287689398) (lf 16040943819) (lf 123159127523406)) (node (lf 8191210140077751713934) (lf 42336231399437) (lf 16846250171) (lf 1004399483054063624))) (node (node (node (lf 7231862348606289805445) (lf 6789140486433576091660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12886352044) (lf 974871) (lf 3416479)) (node (node (lf 711647915559436422) (lf 855785095008075832) (lf 711647915559436422) (lf 711647915559436422)) (lf 466999) (lf 1843423) (lf 113260301500446)) (node (lf 10671562903) (lf 869299194036617376) (lf 140203773485263) (lf 7527136372163099492404)) (node (lf 10773348927599370608644) (lf 8707854109071898083468) (lf 3514795) (lf 1004393987374891044))) (node (node (node (lf 84122371432583) (lf 1044936278015410188) (lf 84122371432583) (lf 84122371432583)) (lf 3557187605) (lf 5973385289) (lf 109960827043856)) (node (node (lf 88520417992841) (lf 1044928583044513828) (lf 88520417992841) (lf 88520417992841)) (lf 4228341803) (lf 1925351) (lf 105564659515436)) (node (lf 101715094462601) (lf 13893181639) (lf 16846315699) (lf 8265060179407863906358)) (node (lf 2617548809) (lf 53331750412365) (lf 3440927) (lf 950367284923760682))) (node (node (node (lf 11476770955) (lf 6567779561946705330196) (lf 11476770955) (lf 11476770955)) (lf 134702591025301) (lf 1007699) (lf 86871619387416)) (node (node (lf 7674638256168252850316) (lf 1044931881713664038) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1564735) (lf 16577798375) (lf 139650191573046)) (node (lf 10671579275) (lf 128106595131529) (lf 17114783987) (lf 139650460008506)) (node (lf 1417261) (lf 114912858316945) (lf 3359055) (lf 792721504474628104)))) (node (node (node (node (lf 4630618117) (lf 747685508469276684) (lf 4630618117) (lf 4630618117)) (lf 130303739076749) (lf 102762974726248130400632852) (lf 3375473)) (node (node (lf 918828891648401546) (lf 127554490204198) (lf 918828891648401546) (lf 918828891648401546)) (lf 7010591510958326464662) (lf 794717) (lf 109961363914776)) (node (node (lf 810731505810817156) (lf 9002839868166017318962) (lf 810731505810817156) (lf 810731505810817156)) (lf 4362543153) (lf 9224444023324234301610) (lf 139652204838996)) (node (lf 106113677910161) (lf 100344827939109294114947084) (lf 14093884496544902398014) (lf 950356287794053132))) (node (node (node (lf 11208302727) (lf 1044926382410612748) (lf 11208302727) (lf 11208302727)) (lf 102816619602099) (lf 2023641) (lf 3441023)) (node (node (lf 927828394254614662) (lf 1071957877122252856) (lf 927828394254614662) (lf 927828394254614662)) (lf 466997) (lf 1843297) (lf 7822230222052832739358)) (node (lf 12282159251) (lf 117111747322053) (lf 131407344877774) (lf 8265060178308352278580)) (node (lf 125356406571173) (lf 100949364644900102929432590) (lf 3457297) (lf 1004399484933111844))) (node (node (node (lf 110510650499205) (lf 8707800028486463782924) (lf 110510650499205) (lf 110510650499205)) (lf 7852204085) (lf 794713) (lf 98965710602256)) (node (node (lf 88520417976457) (lf 8707655926492527198244) (lf 88520417976457) (lf 88520417976457)) (lf 855786745484361882) (lf 6778560549) (lf 102266661453876)) (node (lf 101715094446217) (lf 1035941177416278150) (lf 134706483601589) (lf 123157516910646)) (node (lf 3825606693) (lf 44535523123217) (lf 3309861) (lf 1071972721200316458))) (node (node (node (lf 13624270987) (lf 6494019607249497178132) (lf 13624270987) (lf 13624270987)) (lf 1098979476296319124) (lf 104576584825608356753915930) (lf 102264782405656)) (node (node (lf 10403094675) (lf 7231916403891613597738) (lf 10403094675) (lf 10403094675)) (lf 69823216705567) (lf 16040911015) (lf 116560715481146)) (node (lf 837756402512576650) (lf 7969930299079227113608) (lf 16577781943) (lf 112163608428616)) (node (lf 7315234859) (lf 123709085556937) (lf 3539279) (lf 1062937482117349384)))) (node (node (node (node (lf 11074084997) (lf 855771899526365196) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907596) (lf 9003002018649834406036) (lf 3252619)) (node (node (lf 43432789811215) (lf 828755800662409258) (lf 43432789811215) (lf 43432789811215)) (lf 9076653869361651826838) (lf 15101305045) (lf 8265096191712208519192)) (node (node (lf 954862087049461892) (lf 1062977069367787600) (lf 954862087049461892) (lf 954862087049461892)) (lf 12953575609) (lf 130307497500845) (lf 6863008549512073887796)) (node (lf 123705863905425) (lf 130306155323533) (lf 17114718399) (lf 950352989795991572))) (node (node (node (lf 11208417415) (lf 1044928581433901068) (lf 11208417415) (lf 11208417415)) (lf 102816619585683) (lf 1728663) (lf 6715299469142098378768)) (node (node (lf 44531361898509) (lf 129757942644844) (lf 44531361898509) (lf 44531361898509)) (lf 466969) (lf 1585320401457348688) (lf 109961766567966)) (node (lf 10330428896601853558792) (lf 125908377247941) (lf 7449976881) (lf 9371900851529957670964)) (node (lf 1368103) (lf 113813078204559) (lf 3408153) (lf 950352991003951142))) (node (node (node (lf 7379382255801213173892) (lf 792721504877281294) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101716973740197) (lf 729113) (lf 105562780467216)) (node (node (lf 114910844559501) (lf 8707691955289546227748) (lf 114910844559501) (lf 114910844559501)) (lf 1126002723126591642) (lf 15638241445) (lf 123157382692916)) (node (lf 7969822190145161576596) (lf 12101460473106039095304) (lf 134706416484532) (lf 8265042167208377647162)) (node (lf 1333091880531165192) (lf 6510223437) (lf 3375425) (lf 1062972119417978928))) (node (node (node (lf 1155085) (lf 9002812830075578630164) (lf 1155085) (lf 1155085)) (lf 31339772796967) (lf 2056413) (lf 123155503644696)) (node (node (lf 1220629) (lf 1044936280028676138) (lf 1220629) (lf 1220629)) (lf 140200686117051) (lf 15638249700) (lf 1572928)) (node (lf 10551960965571011592206) (lf 8560262142083443753096) (lf 1693418338862694456) (lf 113263388508236)) (node (lf 3020201997) (lf 1008921229322191048) (lf 3424599) (lf 1044928581165465608))))) (node (node (node (node (node (lf 1106053) (lf 1062977064535949320) (lf 1106053) (lf 1106053)) (lf 130304007577771) (lf 1745107) (lf 3375457)) (node (node (lf 112709673787531) (lf 792723705108496420) (lf 112709673787531) (lf 112709673787531)) (lf 101717107957911) (lf 1728667) (lf 98966247473176)) (node (node (lf 99516071190675) (lf 1044936280431329328) (lf 99516071190675) (lf 99516071190675)) (lf 140200551866551) (lf 15906726091) (lf 139651399532616)) (node (lf 8191210140627843104918) (lf 15772278987) (lf 17114816747) (lf 1004392885984198664))) (node (node (node (lf 11074183301) (lf 6125057699778824273932) (lf 11074183301) (lf 11074183301)) (lf 401425) (lf 680007) (lf 3473785)) (node (node (lf 113810124972175) (lf 127555161292848) (lf 113810124972175) (lf 113810124972175)) (lf 35737953558553) (lf 778319) (lf 100066161770526)) (node (lf 3691192343) (lf 12953526449) (lf 130307430383788) (lf 7527109350565335220276)) (node (lf 1008911880453030032) (lf 8707800064226900869260) (lf 17047486656) (lf 116009886548010))) (node (node (node (lf 40133852274697) (lf 1044931879968833548) (lf 40133852274697) (lf 40133852274697)) (lf 1482805) (lf 9076798002143725928598) (lf 86871082516496)) (node (node (lf 10035389090457605750792) (lf 8707610890496253411364) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 105565532897460) (lf 1892581) (lf 123155906297886)) (node (lf 10330573028832560971784) (lf 1026937276964839556) (lf 16846332147) (lf 7600896327959819272246)) (node (lf 126456052375686) (lf 8781650092016033906830) (lf 3391773) (lf 950357389318963242))) (node (node (node (lf 1006739467) (lf 801728704534691860) (lf 1006739467) (lf 1006739467)) (lf 134702322573461) (lf 15101272217) (lf 139647641436176)) (node (node (lf 6493974569610265067656) (lf 9003074047650059616292) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 532533) (lf 16443547813) (lf 116560447045686)) (node (lf 483355) (lf 128107132035269) (lf 1040503) (lf 113262180548666)) (node (lf 128654404575370) (lf 5436416017) (lf 3424585) (lf 1044912088490803208)))) (node (node (node (node (lf 1204359) (lf 6493920523659648335884) (lf 1204359) (lf 1204359)) (lf 97318390243469) (lf 64327135043605) (lf 3490145)) (node (node (lf 112711552868493) (lf 127554355986468) (lf 112711552868493) (lf 112711552868493)) (lf 135802102669479) (lf 9224371956932425629850) (lf 100065759117336)) (node (node (lf 117108257235077) (lf 1062977067220303920) (lf 117108257235077) (lf 117108257235077)) (lf 1144019321196298398) (lf 16040943787) (lf 1687630)) (node (lf 88521357598865) (lf 59928820162629) (lf 1144052310303654074) (lf 950349690724188172))) (node (node (node (lf 1006706695) (lf 1044925282898968588) (lf 1006706695) (lf 1006706695)) (lf 11879678096) (lf 103367511432038938879508502) (lf 3359103)) (node (node (lf 927820697673220230) (lf 936849888300892216) (lf 927820697673220230) (lf 927820697673220230)) (lf 3825655833) (lf 1827023) (lf 123155906297886)) (node (lf 10268893319) (lf 1613893) (lf 140203773452495) (lf 105565196386356)) (node (lf 99517413499013) (lf 100949364644900102929465414) (lf 3547567) (lf 950352990869733412))) (node (node (node (lf 110510650499207) (lf 8707718963693170966540) (lf 110510650499207) (lf 110510650499207)) (lf 7852171315) (lf 729173) (lf 116557896908816)) (node (node (lf 97316511015049) (lf 8707628904894762926116) (lf 97316511015049) (lf 97316511015049)) (lf 8254906427) (lf 1990887) (lf 1409068)) (node (lf 88520954912905) (lf 15503794375) (lf 9224480056519836713138) (lf 112162400469046)) (node (lf 3825606695) (lf 5436465229) (lf 3473695) (lf 950373881993625642))) (node (node (node (lf 13624254603) (lf 6789140490831622602772) (lf 13624254603) (lf 13624254603)) (lf 134702322458773) (lf 679963) (lf 6715389545532692463640)) (node (node (lf 7674638256168252850312) (lf 1044936279760240678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35738356211743) (lf 15638257863) (lf 105565599039546)) (node (lf 12550660251) (lf 128107132035209) (lf 16577880247) (lf 116561118134336)) (node (lf 3288703019) (lf 123709085573321) (lf 3440975) (lf 828750301493657608)))) (node (node (node (node (lf 4630814725) (lf 765699906978791436) (lf 4630814725) (lf 4630814725)) (lf 792728653582860428) (lf 134704470204565) (lf 3457393)) (node (node (lf 918828891447050372) (lf 1062940782262845478) (lf 918828891447050372) (lf 918828891447050372)) (lf 9076653869361651925158) (lf 6241820749) (lf 7600977376260437671960)) (node (node (lf 954846693886673028) (lf 1044939579503132728) (lf 954846693886673028) (lf 954846693886673028)) (lf 1441187619047669808) (lf 1941613) (lf 1835104)) (node (lf 123705863954577) (lf 130305886871693) (lf 14093884494345342271550) (lf 1004399483322499084))) (node (node (node (lf 13355786375) (lf 6494019602851450667020) (lf 13355786375) (lf 13355786375)) (lf 133602945179827) (lf 1777815) (lf 3473791)) (node (node (lf 1187857) (lf 1098979474886524984) (lf 1187857) (lf 1187857)) (lf 3825639449) (lf 12986944728738600517712) (lf 98966650126366)) (node (lf 10671546503) (lf 112713432342661) (lf 139654017663182) (lf 112162266251316)) (node (lf 125355869642884) (lf 131405666967751) (lf 3522833) (lf 127558315442212))) (node (node (node (lf 110511187370117) (lf 1062977064804384780) (lf 110511187370117) (lf 110511187370117)) (lf 3557072917) (lf 6510288921) (lf 6863008529720864587792)) (node (node (lf 97316510998665) (lf 6789203550022498926628) (lf 97316510998665) (lf 97316510998665)) (lf 1126004372998078634) (lf 15906709733) (lf 105565196386356)) (node (lf 101715631349897) (lf 1646665) (lf 134705544077493) (lf 139650191573046)) (node (lf 3288637449) (lf 6510223439) (lf 3424553) (lf 1098994318964588586))) (node (node (node (lf 11476885643) (lf 1044931880505704468) (lf 11476885643) (lf 11476885643)) (lf 1098977826827436180) (lf 1827037) (lf 105563317338136)) (node (node (lf 12013707411) (lf 1044931881982099498) (lf 12013707411) (lf 12013707411)) (lf 69823216672799) (lf 16577781927) (lf 123157785346106)) (node (lf 172045) (lf 8560226109437932765320) (lf 1144050111280365750) (lf 8265069196502723313736)) (node (lf 3288703013) (lf 114912724066449) (lf 3391829) (lf 1044925282630533128)))) (node (node (node (node (lf 13221568645) (lf 882793497290637324) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 9002984002601856041108) (lf 3375481)) (node (node (lf 87420906365067) (lf 127554758639658) (lf 87420906365067) (lf 87420906365067)) (lf 9076653868811560468630) (lf 15101305037) (lf 116558433779736)) (node (node (lf 954862087250813060) (lf 1071984268622544976) (lf 954862087250813060) (lf 954862087250813060)) (lf 106115691323553) (lf 130307833233612) (lf 7527091336166825705524)) (node (lf 123708011454617) (lf 130305886822541) (lf 9408965512754617893054) (lf 950356288330924052))) (node (node (node (lf 13356032135) (lf 8707628891700623392780) (lf 13356032135) (lf 13356032135)) (lf 133603213631667) (lf 1826967) (lf 83572547584016)) (node (node (lf 26939175854089) (lf 130857454272622) (lf 26939175854089) (lf 26939175854089)) (lf 106115288719541) (lf 15101304993) (lf 8265060166213724373022)) (node (lf 10330573011789929414664) (lf 117111747289221) (lf 7449747505) (lf 123157382692916)) (node (lf 12215181446) (lf 131405532717199) (lf 3424537) (lf 1004399485067329574))) (node (node (node (lf 900799099506311300) (lf 828750301896310798) (lf 900799099506311300) (lf 900799099506311300)) (lf 101716973740181) (lf 15101272277) (lf 7527172381168909221904)) (node (node (lf 97317584773257) (lf 9002839860469435924516) (lf 97317584773257) (lf 97317584773257)) (lf 9224227823600260169882) (lf 16443613413) (lf 1474612)) (node (lf 7969822186296669536392) (lf 12101460473106039078920) (lf 1103514964915290292) (lf 109963645616186)) (node (lf 102815948431499) (lf 53331750395921) (lf 3440961) (lf 720652915320127496))) (node (node (node (lf 5167521805) (lf 1044936278552281108) (lf 5167521805) (lf 5167521805)) (lf 34638441930791) (lf 1810587) (lf 1245208)) (node (node (lf 3556974613) (lf 8707718980185845383210) (lf 3556974613) (lf 3556974613)) (lf 106115691372703) (lf 15638249672) (lf 113263120072776)) (node (lf 10551960982613777399830) (lf 5302231115) (lf 206716105588792) (lf 8265096220299510841420)) (node (lf 7315234853) (lf 941365585509941392) (lf 3490135) (lf 6789194527430081380360))))) (node (node (node (node (node (lf 1138821) (lf 720654015100207116) (lf 1138821) (lf 1138821)) (lf 95119232770189) (lf 1990867) (lf 3408225)) (node (node (lf 112711552835723) (lf 801730904363253796) (lf 112711552835723) (lf 112711552835723)) (lf 135802102669491) (lf 2056395) (lf 6863008534118911098904)) (node (node (lf 117108257235091) (lf 8707746005082144538672) (lf 117108257235091) (lf 117108257235091)) (lf 140200551866527) (lf 15906726059) (lf 1671244)) (node (lf 8191210140627843104910) (lf 13893197963) (lf 17114816699) (lf 1004393985495842824))) (node (node (node (lf 13221666949) (lf 6272631652368769122316) (lf 13221666949) (lf 13221666949)) (lf 4362477585) (lf 974919) (lf 3506553)) (node (node (lf 113810124955787) (lf 1062946279820984368) (lf 113810124955787) (lf 113810124955787)) (lf 4362543159) (lf 1040479) (lf 102265185058846)) (node (lf 3691241495) (lf 12953526433) (lf 1957999) (lf 7822257255745224917044)) (node (lf 1351717) (lf 8707854109071898132620) (lf 1835200) (lf 122607358967856))) (node (node (node (lf 4899086345) (lf 8707655913298387664908) (lf 4899086345) (lf 4899086345)) (lf 3825639475) (lf 1777753) (lf 98965710602256)) (node (node (lf 79724190736521) (lf 6494019616045590200356) (lf 79724190736521) (lf 79724190736521)) (lf 101717040857240) (lf 1925349) (lf 139648580960286)) (node (lf 84122774184073) (lf 1630279) (lf 16443662515) (lf 102266795671606)) (node (lf 3288653861) (lf 1712209) (lf 3359007) (lf 950360687853895722))) (node (node (node (lf 9597722763) (lf 828750302298963988) (lf 9597722763) (lf 9597722763)) (lf 101716973625493) (lf 14564270233) (lf 86871619387416)) (node (node (lf 7674566190327676371080) (lf 1044928583178731558) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 532525) (lf 15369543845) (lf 123157516910646)) (node (lf 3959676955) (lf 114912455598217) (lf 974903) (lf 116560715481146)) (node (lf 1053944578930204810) (lf 6510223377) (lf 3457353) (lf 720654014831771656)))) (node (node (node (node (lf 1204363) (lf 8707529812508821061644) (lf 1204363) (lf 1204363)) (lf 130304007577765) (lf 102762974726248130400632900) (lf 3514795)) (node (node (lf 774698310208405636) (lf 1062939682751217700) (lf 774698310208405636) (lf 774698310208405636)) (lf 105015642742935) (lf 6510321749) (lf 102264782405656)) (node (node (lf 117110136316053) (lf 1071984266475061296) (lf 117110136316053) (lf 117110136316053)) (lf 1581121) (lf 16846250155) (lf 123159530176596)) (node (lf 106113677910169) (lf 44535388872717) (lf 2089087) (lf 1004392886252634124))) (node (node (node (lf 9597689991) (lf 8707601870102859120652) (lf 9597689991) (lf 9597689991)) (lf 12886352016) (lf 1777875) (lf 3383707)) (node (node (lf 927828394321764490) (lf 127555698163768) (lf 927828394321764490) (lf 927828394321764490)) (lf 4362543157) (lf 2089183) (lf 1294366)) (node (lf 12282175639) (lf 46734412161093) (lf 1144045712696983758) (lf 109963242962996)) (node (lf 125906229502117) (lf 100948774286038799349235726) (lf 3244301) (lf 1004396186398179364))) (node (node (node (lf 110511187370119) (lf 8707745985290935238668) (lf 110511187370119) (lf 110511187370119)) (lf 3825639461) (lf 5973385241) (lf 123154966773776)) (node (node (lf 114908697059465) (lf 6789194542823244169252) (lf 114908697059465) (lf 114908697059465)) (lf 102816351084699) (lf 1990891) (lf 6862999537914772619308)) (node (lf 101715631349909) (lf 13490512007) (lf 2007157) (lf 113261912113206)) (node (lf 3288653833) (lf 44535523155985) (lf 3490079) (lf 127557510185002))) (node (node (node (lf 10403045515) (lf 9002749779680795328532) (lf 10403045515) (lf 10403045515)) (lf 828761849185206420) (lf 1007691) (lf 98966247473176)) (node (node (lf 7674638256168252833928) (lf 1062977066549215270) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638576148511) (lf 15638257831) (lf 109963645616186)) (node (lf 12550627475) (lf 128107668906121) (lf 17114783975) (lf 7600977402648716738632)) (node (lf 3020251173) (lf 114912858284177) (lf 3457359) (lf 855771899257929736)))) (node (node (node (node (lf 9463472261) (lf 792721504743063564) (lf 9463472261) (lf 9463472261)) (lf 1062946280693907620) (lf 9003002018649834406084) (lf 3482023)) (node (node (lf 918828891648401540) (lf 1098969579281874982) (lf 918828891648401540) (lf 918828891648401540)) (lf 9076653869361651925142) (lf 761941) (lf 112160387203096)) (node (node (lf 954862087250813074) (lf 1062977067757174840) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115691389105) (lf 7315497005) (lf 139653010145376)) (node (lf 123708011454623) (lf 130306155323589) (lf 17114816759) (lf 1062965519932293132))) (node (node (node (lf 11208351879) (lf 7010528436916257636364) (lf 11208351879) (lf 11208351879)) (lf 102816485367955) (lf 1728711) (lf 3506559)) (node (node (lf 9346855575561) (lf 127556100816958) (lf 9346855575561) (lf 9346855575561)) (lf 532537) (lf 12986944728738600517712) (lf 100066161770526)) (node (lf 12282224791) (lf 125908377215173) (lf 139654017630414) (lf 7822347327737772490804)) (node (lf 125356406513796) (lf 131405666967695) (lf 3358995) (lf 1062965521542905892))) (node (node (node (lf 110511187435657) (lf 8781713105571002810380) (lf 110511187435657) (lf 110511187435657)) (lf 7852171301) (lf 729161) (lf 100065222246416)) (node (node (lf 114908697043081) (lf 9002812838871671652388) (lf 114908697043081) (lf 114908697043081)) (lf 1126004372998078618) (lf 16443580645) (lf 113261777895476)) (node (lf 6789122479188201341064) (lf 12101460473106039095364) (lf 134706416615636) (lf 105565599039546)) (node (lf 3825508361) (lf 5436465169) (lf 3359031) (lf 127558315540528))) (node (node (node (lf 13624500363) (lf 8707655917696434176020) (lf 13624500363) (lf 13624500363)) (lf 1098979476296204436) (lf 1810643) (lf 109961363914776)) (node (node (lf 12013756563) (lf 8707655929791062081578) (lf 12013756563) (lf 12013756563)) (lf 106115691405495) (lf 15503777959) (lf 1523770)) (node (lf 1279072873453092876) (lf 8560262138234951729288) (lf 206716105818200) (lf 139651399532616)) (node (lf 3288702989) (lf 123709085556881) (lf 3473749) (lf 8707601867903835865096)))) (node (node (node (node (lf 10000375941) (lf 127554087387148) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 9003002017000365523092) (lf 3408249)) (node (node (lf 113809185431691) (lf 1062942981286101034) (lf 113809185431691) (lf 113809185431691)) (lf 1515577) (lf 14832804045) (lf 123155503644696)) (node (node (lf 1237015) (lf 8781713142954398154832) (lf 1237015) (lf 1237015)) (lf 12953575601) (lf 130307833233580) (lf 8264961099116549947444)) (node (lf 123708011454609) (lf 130306960629901) (lf 17114603713) (lf 950373880517230612))) (node (node (node (lf 7305658333200028598407) (lf 9002776796880513089548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 837769598330101906) (lf 2023623) (lf 86871082516496)) (node (node (lf 44533509398543) (lf 134155989155956) (lf 44533509398543) (lf 44533509398543)) (lf 101717107974297) (lf 15101272225) (lf 112160789856286)) (node (lf 10330573028832560988180) (lf 125908377182341) (lf 7315529777) (lf 139650057355316)) (node (lf 15436529831) (lf 131405532684431) (lf 3473689) (lf 127558315458598))) (node (node (node (lf 900803497552822404) (lf 738678309751390228) (lf 900803497552822404) (lf 900803497552822404)) (lf 134702591025331) (lf 14564368585) (lf 7600959357463881646096)) (node (node (lf 114909770817673) (lf 1044939578160955428) (lf 114909770817673) (lf 114909770817673)) (lf 532539) (lf 15906676933) (lf 139650057355316)) (node (lf 7969822190145161576584) (lf 128106595147973) (lf 1103514964915290292) (lf 8265060181606887161914)) (node (lf 129205167038635) (lf 5436448785) (lf 3547567) (lf 6051162634893771505672))) (node (node (node (lf 5167751181) (lf 9002839851673342902292) (lf 5167751181) (lf 5167751181)) (lf 93696104730989123407855638) (lf 1826971) (lf 139648178307096)) (node (node (lf 5704458261) (lf 1062977066817650730) (lf 5704458261) (lf 5704458261)) (lf 140200686117047) (lf 15638233288) (lf 116561655005256)) (node (lf 10551960982613777399822) (lf 13893214411) (lf 206715971371064) (lf 139651667968076)) (node (lf 7315234829) (lf 1008921229322158224) (lf 3359067) (lf 1044931879700398088))))) (node (node (node (node (node (lf 1204357) (lf 720657313635139596) (lf 1204357) (lf 1204357)) (lf 130303739125925) (lf 1728659) (lf 3440993)) (node (node (lf 95117487743109) (lf 828752502127525924) (lf 95117487743109) (lf 95117487743109)) (lf 105015777091751) (lf 1663131) (lf 7084369463003828371480)) (node (node (lf 117110136283283) (lf 1044949474571059248) (lf 117110136283283) (lf 117110136283283)) (lf 140200551833759) (lf 16846282987) (lf 139651667968076)) (node (lf 8191210140627843072142) (lf 1053955576194228362) (lf 16846315707) (lf 950352988990685192))) (node (node (node (lf 13221798021) (lf 6493992581253686394892) (lf 13221798021) (lf 13221798021)) (lf 106114751766673) (lf 581655) (lf 3539321)) (node (node (lf 113810124955783) (lf 1098975076840013872) (lf 113810124955783) (lf 113810124955783)) (lf 3825655833) (lf 778271) (lf 112160789856286)) (node (lf 10268893331) (lf 12953460897) (lf 8523735119) (lf 102266661453876)) (node (lf 3557138469) (lf 8707854107422429315212) (lf 3227907) (lf 116010826072120))) (node (node (node (lf 4899151881) (lf 9002803818478277361676) (lf 4899151881) (lf 4899151881)) (lf 3557187621) (lf 6510288981) (lf 100065222246416)) (node (node (lf 114908697059469) (lf 6789167521225479897124) (lf 114908697059469) (lf 114908697059469)) (lf 4228341811) (lf 1990885) (lf 98967589650476)) (node (lf 101715094462613) (lf 5302198343) (lf 16577880243) (lf 109963377180726)) (node (lf 3825524773) (lf 44535523156041) (lf 3408159) (lf 950363986388828202))) (node (node (node (lf 10403029131) (lf 1098966279941685268) (lf 10403029131) (lf 10403029131)) (lf 134702591025317) (lf 1008925627771322520) (lf 8264852997332330070040)) (node (node (lf 7674638247921714299016) (lf 6789194543922755797030) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 434221) (lf 16040927463) (lf 1490998)) (node (lf 10671579283) (lf 128107668906181) (lf 8523800631) (lf 123157785346106)) (node (lf 128655344099466) (lf 123709085573325) (lf 3391821) (lf 720657313366704136)))) (node (node (node (node (lf 80273610948740) (lf 738678309214519308) (lf 80273610948740) (lf 80273610948740)) (lf 130304007577741) (lf 102762089264516544363790356) (lf 3539297)) (node (node (lf 918813498284261508) (lf 1098968479770247204) (lf 918813498284261508) (lf 918813498284261508)) (lf 135802505322663) (lf 6510321741) (lf 105563317338136)) (node (node (lf 117110136283269) (lf 9003074054247129382960) (lf 117110136283269) (lf 117110136283269)) (lf 4362592305) (lf 15772246187) (lf 1736788)) (node (lf 123705863954585) (lf 59928551661581) (lf 14093884496544902529118) (lf 950352989259120652))) (node (node (node (lf 10134560903) (lf 6789149493632830849036) (lf 10134560903) (lf 10134560903)) (lf 32439284441139) (lf 1777863) (lf 3408255)) (node (node (lf 927828394321764486) (lf 1062950677867495480) (lf 927828394321764486) (lf 927828394321764486)) (lf 3825639449) (lf 1826975) (lf 7527082316872943042590)) (node (lf 10671546515) (lf 11953940561512800755716) (lf 139654017663206) (lf 7822338320538517733428)) (node (lf 98967590576260) (lf 100949364644900102929465358) (lf 3375377) (lf 950356289404665892))) (node (node (node (lf 84122371432581) (lf 1044949472155140108) (lf 84122371432581) (lf 84122371432581)) (lf 3825639445) (lf 6510288969) (lf 1179664)) (node (node (lf 114909770817679) (lf 1044931881579446308) (lf 114909770817679) (lf 114909770817679)) (lf 138001260109995) (lf 133056612319460) (lf 100067638165556)) (node (lf 119307817394325) (lf 13893165191) (lf 7852433461) (lf 116560447045686)) (node (lf 3825524745) (lf 5436465225) (lf 3522847) (lf 1062965521945559082))) (node (node (node (lf 11476787339) (lf 9002758786880050085908) (lf 11476787339) (lf 11476787339)) (lf 1098979476296319140) (lf 1007643) (lf 100065759117336)) (node (node (lf 82814444134824463330082835) (lf 6789194546121779052586) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823216705591) (lf 16040911047) (lf 113262180548666)) (node (lf 12550627467) (lf 8560262142083443769540) (lf 17114783927) (lf 8265060189303468556360)) (node (lf 3020251149) (lf 123709085573265) (lf 3490127) (lf 127554087354376)))) (node (node (node (node (lf 10000343173) (lf 828750301762093068) (lf 10000343173) (lf 10000343173)) (lf 8707655931444491223180) (lf 8117540287063797563540) (lf 3506545)) (node (node (lf 1171471) (lf 792727003643379754) (lf 1171471) (lf 1171471)) (lf 9076626847213796245654) (lf 761933) (lf 113259898847256)) (node (node (lf 7822230218758660702340) (lf 9003074058645175894072) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106115691389089) (lf 130307900154029) (lf 2080894)) (node (lf 106113677861009) (lf 114912724033677) (lf 17114783935) (lf 950352989393338382))) (node (node (node (lf 13355835527) (lf 7231889365801174908940) (lf 13355835527) (lf 13355835527)) (lf 133603213615283) (lf 2023635) (lf 83572547584016)) (node (node (lf 26939175854093) (lf 127557308776528) (lf 26939175854093) (lf 26939175854093)) (lf 4362543129) (lf 1585320401457348696) (lf 102265185058846)) (node (lf 12282159239) (lf 117111478853765) (lf 7449976913) (lf 113261777895476)) (node (lf 1026919682631049348) (lf 131405532717255) (lf 3375385) (lf 1062972118612672548))) (node (node (node (lf 684626317392527492) (lf 9003074034455920082956) (lf 684626317392527492) (lf 684626317392527492)) (lf 7852171285) (lf 5973286937) (lf 102264245534736)) (node (node (lf 114909770817677) (lf 1044936279626022948) (lf 114909770817677) (lf 114909770817677)) (lf 1126004372998013082) (lf 15638241477) (lf 116560312827956)) (node (lf 7969714099905612644488) (lf 12101460469257547055112) (lf 134706416615604) (lf 7600959380553625829434)) (node (lf 3825606665) (lf 5436448841) (lf 3506487) (lf 1062965522348212272))) (node (node (node (lf 7453250302387237781643) (lf 6789203541226405904404) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 34638441930803) (lf 1810635) (lf 113259898847256)) (node (node (lf 7748434236364146507923) (lf 9002803834970951778346) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115691405471) (lf 128108541542600) (lf 139650460008506)) (node (lf 1302559) (lf 8560262142083443769480) (lf 206716105818168) (lf 8265069198701746569292)) (node (lf 7315267629) (lf 123709085524113) (lf 3359063) (lf 1044926382142177288)))) (node (node (node (node (lf 11074117765) (lf 1062937482385784844) (lf 11074117765) (lf 11074117765)) (lf 401453) (lf 974937) (lf 3424633)) (node (node (lf 87420906365063) (lf 828759099197292592) (lf 87420906365063) (lf 87420906365063)) (lf 31339772813337) (lf 123160135106764) (lf 139648178307096)) (node (node (lf 2080579607) (lf 1071986469256413292) (lf 2080579607) (lf 2080579607)) (lf 12953575585) (lf 1067481769849749676) (lf 100067638165556)) (node (lf 864779649745617040) (lf 8707854109071898132676) (lf 2080992) (lf 116009483894820))) (node (node (node (lf 1122313) (lf 7231916387398939181068) (lf 1122313) (lf 1122313)) (lf 1089971177462849682) (lf 1630359) (lf 6715326490739862650896)) (node (node (lf 26939175837705) (lf 1071986464424575084) (lf 26939175837705) (lf 26939175837705)) (lf 106115288719513) (lf 15101206689) (lf 113260301500446)) (node (lf 84628054252196339615170568) (lf 1026932878649892996) (lf 202317522141232) (lf 7379535399074901999670)) (node (lf 15436406918) (lf 8781650092566125297862) (lf 3490073) (lf 950356289807319082))) (node (node (node (lf 900803498022609030) (lf 747685509006147604) (lf 900803498022609030) (lf 900803498022609030)) (lf 99517816152213) (lf 14564368537) (lf 7600977371862391160848)) (node (node (lf 114910844559497) (lf 1062977066414997540) (lf 114910844559497) (lf 114910844559497)) (lf 483381) (lf 15906676901) (lf 102266795671606)) (node (lf 7969822190145161560200) (lf 128107132035271) (lf 134705476960436) (lf 112162668904506)) (node (lf 102266125508746) (lf 6510223433) (lf 3293509) (lf 6124949611188743929864))) (node (node (node (lf 81000834017446539126980612) (lf 9002866873271107174420) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 105015777091763) (lf 1728715) (lf 7084360455804573614104)) (node (node (lf 46732801155093) (lf 1071984266072408106) (lf 46732801155093) (lf 46732801155093)) (lf 140200686117023) (lf 16040960235) (lf 123158724870216)) (node (lf 86441664369572064459407374) (lf 15772262603) (lf 8523833403) (lf 139651802185806)) (node (lf 97318390292645) (lf 696403) (lf 3391835) (lf 1044936277746974728))))))
set_option maxRecDepth 524288 in
private def p16770 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x188c2148425028216f42df86150c1a179431283570afa0cac2a684149493185421285e506b1026e04d809f001d28d622c82b9008e28d2523c12904f912de25084b68c47100c22c82b9148a15ec21386230c4a185430685e50b7e0d5c09c832b01f2105a522c4590572011c521c1411483267c2bd4a3f831e26f251ec2bd021a283251dc4a7023e05ea51cc3df0a7d28de07c89d68bc718842f14a3594520502519c129031601540ab4a318af6186c315c62d094a18ac2c84a2f935e15ea516c57f094a0bbc2b38590936312440afc57f02c60bc44d88421083e057a515c0d7073d26d615489ad8aca15ea2edc089001d103e1ff840e8bb303ec24a854f1369171625389ac8627129c18985d90bb618b431085c50c3e05ec514c4290af5289e1a383588b5f050c2d74a13892e284a50fc26f143e09c250cc303143127a62488161094e27a2512c16f0d0d288e08f813c944301040a04925894e0bcc4924a1f804606ca2f4c46500aa03b407580650126008400e83710bbb10fc0ab45b38bba16ca0a1c62d0bd104e60a18421027128761ff844b0202153c24a841093ab100c4ea40c180f60f3406049a78806269a309c6150c2528661188a1893eb15bc4fa89da93f311344fc4a1b825212bc0c5818102ba056404d81031409286615e89aa8833100c20c49f58b0a0c0c0b589f5142d057e252815e8af3281c2bc4107821e041c0074a17895e04d40b58188942b10fc21e8294942701ec0ba4a1186fa122a149c22b06510a4614884410525283e24a80fd023e26d20afc15f02f528360968a0b88be05624e4c47908f60b524dec4af137926b60bd89ad062511ce23d84731391282602a893a940f24dc30e4a05809e01240074a038a9e15e22eac62d0ba928064e1861a8bef18b42fb842a93ff15a42b684ce937f11bc4df49fd8c6617b630a85ec93f7010c0a049f981fa04f2117c565054208ba4fbc451092212da4fac94d05ad09f6257830504f91066086841893e711542bd44b3889e0f7c25949f1880a122a4f7c42506b127b626c81b0939712bc4f649a9895e0bec4d4802d030d26a625782fb139626a40b3800e87c3113c1f084b493db0bdc13e49eb892226ea4c8c403132127a64dd811f0c1e05ec2e7c5dd0b9d279e24d83f5098127962488453137604f430389e38c4216ea4f0c3b50a6116062c18581099d277e00e811113bb0034049454b880a16042a549db895a1614182859a93b3100c24e841893af100c20c49d5866210524e9c4d30a3927462018414939f170c2dc4061926204f202fc05f000601824e6c23105a126c625289b0939712bc17d89c9826a060a4d8c4b70c0618b42e2862b1361271e0b4809b030126d622683ff1369271630189c38c5a18aa4e0c231052926fe252856705e616424dec301026a09f24ddc453096d26e61a483768be70d6c2f0c5f30c5217824dbc3ff088e104449c8928936b104409e89b38be618a42dc49b182f610a42c845cd8c1a17322e1c6290b8526be305860d0c4926b62e2862d0bb126ae096856f0529148e2548522935305a40c149a7893a0cc420b49a5856e11640a049a389ea13cc22141c189ea0702161c2c30516263e22184f5131d268600e8092933f18944cec60d0b7d266e034808c9333135427c44f78a0a01a410481e4812b13b427b407380e6122a048c091000a02521d4c4f10a160ea40e1499789c2155a4cac4ed12e1264e18e822c9323126420c498f807606fa300c06f03c5177e30085de8727024c1c9839d0915263626d8556931700740884989869a003a4c3c4cb098e13e24c2c0f30231260e22e84429303134c27c497f804a104c08c41c1807607024bec4ff0a3925ee0b7816d001d25e60b682d492ef137c28e497587360d0a2e0c1410b5716ac2e049738076110a4b8c035037d25be01384e5036925b627384f8877b00dc1de84ef06a125ae28d89698a02140c245496789c615140db8007047d25962a2855692c7258c0d98953898613144a94963800600140df89618992078a4afc4ed09f1257628281e292b7007c0d94959804e139419f4957804e13941a04955899213e24a9c1bf075300240f143a3875211dc1d14951804e13940d9494f8a1e01d40f2494d80de1a1e28581e28a47126422d84c08a43148426285228cbb18b42e240af8856172431085f8815b02b400480ae8cb71514130855a87ab0f541f183d70cb50f561ea865b079619721eac3dd07aa1db232fc2a905721a1a32dc65f079e196a4a5c07509152526037850503cd251e30a85e489fb12a423083f7098113ee27e84c309f52516254840308b6110a1b3c1c50fe50d761b3835d0885250e2858530928314340f1493f85b2161e2c48587099d1426497818906f305a4007437386f210bc1b945078a12141c245493d88ca056a49dc46502b924e630289378c5217ca49ac49102ea12d42f7c5c30c5218122cac4ad0886165424545a98b5217ba360c34909520fac1e0453589321b02299c535099214ca499c1411263171431685b685a7129c0b2857f02fa057e2c885cd0c1a18d20aac15f08660552168c2d309120b42497c12f02ce0622495c4a702c224aa13ec16b030508be117827c925b1164155857892570bac49249298942111c24684b6924f060c0b38110924b04940bd406780ce01ac245492381e608fa490c01d011d) (q (ReplayFast.packedGroup 6 0x142c0f04a2f88a228bc25b4b0d80ce2be40464b0b96160aac150866c961719bc15986ce9613274408c4b07814614c2582c4df036113a627485729607123c25a4b0185fe026a57fc48f07b212d257ec069011d28de011841c937f008c0138416925b070c2b684f10b3511b64df84b6827b17e44f18459027a24b21d5c46d075504f651b813c89c3116c24c8afd0a8a248c2704afb93a22bec4eb44e18aae138420b4afd93ae27440798afb804a0442284c47908f60b5a1a7c92f15f606242848487069e0f0257dc43f02660f041c2800e934f11744d34af9803a008420b409b825e026c1bcc12f030e0614099837895ef114c25b4af58afe18aa571c16b03092216219843f06e9218e1a780a10781175e2eb824915c5175e4318253110904be0b3812f030505961768125045e05942eb85cd02fd2bce17b818495e304bc4e54acf823e2b3a577c1230c312bb600a808e95d70f24574c37b075d29de2258a7695cf152411f4a578266295a2d3c5a70af515e62258578845f04941174ae5870e122a571c24710b908be176822e9293084c4a4821a95c315942b1875295bf2b7c0f981ed03f220ca56fcadf104e07bc4624adf83d607d441248f7908e07bc47b4a3b8046138c0db46a58d4a1a8c17886de8d4b0bbc17986a48d33114434c4061823e018451d4add804a0d0a34cc44b08b21a62275c4eb09d2110a315c62b09692b6e091813c95b3112c2a784930af12b5e196840e95ab153c3284ad3935e12d2500c2d512820b4242cc00503c50826104895c8d37153c34d4805940228b23f2c8050fca02fc42c4ad187ca12e255fcabf06dd2b3e07d8618853f03ec14f4acd85ea08c44e4462b8c56180a565c9391439046e15c8138822b046c003811487b70f6c03d8614926303f430c4925951624c44924ac981f60acc30c4ac7803e0232562c06f001d04e602081388b130bec2c44a258462161455b856f05a228942cd49778a0a25da561c4d903650a7e14f813c94430ae45104ac180d2078a4dfc9bf0c052afe00d8342957b138c2aa4abb891a12d255cc50f00ea078a4e0c43308620bd44e04ab784622ad62c282d495670ae42be4aa38006070a319c52b0a52133a052c169014a06022c7c4550ac612941bd83470a4e0eac2f585ed154618cc234858e924b05844924ab182c205ea1a8c35108852abe5038574954717e42f1842b0af60d6408e829d1545169e2d386248723030429c8390955b132c2ab4aab8b9e189a2f7c5ef096d2aa62a18556954f04ac02d4aa58b0a166a551c03f02b92a86096815c877f0d241df4a9f8bf2178c4f24a9d8882056254dc347136d2a66050800e952f13941a14a9588820572549c5ed0c112a46094815c949b0bb40b28a4c951f0dc4195840e951b0cac2a689d09517048c15589f895130c1c0c14a878bda18cc2c945f3865a124c2f9840e85a7026416945798af21042542c3ab13fa163a541c485074d2a062b783070b3529f62b18a7c94ff002c0884a7d8a4e163a53dc39f00420d0253cc01d011929de50e854f0af129d6236858e937f19744e189bf124916260b5823106020b5416885890c0129ce2b1858e94c7298c4cf89ac94e305ac0c44a6f801a0442536c4cb0aa929ae2bf8a698ac6164251bc54d146d0eee28383bb070d26b615589ac94cf0d241e04a6587020e82531c12314c30aac0a04a5f868e0eb252ec4db0a39188e09b862294b7047c0b0817894a7124425b81610c0619740bc4617891a153c52945bf89260cb42df840e8b5316a430b4a5981e2060252bc12f001d0c260c0816b06112956270833e8abf0df41df45598abe131c2ac4a53896a24e42084a51883a256413a4a4f89ae0cfa514c9e30bf2116451489f8942b28541b849e593ca15d24fbc02709ca06da4f2c42506a926de1bd83aa935308c41484935804a0cfa493c37d0781197e00b801b082d18b609b86298066110a311c131001d188622f86228c3f04d44d4461989422792284c4af0a11185625089348c1b12bc49345ff891a26da169c2f105a50f8625083e08bfb12844fb45fb856a197a1b3c1cd06cd05f6253817c875b128c1d6441187fe1042206c3ff081912e625084b88b2312942c8417f894e05fa0bcc4a702f1163e252858e8763128c1d843ab89460eaa1d7c4a3075d169e30685a68003186400045b18c2a16c2215c6210855174e31085d28bf3188430f45b58c5216d22f3c6290bcd11c6316847081df18b407744718bfa11c22dac5ff08e110ae2fc842a8b4f17ec21540ef8b6a03ba000c5a7000112ce25084b2949b04940bdc4a702f512d625084b493ab117424e89d4946704a40c14593894a164a496c5651259279e25489e6942f1194519465b89c6196a4b3c26112cd03de20380f6898312a4260441d8806107220bc403082d106e201841a878312ac1e043bf89560efa1e1c4ab0785166e256859a830f12bc0c34181895e06020c1c4af03050616257818487e311841f843018602285a2a5c5690a95258e0ff8962925f12bc4974a4b824e055a0c4c4af031127ae1a58442938f0df41d245c18b82183a4ddc01500ad11ce18384728c4705640ae81051409182e25789c68bcb00fc195837087e312a424d83f109811786111853e8b7f17841aa45bb894226ec30586070c1a188431285bb1469105625089ea86af100c02384590572) (ReplayFast.packedGroup 6 0x2fce38580990c9d0ce62a9833908392fc60ed82d897df16345f547a9856e011c3d44bed8a4a251a5f5c30d0b412fa657c808e97cf0cdc32f8af9137e00a254dc3c715352f964bd89ac97c70cc422e898900960dc25b5c08b01d9157e24d83e716d6157a5f0c2b70cd92f7e1f384c097bb0fdc2914bdb86722d822d4c0990b512f6617586e68b5314fc2d483b0876712b42b7812d154a0ecc2214bd7856e288a5eac2dd0e4d265e20b899713ad2b5e18685a48b4712c42d14abf973a14c2546c2e30db50d5622a85f906aa10944f9440d87ae1032524c0fd0cd927f62a786da881b124c196840c937326e424549e593ca1cea4f5c57113d5251e2b783031549103622a840c8bab17544a3434986920fb450149e58a9e1e024a3c61b13f917d61288574881b10342fa8937128e18744f249b98b0a252c16b850f8a1e0e1a4c8c45b13212696230834907d60dc22dfc49315ae16fc49b84250c3a27ca4cfc45b15f229522bec3eb0692118455f89b886ab17e42f1857d151a0d523d4c57d133e26922dac7a9149216f2211c4230b692f4e2b6859a955b130c5564bd184a6236a5d0c4c317412f3e154871c979b00b40544a97804e2a5a4aac4c512a92f2e1328bc9804606d25e3c0410f512f161b584fa9787008c0db4bc181e60902518c56314612efe4ac8b60977b2d845ddc5410aae130c2b94bb9837606f401c89a294ab116c4c88a550fb10cfe1b2865f067d2ede18e88a8976b01045314bb386520be42cf4bb186520bf42cf4a4f86c6293a5d7c6130b792eb6079825b047d2eae07982d49753134c5d08980974f137c0da4ba58a0a146a5d1c4d5155a13e25d0c4c90a352e7e218843305292e7626284cd0aad2e6e54c898c973300b402b4b97898a13342aa4b958a8a2e025c9c4db09ba107254cc4c7099a146a0dbc4df036d028605080ea813b027454c4b9183b60b5a5c7c96f06e52e3627181b485e31c5417886f2971712ac1a4898297131d1c0218654970f0bc45354b8592ea0dca402c34910092e0e00a83290532034c018805a9703138c2ab494b895a16144a582d694a329444eb4b2d89b62cb2528c45d14a12dfe32f8156937311841f589b896fb090414d4b7b88b20adc2bd47a988b21ea25bcc8d103da23d25bbc081010e003a525c45f020a292a5bac98109a6147a5b9c23501ed211e216843902ad202e423840b101503de09380f696e310b421c8158953b10c454e403d825600f22eec42f0bb9280e1bb837109ae0d0a4fec44b140515de2bb841f0af917ce1eb85f28b27158c293859313fa2ba25b7c12b009a055a533c3ed14cd2a162b1857f0a4e2a122b4c56f0ad208fa5b6c46107d613025b5c42f09812da62498ad6962f159458b429f82460a7a510c45914412ace22c8ab294c71164531461788a2185a2f9c4490be516fe22485be86d30f4c1b44b1d89aa25b255bc017163926b61818ab6880311644d640ef880203ba5b3c4e713012c660948b18965301a45944a89803206ba4e0c2bb1381152609a8a888a8f151c26684cb0a6215242cd4b6382522d8a3ecc45b0fb128ee1358a3a96cb0afc096876e96c706344e549838806260a1dbc3b70a610eee24580710775245e0c5812902ba182c50248e391c6094412a88d891c7245c12688e296c3116c24c89d092372464483853912352d7e01f80e296af1234315436796ae0d9c46081d30fed2d76442893a96b706940fd8b1e965b2cb410a4b558ade2d525acc05508ca0dc25abc7fd119e07244744b55825a110a4e2c1350531201604e838507811f6624c84168f8310544e28a2c8f63116440289ac8f5b1ec40f581f30f591ec63d881ed0f811ede3db81f303f61f623dbc7b103ee1eda4bac02109ba25d25a9c00501612d3e5a781e296a3097c16a47a583be07840028b4e841301a410445118a22133a3d0c7a503e61e8258dc01f16352d3e26281b2969b01a40ef4b4b89b2256a3c9c4ed03791e365a5879303e61e325a5c1f903ea1ec25a4c4d9168f00640d9451f8992147a5a2c36b00b52d0e27681c2948713b43ddc03103851ea608f8a428f13149c385478589e206f2179c2f30dcd00d601a81ba8f071e0c3dd878903921ec23c1c785038a07343c147858f0a074c3d44b41806206fa3eac03103751ef601884ed037d1ece3ea87bd038a1eca59fc031167b13c40df4b3b895a12a42cf45178a2e133a59cc161092205d255dc447157523762788970900323740ea8800966f09bc209826c93c313fc27889e090ef2cdc43b825311a52cde124824710d52cd6231819913cd1dbe231819b02b11db62a2823e828b0f640a2436987960f3c3b7414587a60f7c3b6402f805e0514590401b86d2135c00d834080db03c4036800e966700d44964b31826a0bec0c88186953f115454f4b2f88be013c0858156965b07840f3806904352cae28284df040e147a594c205003e024a593cb2711ae23040e787f2964f2c9c0e381d50fed2c9e3ff81c911d52c9659281eb03e62322592c8cf03da23ca591cb23108607cc4154b2383f207d44674b21802e017258fcb1f03de07e44654b1f907607b441648fb800a0034089484b8006002c0894835906a23ec0f7884a906b07c40fe8834963b052c02b4b1b89be06ca58cc18d03052c5e1548a2e962b12445174b1389c606c2588c06714f12b4e569857a961f))) (q (q (ReplayFast.packedGroup 6 0x28404382bf053a0c640f3809b045e0fdc075809702ca0b7c3a041658ebe059435e422f8e921aec3ae822f0ef511ae02a84651672055c0938b7683cf065c16082bf053a0c6404d846b0f02279424981e688d701540cb83f709fa1674075809708d614d43b281650e9d11ae5708ad8842f01540cb822701da038c1b982bf05822dac232846b142e2ce42ee8157024e085c59980051809085e10b81bb06cd085e1b18ba900522b1410b446b80aa065c11380e306e60b0441643879752086a0b8c0f102e10dce113819700aa24ec093812b16ee038c2358155007a2dac602800500de04641098219035a30245d086a683cf112c54785650ea102860cb8055014204ac0938b77092204b4094811d08a2089c07683c5096a181c2fc81e706bf26d435a41e7844e038c04b8a528143065c02a822708ca055c05080870046086c02a8465032e055c05080030046089c043800504261414063c19700aa30145b181e6816301bc53040a180aa065c01e8a0908ca055c16084eb098a02c408c80c7044e2dac00684c3057e002c0e180f9053a0d9c4b78373078a1b0c05040c781e2089c578818106be20b40638b8486bf03c4006822715e2060441681e7018e2e3c10a40b1832e2824160805508ca055c27584c7098a089c5b5803d069212c408c800b001a101c07883870c2a13a41af80eb0b2a03ac1c384b1093e122c2c58b01016116565b180b089d311940ab80f1080e0afc22184e9080e12c424f85948c2b12b42cf44eb832e2824160805508ca055c01e822716d62b740da861506960dd42768119080e1e0c27546c380f2301230ac19714120b0402a846502ae00f408c82bf0016070c0da8055044e1852050c0a1135d1aa602a84f911091a9e02a84f916b9185627c8366814311440b0861481031144569403d807a01540cb8a4b13c22ddc59c80f900f22f7438984510bdd00f602a8197044e292c4f08b77014211940438081131204ac50482bf17ba100c5b5803d0d861aac35483c90d4d1b0e0958a09053a1b0a050c3ed01411b0e36189af8d7a114435a85650af626bc581403d895e027c5dc803c93c3065c02a8a4b044e2dac23280e313c20b0453a8a6100de2624599821b0a0a146c19a8ba113020dd2599c96f036a13641ba4a7580aa119419b8b2f0216106c5d1888493c301540cb822701da0fdc0718155021a2782529c45114a527865d9882c8e43158c2b2872080db05740ac802d002e01b24a4c4d9036924b61d083a713c2166c2cf491188be042c5bf48db8252182c0c080eb02ce2812444c26b179120b64a48023174e06d410c84c50b6301bc0f345af820e264202cc02d00b2001405544218b6216ba1acc421084e0d620c4c92d166604cc0c4441988be1062413c45d17cd18d61778a308bcf179c46a824d1221179e122824711b5173e50c819e875f050c4e183ae8b9b141428082d68b8f099c5c6407f80c601fa2d8c1f303f607e442245af8b5e07dc0fe88268b5f23440fa882c8b23223c42e840b1111125e4d1835088df14340f0446b8252063449d40c18b5e0302234c0f102210c260c7812906123072215c56f0b350ebe1d883af084a29d21e6c11d023e0494341871f07230afc50440af815e1644318863508561734235817e815f11bc23480af02fd05e61bd83cd0132125c03d816102f2173c2e385cb0bce16c41c84c1d8252063c0c34c1b840e06da435c87d04aa21aa50dca1b02ce245a030c0fd00c1306608f8ac8957b2af41384c179682057260ac491096d2dbe09b8294955f05b45574b6988922da259cc46516dd04f6155813c8b1f0f2c2c74b0d88062c32295c4ad0a55173e04c85cf075d1576271855c94c308645d38212900b0104530435b87da2012196c32d06b52af655e826c955f08e407b4a1d809a24f2508c4ab142127c619d84168b0f0ae4517452b86fa14ac267858713e1281e2a78a1d140e15da2f7c4910bde2ce2547caaf0821169e2b2844b07fe0aa44da85a70c3a0d1449b8a8e881b153c2064acb959624a2543c527150e26da609c4eb09f1009621f8a03004a0dc2375c2df0dd52a562188a949823181c607c5f90b8917d62fa857a8bb3047c15985d8981b124458b4931823e24c2520c459057229044fc4931857224c2605c9d7083a11744ac4c0989ba0d0a33fc2b9056219fa555c565054a2aaa603c02302312f862b289f2955724ac55589f2855b0ab45f0431382060c4a602c0e301da0fb405845d588ca042c5f3422f8aca17541174c03844214fa5b5c3f316d5300601f80f902a92ffe26b84f897fb137426d89d08be3007408945cf8be2173c0bc4927896216921f4c3e9124d2fee13986f897ef132428e475787be0f4c3ab4bf593fe110a499c11f126605e25b9c3f306620e824d6c2bb176116fe1eb85be8f5300b400745c588aa26d22c6c11f024a1a2a189c16d16e509ce18682730b1a1682139c2dd04e60a943738273056e1c5c5468bf50cf509ce139816104421b9c175c2eb024a1712139c27317ee1c5a139c27302c208842e28421062509ce37a8ad70e2e0ba454682310ade2a9433d811f061e0b9436589ad13920b440b6830d04e608b445184fb09ce2db44a142738cf6116427e870109f6011c3d488a30fde15340ff80df04e6148c00b811297f30fd42914b4f803e01a41028b4e97ef2a345faca190de9) (ReplayFast.packedGroup 6 0xba436e80cd08c20bfc38b8a6b0c620bec37383e30e0a2b84291849907d60c643858361045e19ec213813c86c3148c23084af02522a44315836106ca2ef44c140cd819a1c021f1c0cd07e21c02066c2ff0e2e0bec37386dd145a18c42fc856709d61b7451686310bc617e431789370ace17a422480cd13e60a7433d812908c61dbc548864f01f200fc1f18b690e0a289c24d8bdf0e1517a638782ff0e2e126436e82fb05d215fc3738567145a11543188a310bf20a8415585750db617a433d46dd85ee1bd2353c44913fa2da233ac0b70fb519c602080450ce918ae0868a0a891b0b8436540cd85fe1c5c17b86f50afe033417d82e908b229a431885f9136a1b9a066c0cd0cf5113e33882df0cd9060637b82df0db9033617b82fb05fe0ba4227862b0582060406686df0dd215fc2b1844b1436118c5ab86e4819b0ba417f82f70252064431582c114120604066844f091a111c3538c1115751a9e38188110dd9033609481910c560b0450482f705fe033438a86f30dfe28b460786308c570bdc37a862185be1b6a227c3190d4e0644094860b05ee0bec17f82e903021bec22786210dc61c4437885670afe12443154621832204a430586208df7282431086fc8d4f0644094860b05ee0334379870d0c420b0416f86d8819b0c64094876f08c6064435381910252118c0ae804f0ede2cd417b80cd1436031441685210d9606bc21041818e12060409481910df506061e281290322028c0c0848702ce0f0421789168e130f140c8870901460c7446d47098252064450487350dfe0f3c3844735825206445048b350e6a1c1237dca0907a60f7c37d4a019402078c1d5c4cd047d033606686a711b50d1e1a383cf0a4e0eac5394a6586aa17aa52cc1c71205293e5d785e09497064459888dd1049244e086841a9003200448942eb857e2a82152c2a505d528de11889a9052a28962b88c1682f30be451240c1813208940bc8427018117a62a68418804b2f741f8846307ee17a402a832302ba00940aa4423950a108c31749dd803a27740894973823e05e224bc973092d273e4e789f8942f0a1c3c2406182c21134030480582462012306c45d13a2275c19b860c93fb26cc09f49fb832a26f2013cb13004e06ba4f0c397149d261622f89d08a2707c428945b583d22542289c9851102144c0f4889b169616d24d7c49d004d2616289894e811b002404645b58b6a204c0f8881e92cb22040f8888c929f07ec0f6889c91ab07a429048d383de226a2dac1fd03de227210bc1e90121010e08f8459056e0f8c02185b5042d22660cc8bfa9113064c4de486b824604f2013c027146d20962a4848915010f4615f856f05310ec61a383d1076120462b38af4824303f4207402b8056048409d44a784fa0c142c28441094e06123c1c22703220ca23c0c10f104d1dee10e83288ebb00240474175892a03f40ba43338336118c160810d08ae05520b2c089090e11ec1f989a716e60594078846901062f8c0834089890e11ec1f9833301120e823a7c4e305a209844b244938252124a3a4c4d918251d0627188888e7305ac2c2830505ad1cd61eb83cb0df50eb60b08099126503061bd80c107591cc60de878517a51cbe4b1832883cb253c282807303c902d605a813a85d70584175407180e202aa392c815016a1fa2390cbb906cd1c6e2568b548c5304ac31446c389862fda35dcb9714b9192e56a864a8d6327f438746af85722f1a1aec35d09f51aa60518b308d4f04a40ae89170196296212bc86b04ae2f4232fc25511a5185612585e6809b013402985d5801e169e4bd8b9085870b0c5dc4595832a2bca2c9c12d052914d624d8bde8a23005c08c44eb855627ca274c4e70a5e131427c44a78776166a249c18f08c63074036818288d704ac026893a88af126432f8a5487db10ac2b788dd05350f361e6888703f607b40fc88af1132082440b43cd87da21940b98817003e0f321f6c023079b06cc26284df115e07c40fe88991582205a1b9c40508fe1204288428988660a241b942c385120b0a1b9c1c1038600e4221434d869a218442e81c510bd0d361a68173101d0d360b98815038a20421a4c34904a60954123887886930d24124825711a90d26434824b10d90d0e004800500ad0cfe58f81fd03e22092151c2a315b5085e22b89fa819b04a40ae8917019a059c0c0416580aa119424e8331134e0fcc2ea8371020a26240418a64818f056455381548163055419f8522815f002c00680aa81430014058403d815e02841b982c1007a065c113831902ca0b440ed81dd03ce031c043897b05aa16142cf41e78006002c08c8b38815f0dcc15f82c1007a065c02a822716d6119405781e71672055c093823f098e132c26686a912de0d0c1098005018d079e02a8197044e00f41b982c1015e03b41f680e301422d8c15f8b6b08ca03cc49184c7099613e456e8375069a2d4c08c416580aa0fdc27e80ed139202be043898508d502861b980a1007a065c02a822716d6085c043846b01f2059415f82c1032e0c6404d81e70e7601542328349032e0fdc2ce80eb1406025c1a280af0e3d08be1e58a86815f1c8405786b10e4a1ce439a82ed0796164a057c44b0e4e1acc1e6873d094e0bb405741e780aa119439886af0e361cbc24a83f7094e04942d34165832e0dcc10b846b01f2089c02a8b6b007a)) (q (ReplayFast.packedGroup 6 0x82e261851e83af154c4eb41cb8b3a19e20d4c2571782109a0adc00314fd054e27d853882970014537411797022efa07fc2b301fe153c43e411385860a6a070c4d709aa274206dc6db0b0a0b7c37a40cb87ca195205ec197025a0e4205bc96f13a102561098adf0d9501961f3837d14f6271a00dc2bd02b5004e03287bf00261eac24184810806101c21c842d012a006c00f80cb04be099416c87c5062202f406d80b701c20c7c0ae811281c3006c00987ab0196007c39a40cb8196006c03287bf01c21f3c0fb81170f8a0c4436480b780ca1efc20381cb03ae1f343dc878700621ea45bb8797016e196208bc0cb00261eac04a84830902096416c814b05ba045c065879908061dac07e81530d1d045e06580e10f9e01943df81f7012a004c3d582590f86120424182d90d96045c3e381ad0f0e1f340e687b909da285c1b9414b80ca1efc1108754822f0c3c163875481c3006c00982110f55032e3cc80130f56025406582610fa603843e4840b08061c3a070c0130f56006c03287bf08062a5c4ba83970641032e3cc80cb012a10142018abc81b71f0c3e2843708721f1c14a8277058e1d12065c09500261eac24184810806096416087c305b21e8c18b87c7058e1d9407e868c8037004c3d5878f01b6038400d80ca81c3036c03287bf0f8a1f340e587bd0f71036e3c380130f56025403287bf01b603840d687cd12be07343dc40e180ca1efc00987ab039a075c3e687b90f8a136427682bb154606ca06dc0650f7e1e3c0fa809500261eac06d8003035600643648787039a0c4418787cd0f721f143e382871685036e201840701c2044c06d40e18f1e032c0a580130f56025403287bf04ca1f140eb878681b7032c3c74095812a1e3c00987ab003e25243e6409580261eac0658403080e301a032c0130f56120c2408405080e019404a8259048208fc13f82d6812b019400987ab017a082c3c7809504ca032a04ac0130f5602f43e180950902120c16c8065041a1f3c105878f08fe11d44b787c9074e0e3c39182dd058e1ca418a87c6812b004c3d5824904961e643a087d280cb004c3d580bd041a1f14032878704161e3c23f84370872073c3dc87cd132a13b426c8373012a1e4c0df8003036a036c14a825f0195036e4c9859914ce14ca065c1730f3102f605e80130f56008c0d984d90f9902f600987ab0f321f345a5820e80cb019405e87990f52083a05ec065005a032c55b87a280cb004c3d580e100261eac05e87410fa6036c3e28019090611fc201840708ea082c1068077001e094401880650f721f3c3c787c500261eac23f8437087211d43e483a7071e1ccc12f82970f8609e43a540bd80261eac3cc80bd00261eac070cb490f99036e00987ab0032120c24084030b8e1f4c00d879901b62a244a882590f920b64205848d0ec9036e00987ab00361e6405ec20b041d019654b895706ca0e9200dc0190806101c1328151022d004e3e6801b00261e6200dc0e1002e1cd2009c0db01c21fdc3e280130f960dac0a9805e802702f40d280130f7e08545b386cc80270f1405e81e901c2100c00d87c90026134412981a90ba2177c06d822900ca083e0b9878e80cb11fc23a8015041e01941cf808e84530f143e4847f086a11d41e081730f1e083c3e7839f07160cbc1a983d481b708a43d181a5017a038406d821284531f6c070c22905021efc3fb87c5048e0a043df822d050203843df46cd8a761f42190c7cb0a7a1f3a140c1d30f0d08a63c38435085a07243e687b909f613b45ff8370817b0a0411480bc850302f43fb87c5048f0c843d1415382a61e8a05ec7bf0f9a02f40e287b8817b07cc3fb87c5090612040e9878714860a1c14087c705ae1f0c1878247058e1b2415d86cc816f02cc05b80bb017a1e3c3c387cb002a00c45a247f7838e1ee43e684ed168207543c340e181c21e8a3edc0d10f45052e0a587a28e6b1cd43d147a9802a101c03287a887ab0fec1ea87ca8e6b100c203814b02251c5638a81fd03e220ca38ac84503de23d2297c9590e822742255c4c3098a14ba1dcc4ab086a0ee424546158bf2278c51a44278c2a109a12bc257049e0934128886c81e703cc0894711901620fa386c16b15690a2622082888beb064458040a180ca0282196c3d706590f4609683d082431134090445788b6115a287c20712ed08461088b1a80eb01d4287452b92e2132430045298a5214aa196c44b06590ece18183b28b7f112c2df445588aa17d233fc16f12950ab6156867e8e1312644cf470382522cbc04d46fd804609940d746fb893a27c2378c6f10df623a40eb87f68df723ac378c6f10df607343ff46fb92061bc60e581cf0ff907460e886f111ae072c46741d1918223ac0e888e88de3071452c46ed800a01bc1bc45399176228c29c88b880a7119402981568dd309f422089da8dc70bdc0518ae28dbf17ac318834684d7274413584168dbb097c130841c8cbf180c25a44258a26229220fc3c9091e107c21284b5152626da151c0fd054516560b585948bd30ae411745e78afe29f22b3c2ff163113ae0c98bf888931f6451d8b60867f2d6c19f44278bce197c12885e687d7117c20b43e388be244a1b0c94f12c908be2488a2f0852186209ec397011d033618f80cd05fe167a066c2fb05fe0ba436e87170dce29ac31885f9019a1c3c22589b4819b) (ReplayFast.packedGroup 6 0x135c2c2818f0332126422d84a90806173c4a383030ade1c6c09684ef022608ec4cb810b029a0a6401d897b0916141c1db407589ae2fac18681310166067c0b5849908b612a42018585060a122c0c984bf00ea0e0c1c282e5014e000c08785af03ae15444ff863313b5029e25484990806122c1c2838308b60d3c52b80a7020e12e2172c403095212641ab82e480eb05ac2c2830500e9064e0cf80af032504c618685a10262193a057c30502d6161424c840307022844057435782d6161418083bb128d064e0cf819305cb138411441938b0a05ac24c845b0952100c180856f026a1352098c193026219ec124c49908b621ac2e4892b0d5904c654686e708b612a4201830304620a6c09b81310cf6126422d82e50d960924087882706ae1c022edc3cb0932116c5328a9a80eb126420184a9091601d416b438189521264201816b0b0a122c1bf8381060a116c2e88a57001e29c401b894513fe154c5ed44a782d6129a2e8c10f0df516660828aae853708c4181856f131e0a6a1e3c1d7099d0dee1bd83c68973100c03881d717e9044e096811305290f1e1e38a5e849325ec00781db049102be057892e87930f2425c8aea8b1f0cdc20d458b88062ff44b544b9952612e219ac33508350e561ca821a8213027c0cc81290c1628140078109077115f6011821a82bb04ac024815c8a3311ac007406589360192226c1370c4625ec5f842a3889a0a8a28bc5190a2d15c60c78a468ad70b943654289860e04d414483008a8712544fc89b3024115062b7830713890d46182816b05b5002e005812706a10e3e204838e8a5f0b7435b4349861a0b8c1a4452d81be0e8a28fc7570eb21d5c1e7876087d3028c1f44513893e0eea1c7c101071d13b617186b289af0b7437a44a585c61a0a052c0a5014e003a211c57f094a108a26ac0710885134e2b5829489972bf410a449782120a02012c03d0049115615f89aa886b000c3ae43ed8ac61aba09cc2af02710ebe4f1880486fb121424382d486670be415d831485d7064411382ea85232894148432185820bd419042eb85f60aec194428f89222b42145c0170c3d0a26118858507d909ae51084290b0d092e1e983ae848712c42cf40838106176a0e1c4150c0e17e422989b481ab0644371402f833a2f7422d8499049600bc13584ca805f06745ee8523005e0c8c06f80d482a7054c0fd81fd1055054e42981f911bd035627d80338fde22b40ea888a805f1264125845b005e2be4018852108421b2a018c21b04262ff45d2402f833a2f741258a5502a613ec06a859d0386090c017805d006200cc4a2828b1775090e0ce8bdd038613ec22d840309521c820e1c19d17ba092c52a815301aa126429183ef080612a40e18289173a090a144c19d17ba092c52a815309f6148c1f7845b080612a4134832905120742146cb4d08410a2e13481d0838706745ee824b14aa054c06a8553038629fc02e41c3833a148c1f7859d0932130c26281530aa6131c5ee824b14aa13ec06a845b080612a41be858b05ea070a116c2fb0135054e22d819d0a460fbc2ce849904962f7411684c3098a14b45fe819d17ba054a144c28d051e125a135c95904d5090e554837c81ab06745ee824b01aa0ccc399819d17ba092c2ce852307de0354199873d0e6e116c2c7872c83870ca41b38289092e0a2c0e140d5833a148c1f7859d04962f7406a877d0ee21de42b186df0bf2115206ac19d09322f74125859d0a460fbc121843509f60354113814b8a6614e208bc7890e2d035606a86cb0a2a06741258243022e12645ee84350a460bac19180d911c60cfc5ce81e3000a052c52a44d180ea122a175c2eb0e121082175c9df0841045e29183ef0932116c5ee8403095225644df81170fb22d84266854306f903560ce8bdd08b612641258243099613ec21a80d50d9614540d388de81ab06745ee84fb0a46116c20184a9044e086c06a82eb0e41132e4df852f171a302a211c5e706f6108a21ac45b17362ff411643b988c6063c094815680e300dc21a848b077201c21a4cbd50e5508fe11f834888eb07443788019174d070e2a085728127070c0018009012510de21b81ed03e6225a21bc88303d62202216c42d086e07ac0fb88ca886f23440f888c4885b07cc0fd8b78846b08d44bc4411882223bc0f988c6882307b40f588cc880b058408f89cf02e90bc617886aa87ab23dc0fa81eb10790f4641881cd0fc50e5e38a81eb03ee07d441d4393899615c45be41198016000c08c43918a2622721c7ca490dad03d600380f507250e2e2618a6c86fb052c2348ae486e7134c1b5c2f909f225b42b68aa4862f13b45a0831686a70bf41e8432f912222b40e3888a865b0ae40304321938204b451b4317825a24ec27d42b385660a4218ac9a9128e08c4159c4f105650c3e2b78135061e0a62188c48108550c3e41288dd030d0b660868154815700b405680ab02d22c641a142c393462d0215ec4ab12da14cc255857c84ab0b4457382d684a30af412a8251110d0af6459824d111d0ace0de81bf0ade2dba14bc4c703690a1e160805e8503065c027815484ff04ac50e42798202104213bc2df0da9094e600832c849706745fc42498b0a0b6a079c11501e609ba123c1e3157207840b7848a8483078433f81e2845b2d8449a899084530c14386406f80de02aa107c3250a45)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc0c88409070a123420a86070bf212442f48b170c2a2acc07c80fd0e7e153438783b50be90bae21182eb0c6d108e121849108aa113417f8469070a06442114469962e1a12226c24308aa1244170844c870b1ba41c2873888ab18ec204c2bb14961502062c4090d350056062801481eb003407a400b880e002a18bc3170f250f2624783c887a30f44421444d962e19aa211cb170c710fee19188a285d71244175810887d300d40dd813314e10f7617086f4879f18243098a38879b03f4334406d825201b4519422d832208b21e5c2b90af50f1e43a89050816243a1ddc5c50e010dee3a3874d06f61d2a19cc10d06710ee62288c150c060ec632e83b0876f063408943b588ba163a1d9c0a307d210fc0c343b1949a1b9a19ac45d06690ce624e8338833f15940cf40b188c6126408681d701610eb62318aa0808f011c35340bf9142206405f87ec874b0bb4454438d8afe18d21c2c94d15c5064e1ad8192870701f41e5891d01b221521c0caad0a61080e282820312a6147211fc007003a08fa182cb930a3905160a28304811b000c046437983d2078a1b4c069040a2b1a184c4e706110d5e00c8b8c86ab03dc50241b1836206bc262885886a311e4541431b86360d82181c671060618da1a7c1bd0376130c00181b2869306ec0de800912c10d1e24e80e0862b2ccc23282c484030804560430f82a22c82106c4df041a2d1a186c58513710c261da8942802b00545cc43078a1a16c2182c3690ee60f5c3bb4303808e1922172c8071036102c41042e3898e133428e40b18fb2116c24c80b085bb04442348baa85b72a240d7802302a90ade0c889bc856b145434a406d80da061a129c25316d10a5615f8197044e0a92148c2bf025a066c23182f505220a52152c2f506510a8e19289bc85370f2c211428981fa1c3a139c0cd0f05092e01d86f8849325ec12a422588be01b2110c03b0da5067e1508a76833300ec33941938c462e2a0c7c5bb0e01062e292842a805306ac014409181221274586418581c213e20bdc58308f2117c08683c6827b27644ac410f8a4e092a084cb170cdd00ee01d8ad680e30f3c09e403b97de135c01d8071061a2264087407185c600ec0388a3f0d8a28643594071807601c4171830d021215c435641098cc61b1439e8109061100ee0c5830d17f6061401d817b0e2e251c1818525097e12ec33d82b7080a047c5078543031e01e4358832b0b7a08c4309837d07421c141c68c0282f705840c28bd90b1a05ec2e489e30cf6063e22580fd17ad062e5f5807105c6062c0c788890d59063e32882890c85062e33d86e70aca061415185ab0c4e2dea087c0710c9d0426189810880e3089426b8071030a1c5c171810f128e1494181816108961b6c50c8315053a19ec07e84050082062c05c893280e3061438b807109ad062e527811a80e31ab4110816b0b0a15c405982e3007612a40c58289026a15bc4de830113ea1a0c08a84bd097612fc03880fd088611fc3cd879d0e72080c10083dd074a1cca0c5c5710dce2ed433d418580761c3a09ec5270a7e18440a189c3068d04c60c587028243008409e4113860e0c3a060c2fd08a902be2c28350814f0b0424b409984c22e5203ac4950241016e01089e0808707a41e64025833a009201dc4d70076016c0218a3d137a0c345fd84ec808700ec02d89bd061a010c15b8bfb0cd1010e01d805b137a148c186804317f22f741f78bfb0b42251c29286bd0d72176c35f40438076016c4de804300e9016e15a830d00b6026405388990d59029e0218499014e19543218419125615342e485f90aed026602d803b061a2fec35a82490cd1016e01d830d00b6291c2d0405b807612642548403061a016c25385a080eb09cc31e405b8a46116c29a83f50b4202bc0c240438076010c02d8a3d00ea0d2202dc075044a016c16e852f054a1d1202dc043007601d418685a10166016c1a44075861a00ec2d080430166148c24c845b0806026403a812d0b320ecc38d830312220fec33f898881330c3401d85a10086291c29183c508b6100c29a82e300ea286438d894709da1cdc1a28525044a16a203ac30d007616840218a470261010e26b856b0132063c18685a10b0a126422d84a90806044c03a8231053611343c0867b00861c0203ac03b0a460f1424c819300ea1d2c06080430e9a2db43a341938d1608941524113861a00ec05985a1031e044c3564099861a00ec05985a1031e044c22d84a908060fc429a85d1056a15ac04c84590492064c0cc8be5026e0a6a0ccc0b317120eb43a641938b0a116c25484030d6a08c4226829a81330c3401d85a1031e116c29a82b507e202cc0898523078a126434886970cd2064c04c8aab0bd60ec45f6868a83270d54348418f861a00ec2d084990952100c0c984a705c613b4252818f0e662db44b987368327116c186803b0b4202cc1f88535030a063a05dc7e50e4a02ec33a418f85c613b425280430e5906162c2816b137a09f4182818509c204cc03782da829b126422d821b042a01a45f4405b821a1f64291849908b612a42018129077224441b2805b0c5200b42cb8378822712642548403015e129a03ac49908b621ac2e4892a803704b400d403b861a168403a818f033200ec0898131844a043c35641138c86195411082a4821f0a9437340a785c6194201dc075061a) (ReplayFast.packedGroup 6 0x2af407c82f5139a0004059806d04620df4566870f088e124425b85ff0c0a153449b826f081e143c1b4832b074e1ab40b083db0e09028e4d88774808b1b6c37a801100c61c3c2238491000212dc301865d149a1b9c4d887170ade0d4c17e812d16760b043048613016612c41f280450bc214942158481090a0c9c4c78317116e22d4217846505920ff444d83070785011638784470922000425b86030cba293437389b10e2e0d4c0dc82fd058204b411980c105c21b2c59d81610c0e174c25889ad0146011407c814f04be17bc1ed80790e0a086c28b89a309e20c42022c275034a088c0ec803f008a24f438040a3972e155432d8b2c80c71c3c2238001002224a433d860713c618142e186030cba058407e811f14b602d40ba40018e1e2b2c00080a30c89000605280a300021c3c49486070bf2111c4da86ce80031c3c56580010e1e018c05184470186065c14a80bd057e0b6c07785ef09f6222c0fc86c681df0bd415f8197017a04b438780f902aa0a040ac8a9d17062e7c14c823b1682130c1a0855b02e60b92061c0a30cda018c498870e815712cc35c40638146018c052cacb0e1d028e0008491162e1b9c25883330b3d022660686a280ff065c190402b8e820d5c0aa40018dea1c3c121802b0002004416f89290c12184c328807f1252180c32e8a4d01030b7c38f407f832e036c2b782fd017a0afc2cd85250e5a1dec51c406380da1a82015c0010022193c38789290c06197452686070bc6181449b82c102c6065c01582e10d9600f4113874706520f7c12982e90e9605f4558808b012e2d7c1ac402b832e12c44d682270919004603686ac80030204387867b1252181c4f18605126e170c301865d02c6111c1ff8491094203f44f4811f14b605d403a82cb058e03bc170806300560044238838900fe00042d640818e1e01b41e685e90cd101b601b89268077132c10d40378186090c044803b16c61244051806d02621c3c0c681290ace11ec488845f05fe061c0b4816709062d8c25784b1044a0294007829d015600dc22185610ada061404083c506ee147a098c101033e185c1f2865280db030c01d808916c612440368b170e3101b605180c30076063412182ff0ace12245b182c106520874036843108ca166c29286570eb60f3c14740a3818600ec12182ff014606040cf81310e1d06065b181430e4d028e01d818d0252090c17f81870146030c0448b630e86050c09883d30e321c3c0808616818700ec06182c10c41030e3108491162e00ec0c681290c561c3c49486090c26183c2d9824305fe0ca410e8187012e159c244808903020f94061803f152a24ec2cd852514721d1a0c0c65502870634053809a828313ec2328748825f1d044b780231611022601d8243057e0eda01dc03b0282050c33d84150112114c0c04089896202240a081a3137a04bc0a141418cf6050c22984150c0e278c14f86e7048605044a389bd03060c020a0c1410cf6022420a860713c6050c07d8139021d060e19288dd0a81050e135814282cb076c12a414381120504322410f8cae027e16f86508113027c0448141055a043c07d822e825f00ec375410f81120662057c0dd06dd027e0a082210113043c04f8089015e064422a827d023a2b22057c141013e105430385f90112100438f40898282043c17f819101b612c42b7854908e6209415b8b310d5214940448097015e0b7c3b183c90ebd02be39b83c90e65027e04f82770282043c17f8191025e036c25784910962050c211816b0dd209f406a8ae3086610e421f85f50a261a2c150833700a222141b884e7061214c41d580ae8287027c13b8141021e0bfc0c8812f01b612bc1d9814302d61ba413e8189086610e40b2870f022a1564162822d0202031443e827910fe09ec4374165893a141c1c08afa8287064408782ff013e09dc0a0812f047a050c19d89a7066211741f98111002e0dc40b2843f03050cee04f868b04ee1244150c6910966181c2fc82a117c109e61e9868882871c3c08a8559058a0404062887d048a21e204fc2770282043c17f819101b612bc25881350ade1524239882516621aa42418089013e08b434a814308ba18344f58abe8287025c2928491077a110c22284b50c06050c5748696845b1c3c13c89391575027e1ec83d30d25022609a822d1662027c2438483056e064409784af010602241de844308ce0cec1d3892d09fe0e4c58341818c0e278c0c04279892212c43878699018a09e213bc1410cd9060614f86e0821f168c2048141021e09dc0c084150c0e278c229844f089910260a0810f084609de0c8816b05ee2bc412a86ed08120b143c1410f832205044de8b310d52025c2348181082a180c08782770ddd11a659880970d52124433e867707a6043c228865e88ab105430389e308a6113e14f82df0e89113636787c10da1108e0a0844e8813280412a43b594ae0cf431941418282249a119c23309a50e164a886dc82830504135c491051e181c4f1826b0cf50c0e193811285d7133c2c0842b0a1613fc10a414184860bac0a0864f09222c5c17f84090f060a7420a86070bf217a430a8ab3145217d407c87470a9a0ed4387414185d612441c28141162e191a0a0c2eb070a0aec20a860713c617e422984910b0e17a415c8ab3085203e407e81410a9a09d438789510836117418143858486)) (q (ReplayFast.packedGroup 6 0xd9c1338259035606b44c8837d05a20d041038205074d00c600582c100a21674143834308c22f34018825906fa272416886c10982081c5e2814a80630d0c1f88aed0faa0d32005c32300760144162800b00a6016c01881190102248405d864e80b70b140a8803080a700ec23180cb093204a201dc16f010900c60058051058a118c2548053108e2ee401d80cb0932083c3ec803100b60d9a01dc2c500a2118c029815702560204005803b0176049201dc2c508c6055c093812b0952211c5dc803b09f60d9c102801f0491020605080a880770b1423184a9108e2ee42ee803b003e0c5201dc55906ce2ea44c3803b047e1b6a029c00b00a2014c107845706ca1f62029c081058a05243ea800b00a2167425481e700a625ec0428aed001e298420380f7059e04845e684770d8214cc1a68141174e14e2092c559024904862548b6d09a102160068164801701441f884fb09360b1423185350b3a12a4042814702a2002c1b381bd0376070427989450231002e162812f1796130c26385730015021602882c508c6126c26080850242032c1ca87d8824b192c09b412180a20fc4040408580a20b14231849b09820fc404281210fb202062ac84fb01010146028859e814b124422880a4823f099413382591392275a083c01705b9032e22f8107019503be00480050b4d023e094808f01dd03562c880a39146074c3f7405180a2028c16082bb0e1e00043a8844b136a18944ce8a8b027502ae53b86d881470be42c2805101560afc3988323064a1564051836b09b200044f288a7111e071444a40ab864a156408a870f000227941c7886681470c942ac80818d6222f2028c2f90b0a01445b182290e72076c15182c5046a08dc12e825b04b2020419282f913962b8c37484330266106c1da806e81031ce40ee8191044e03544e586e90a6210cc09984c313b22ddc040405181460aec15f80510cca1aac35080fb0bd1014605182bb057e014438940a38146117c092811f015604f419283fa824b0be44c3809f06d62eb44e480e081570be42c28731014600f427d80aa823f303438940ab832e0b0444883fb039a07143f7888b009e171c06540a381460684162829d0156049408f863f04460fea08fc565023e30345da8640824b068409283fb027b088c32341258aca04240e186af0c99028e19282c505f2161439880a30d46159414e811f024604f208fcb150ccd028e09280a30dc902ae17c80ab09f5028e162868b023e0be414e84910c32294c04880f9012e00fc04f80a2824b0b1417c85850e620424092813d8aca04f42b2822705f2291437f8a630156228c0e68890827b12442c341098cf21244084413b981a1a72036c06d0cd203ec57786b4826f219c0b988208263152c2a382cd0a5104a65f48030811f12744e485090eda076c003808f0076136c040410792de1d045c68417000e1db44e440ef88be12744e480210836042c4918a9900750086077833d00420202077c08f0076137404040cb88be25bc4c2841b1392042c14b89228187117c20180c28067161417c809f00661cc419780b5019500ce4a380ef016a00ca077c0cb00670cbc59f8032819725bc0ff8509083903060e883570de102d60ff874e80370b04086845f04622b3400d826d03ae2d1a022c313021a117c20c827504e211e40d5804504fe175204fc4fb06d6130c04f40b389b20daa055c45d06d6130c070809f04b62722051c227064a167c07185850e62022c1b3825916520b4204fc36b13320cd2048c453023e170457b40818426086c0ee851a808b097c09e841a80530e7c10483a0802301b402284510052004435e8aff0c0e17e41af404580520ee437a402980da1ab437a862100521bd4248815f0002011438b40298052014633d811f15921b6a014c0290bfa181c4f1867b023e2884327402980a2090c33d82bb05fa1bd417086cb002200042b785fd0c0e17e424885bb0b0e2acc2f487010a9a03e40148a510e1611e40c5841e80a30044382402997160d6c0c98137020e014419b808700510116086845f003604b420184ad0ade0d4c31689a3037d004637a86210022000424e809f08be106408684170a9a269c195804501021d6a022c49100da0044000809f093a10642a6810d134e117c20b832b015602cc02280910bfa180c303865d149a032c54f8746808b124403680ab014601141f040ab8d720114055409f8022000404f89a701f217f430389e3023619ea04fc491031e19ea040c5fd008b0f9454f860680231bd4000804508a200444d88c150c06197452680810cc6195404f809186a6117c201871b09ea04b415f80c105fa12b424e8339083228f4119817b01320c9c175809108562c3c04a408188a23054301865d149a000422f8403096202d404080c380c6167a05ac19708a2305430385e30bf2000424e82c10832043451e82d90a9a269c01f85750e8e0f7c4f740458dea114405a8c150c060b7c1d886db016a19ec32782bb13d20ba408f8451182a181c4f18001018611744d3833113aa0fcc07c8044818712440c740b580da19a400080b5134e03e42f440b580da12442dd86b880c712b409683530ade263a022c13b04c600fc50a40018e1e2b2c36d8491162e0114031800114321b9a000c70f088e000403684910d5a0296373846d0e2d000603182c1008a08c417a812d0466) (ReplayFast.packedGroup 6 0x654356864f006200ac0164031802a005c0cd867a805b0fb438b402b8b3a005e2cf802d006e00540c680030062198434e804105722ed401587510606005c2a0402d8e2600b4000801501860682023c45f0806018a016c713005a17f430385f908a226d405286a2805b0054001802d002201140268327008d01360088030808f0c7c008804d1201011603086f2805b0054193804505f216143988015034200b40008031008e013615486e4808f000c17c85850e620c4c473890306d613ec0d6804d119a07240154045802a0c9c17c85850e6200540d0802d0002011c028402d88be100c17c8585095a000c0168045021a154c04f86f103a206ac3a7809903ba0b544bd89ff0c5100b617c802d0006117c065808f00a60742015c3270ff5005e3de8902802b01640158003002a0bec09a81870c9e19ec020801680670ae445884e91159005600a802b0c9e1c5c33d83ed0d59005601580590b3a15bc25680330022017c330800300820ae43f5801500b5017e00881ca8067000c02c82fd0b3a00ac08982a50666017c03780410572161400187eb020e2194019828880df19843218c190ca1017e015859d0d3a00ac02c82fd0006251c159823906660a94000803302b6044459e8023065e2c74128868280b7216c456805f0f4e0db45e2862d115626ec05c881680b301643734017857200563f58b99002a005c40b817310c90166015867b176a193a015c05b00b22d9407c8003005601d417d82fd0dea1ab4231806e80eb2d9407c84630b3a124c37a86ad00df058c38b8563170e18bc2e1864f05a6284c38585350e09016e02c805b019a000c249405b8d5a0164001802b0dce1674154817706160e940bb830b00f222a202cc02b00ad011e1588bce8057000c023840308be00ac0968a3d0b32283455080630b3e12a424c806f025e0b0c197402b80b6011c22f84030006167c254806f177200ac18e8059065d00ae24c845f00ea074401580b680eb117c08680b100f6269c063406f8932148c22f898709f62f141b180e105b2155c4e8405b808e000c17c8585005a1cc41948059065e027c27d81050216146202cc0b5008a032a029c34706d5011e00180470642014c2cf83ad05222d9411c851080a70c844a38353167e2cf408c8154808f011c001805900a6000c38b82f30dce0aa45db40598c9e1b9c1548223113d014e2ce8052808f2d8c35640358b0a25ec16b402d85f21614077402189f61bc2001c05b00b200bc3878003004201bc07e82bb05820674113829d0b3a01d401680350e8e16fc3a540358246020402387b10ee900b61fa808b01d203b4016830f00ba06ac01a834c80eb058c24a819d005e11841fb84fd07e211dc570808500ea1d4c3a5829b0e9902161fb82bd077d01d609180fd08960ffc3d8857b0efe186c30e8625094617dc49b899d068a01d42f2813e81031ec43be406f85760b0414e844b0b3a1a2c1c6869e80431884001c05b00b200bc387802105760b04001868d0e8a15940918a408043016c02c8003053a167401780210e1d018637282ed0d55016e191805a8043125439387690a9e008202dc00300de016c15d810f057e0aec19286210d1a1c9c3b4804101f6158c11186af10c21fa414586b680b7000c03780810582021437a8319064a028403084590dce016c516406180c21a2a050c753176a1a7a042c6630caa18ec3d886568103000c02c806f058a043c0cd83190dea0b7c39e80610e3d01ee0d5800508b612642e8812880f31a9437b406f8b3a0162030c2ef0446228202dc3af0c610166001805780221c4a028c0510e1d014e000871280a3281c05585650e3900ee051888a8073281c340403184461932005c4ab0a71000e191800300a206544e5813308662bc417b89fb07d22d8c162800b16ee279c04d81ab04362ea41b380170699002e0018b6300a227ec17b8195058a272c099811d08660fa42ca859d02d6002c018870f007219ec2b18a4080731a7c5708a4080631264254811f0b160532005c53507e201bc02c82d104b600ea001c00b00a2000c2ce802f0e1e0a7401882bb007203f424a85630d6215e201cc73d0bb21b12018c051000600bc387800b0b3a0a7438b86ad05e60182005c051000600bc387859d092a0a7400582bb057e1a7c34180c5004304042b1857880170144001859d005e1c3c00582c10cf5002e14e8ae114ee1b6a001c0030016193c35682bb00a21b6c0b080fb027216dc2dc865d0b86296c5098bf30e0a17641f3820f0e1d002e00182bf0cf5000e19283190646002c16080510006096c13289c905a2076c010803106ce06f40dd81c109e6212c01c8944806313ec1f88921070d008613282c100a20a1c00b83f108c2015c094884a800700c4028800b058200840de87850f2606ec0e084f300722514387800304b20b441038538800706f40dd8039038213cc4a2838b0006130c01a879300a602ec21a83f106820352029c63701fa028c42e402180620144005803b00a6116c4c887d9023e097401081db05a1014e028800b006200ec2ce82c1053a1c3c0298259152e0b44102805b017e02ec05689a509f60f44040807b05e61c1a02dc63701fa21843f381cd10bd014e1b38ba9043601e4029805b01031b142b1844b0af618944ce866501fa046a02dc4050cf5014e31b84050c8500ee1f8849b09f6))) (q (q (ReplayFast.packedGroup 6 0x73c48a81fd03e2212410088f8809f200c0fe81f10fc608043fc403d91da07f40f888310402239200ac00b063a065c02280250582055454a80030d96013c00a81bd0692130c264851d00a9005602280250582000c0058197152a055418e804f1002050c1d6807f002a0c74001805b007a226c164876680ab015446f81ed11f901560fd81f11191013e12f8593069d0096027805509f602f40128955130e002c00189ed008a065c3658323063a05545048923087210ec031833f0c022ae40f081e301ca299c0b789c907e60c342cf40638006274a02ac4fb017a11944aa89870016000c4f68045032e0364042820100f20c8c0aa8a09124610fc09382d106e225fc0d486da809f01140058197009e011400580030d960c8c02a81ed03f6018c0ea8915041223e2031c80304121fe202ac19700160c8c00182db1115013e00186cb06460b6c0a9804f03de07e446487f311ae080c0e788c0808b002c191819700160114031805509f5018e106832f00061b0c5a0404f905621240f681c71072080c418404980061482022c00b00aa037c069819700061b2c022859d09f6054c5a384ab1172020429b88ba808b000c365800b01a601140cb802c808b002c0018b4709862d04271895115120f8c06984c500c6065c18e804f0136012402287a512f6167c24f858504822d445b8408183fa213a022c0030d96011441a405b80220bc2022c59f00b600d4008804480c7034c296400b832e000c04084fb00aa002c0428b7507e603b2005c00300c6002c160808113da1b2c210806912aa078a040c06300160b0400181b100061b2c0438081011302240f981fb1215022646f81f7119d021e0018b230d950206031800b057e065c00184f700d2021c024804f140a25ec2038081059e02243d980f481130afc00186c30f75021e00183670a5603ac1cc820b0125018e00186cb00160b040318adf00da2c94042c98116ea13ec1a5839b07322d62005c0030d9602140cb82db014e06cc26f8017010a000c0cb82db014e06cc26c84df098a0ca40f082f9001502160cb832900061b2c042806d084201a40f184c5099213e40e881bd05ea00da042c19700061b0c2908b35010a07445d881bc810b1b0c4c0408182a20d5201bc003006e1b2a03dc1fb03fa20a203cc06d00060c6c3654077893a263420e40758a2a1d2a037c003169901b610a842d0d95018e58281af003e01861cb82190d95017e1bf8969073d016e1a9859e808f08740234059920e242c29b890c808f246c29d853d123d00b601681fb03f2207a016c80f03fa2232010c1eb1012102c41b401b83ea07bc438840b11e1005600a8010802f10940f58390802b000c25882f5002a090c0bc89470b0a1b2c01082bf064a0c8c00d8053005a0b8c4c6870f002e045402c401b951206bc58289ed003e006a016c323064a000c02985210d86260424e803b020e00b2010c0010006090c0bc804700420c9c00186cb00860b9c15c86828043090c0018179008e000c36582e70d060ae410f85e90042240a02cc7a10bae0a0c14281a700b21e7c1ae859080b3069c445405386460c94028c05103e607ec4524051910607dc446401b872e038c29588a303ea0f4200ac2f500820aec001858909620054001804100360002026c81503e6203a020c0030db60b9c365403f8842266c216403d961e11bc2154039815e0dd201bc28d085900b627f8304802b068414940078456000e00a800304e6001a015c4fd08ee0212003c02b002a089c0018037033a00bc194870f05d2001c17a803d0072158c01f8a6b0c6217e4016867a807f1a3419686b6807b00540018037033a001c017870f007a2cd45b283ad01f200fc38085f30e09001e0038015006e00bc38782270006067419482e90d5a0cb433d40398d8a0cb434f4007802a00dc1138003033a0ca4003802b06160054001819d08c605740538b35007a089c19482e9062625ec0078b7703b6084c10c81ad1742146c49f850304be01dc3b78097013a0474356816102fe17242e585f90bda0eec1bd40378b3e00ae003802b0b3a1c4c1998010805700ac2ce8712805700ac04485fd0c0e278c008858505f212440008451002a089c00182b90e62288c04880f9007e027c378402b8b3a000c00a822700222ecc0cb867a804303e404f40078db6001c00a802f0e1e15641138003033a0ca40cf82df0042045407f868d05ea1a2a010c2df033e005401e8b3500420bd43af840d0eb500863a3840d0e95001e2cf80070db61c4c17e8015044e000c1948197092200ac2148ac90cf5001e02b8007002a089c0018aad133206f406040078b3e001c39d859f0002005400182271766065c17c80db0e620084083803706e61bc2010c2f901b61cc40018015044e2ecc04f84750de2074401080dd0192034400c896f181608640da841b08ee0774261842f08620f04298859a800f01040018015044e2ecc0cb803905f2036c02682dd000e00da026c003002a089c5d981970072027c34e82af01f621ea01cc70f022a2c2c07f8038800f001c04380230426109c4918569098e2a642cd849d026101060018015044e2ecc0cb8109055e2b3c036403785ba021c2be4021802a000c1138bb30116086c4b783a301ba0fcc010403190ee0934127824510d100b622c83ca80570ac4517401780021cea00ac015002e) (ReplayFast.packedGroup 6 0x12b4017850b013e002424e85b500990026000802700c2000c017859f00f600140048075095a142c02b82cf013e0104118805b093e0114130825904be1364272833507c60174378402f804e00a402b800100c20b3c2cf859b0862010412f8261005e16d4001404d80061c3c32d8020807b00f40fe80b6807b24240fa8850806f00c4009842680530c7c00b401380f2004c01b8094802701e426d820911aa023c05a80830f5a004c1cd839d0a02017c0528067007a00a42d2403d81e201e400a8b35131617c413484eb082216840b889470bf50046213801080670c9400b400d801a024401e804f02da122a00bc017006600040018051002e00cc00180690176131405540178002000c00b8033042210da019c001000600cc02981f503de225a019c003000200cc287804c806700cc45281f5103d00ce0fe8032804f009c1088024804f000c01285b5004d014e40981eb1029009e029802504be000c024802700aa0004001870f0a1e006a02ac49d0db9014e02480250006009c04589af010a02640008055014e000a013c0790a8a09842ae809900ed00960008003004e009404a803b006f1414047402580a600040128003006e0004024806d00d2021c4aa8378806f009c2a28001000600dc03687b7017201a403782cf059a01cc1bc408780060004044407386fe01ca037c001006e01bc0364073898a122c24e8554806f00dc27b8028806f000c01b8027063e000c2e6808e80a308240284059800600a428282090136021a013c027009200040018059073a0254282809b0002021a02cc0010006016404a8073059e024a039c02700b2000404a850500061e34039809e80b3009c029c209005100de014848908fa120c23d82cd0139009e0018053000201b401b82cd059e00ec034800301721edc013801d0152018c00580f3093a016201bc001006d020e1cc88d480ff00c413686da80e701cc0fa81f90f5d01d603a879503ee1e4203ac1f503fa1f5a039c79103e61e2a02ac01b0e1d00b608683ea805300a4001800101862c92013c275004d00a6036800180020c9c001802900aa2554100809b0059015600180550412222c0fd88b880ab0314001402980020c9c00180bd015e26040398002804f095c36d401184de1b6a000c029063a00040018043002a1c4a000c00300020044284802705a100a60018327000e01fc05680290646002c5a780551656258c060807501050156001809112c60c7419385b5169e143c03f80ad074e0d44014847b13922d4402a800301220e9c24e870f064e0c8c00182e503fa020e4578893117202fc0e380831119031644581f91039030e00180af130101d615a82a700e9030645781fd102d02fe4578893039e1fc205ec361000502c626f8023008901ce469889b103a07b4108888a807b024404980730079029e0538005183500562ce8014804f02c401340bb86f2000a01dc421007502e605c87af03ee1ed205cc1f303f61f5a026c0b903ea013205cc04d03f2220a05bc85103ee210202cc0910915011e02380588033007c00c80e6816b07a44be402783d2009a01fc1e9007d02c60f483848007000c36540af83d21b0a056c1e9036102360f4808c815707a44ad40a983d229e2053c1e912b902960f48b10814707a422440a183d22b1a04fc1e9048d02760f481e4813707a44e9409983d227da04bc1e90d75024e0f4846e812307a455c408f83d22972045c1e9036d02160f48bc2810707a45a4408183d22d2a03fc1e90f4901f60f4894c80f707a4343407983d228ea038c1e9143d01960f489de80c707a44d0405b83d20ea202ac1e912cd013e0f48940808b07a40d9404383d208aa01ec1e903bd00ee10d86ca805f000c365841b005d004e00981eb03da1eba019c81503ee207a015c0330056242a019c1eb03ee23f2017c70f004300840fa81f7109a215c205880c8037006c1ea4021878e07f4388401b80360084388402b83e223ca014c2f50576273439789a8804b000c02886ca802b00940ce8003002a1b0c4c08533022e22ea00ac02b004a14cc00186cb09f600541fa849b022e247c0fd81f111c223fc4a88ab9005100560158015004a14cc10e819d00061b2c08b802f117e14543b880710ef100be3bf877d022e14541c1402b802a00940ce83f1064600ac08b80328057000c290853300161b2c15a8697022e0e0c34a4025805e067401283f100550096001819d07de00bc01285210d9613ec382870107ae145448c40258abe12ac4be8064802b0054017870f01fa009400580030d96148401d870500fa145443a89dd108900ee001821f0d950096012802f0e1e005407e819d00061b2c01d83f109f6087c439403b833a00bc1f884fb0016000c37e884b164200ea012c19d0652000c365802505ea0f72012c19d0016000c36580250ea61a7c1558042804b00bc387819d0652033400a86ad124a1b9a00ac67b0017011400581970006009405382c105b20554081801509f60c5c2328a0908d610fc02a8ac3007a255400186cb009e07540e7882303fa274c461404f92aa000c365804f03f207f44e987f4809f1f740e387de807b000c365807b009e00f43f0405581b2020c501404f80061b2c03d803d10520724417403d92aa000c36581f913a6236200ac0250582029c022800b00061b2c00a8b270366131426f803d009e)) (q (ReplayFast.packedGroup 4 0x16d41d3400180060004006804900ea002c02b800700120df416889c90082167c2c2867f046a0044002807d0166011a002c00b00920034001803d000e00140738019001e218c02581448023002c02b8007001a00244e480030092000403a859f0cfe005c1be82d100f60014067800b00ae161425680030b6a166c2188441087a1d241e1803907f100360038b4f000200340038003010200aa006c00b00ae009c01a400780160004003400b802a0012003c029002e001402c803b01ae000c05c806d000e01a402b8b3b000a002c0018033004a27241be826d00c60e7c59b800d0be1001e01480570db6005c002800b000600cc01289c906fa00dc2138031007604542098a2b00c900160028025000600cc000807f0022004c01d801d007d001600b80030b6a007c00282110142085c035849b097e0e7a002c01f000616d4051870f000a001c2da80610162025c00d4005802e007c0cd80030b6a028c28780430e1e000c2da80050042008c47d8045098a00ba002c00309c62e5c0228005005d007e0208017000616d402b801f001201342878001006600a42cf8075139208a433f81a1005a0de42628b9700e1013602b803580520b4200fc0570006007c1b4808d005200d42cf402f81760182004c0570002009c03082cf0006010403a825f0b3e) (ReplayFast.packedGroup 0 0x49600a4000800b00ae001c006800906fa0b444e480030a1e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16770 : (runProg 6 (evenMask 217) (s16770,get4 s16770 0) p16770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h23 h30 h56 h62 h64 h78 h84 h87 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u60 := (R (R (R (R (R Z5584 u23 23) u62 62) u87 87) u124 124) u126 126)
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have good : Claims4 f s16770 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z6858 u52 52),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1124,(R u45 (R u43 Z2115 43) 45),Z3756⟩,⟨⟨Z276,(R Z7294 u16 16),Z276,Z276⟩,Z1388,(R u109 Z2323 109),Z4986⟩,⟨⟨(R u14 Z478 14),Z7644,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1610,(R u113 Z2712 113),(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z772,(R u109 Z1925 109),(R u109 Z3143 109),(R (R Z5855 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6930 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u20 Z1219 20) 56),(R u43 Z2214 43),Z3861⟩,⟨⟨Z333,(R Z7335 u16 16),Z333,Z333⟩,(R u60 Z1417 60),(R u45 (R u43 Z2383 43) 45),(R (R Z5222 u23 23) u87 87)⟩,⟨(R u43 Z521 43),Z1668,(R (R Z2784 u120 120) u126 126),Z5597⟩,⟨(R Z825 u78 78),Z1991,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R Z6236 u16 16)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z6976,(R u20 Z158 20),(R u20 Z158 20)⟩,(R Z1305 u81 81),(R u107 Z2240 107),Z4779⟩,⟨⟨(R Z377 u16 16),(R Z7406 u52 52),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1451,Z2483,(R (R Z5301 u62 62) u126 126)⟩,⟨(R Z590 u16 16),(R Z1781 u97 97),(R u113 Z2921 113),Z5655⟩,⟨(R (R Z986 u81 81) u84 84),Z2044,Z3439,Z6404⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z7176 u16 16),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1342,(R u107 Z2273 107),(R (R Z4896 u62 62) u126 126)⟩,⟨⟨Z399,(R Z7480 u52 52),Z399,Z399⟩,(R u30 (R u14 Z1527 14) 30),(R u113 Z2556 113),(R (R Z5522 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z622 14) 45),Z1870,Z2999,Z5733⟩,⟨(R (R Z1090 u81 81) u87 87),Z2067,Z3653,Z6721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6904,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1131,Z2155,Z3761⟩,⟨⟨Z286,(R Z7300 u16 16),Z286,Z286⟩,Z1394,(R u109 Z2327 109),Z4995⟩,⟨⟨Z499,Z7674,Z499,Z499⟩,(R Z1620 u87 87),(R u113 Z2719 113),(R (R Z5567 u23 23) u87 87)⟩,⟨Z776,Z1950,(R u109 Z3151 109),Z5984⟩⟩,⟨⟨⟨Z87,Z6936,Z87,Z87⟩,(R (R (R Z1249 u84 84) u87 87) u120 120),(R u43 Z2224 43),Z3875⟩,⟨⟨(R Z347 u87 87),(R Z7354 u16 16),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u60 (R u20 Z1422 20) 60),(R u109 (R u107 Z2409 107) 109),(R (R Z5228 u23 23) u87 87)⟩,⟨(R u107 Z545 107),(R Z1672 u94 94),Z2827,Z5609⟩,⟨(R Z908 u17 17),Z1995,Z3337,Z6296⟩⟩,⟨⟨⟨Z172,(R Z6996 u52 52),Z172,Z172⟩,(R u30 Z1313 30),(R u43 Z2244 43),(R (R Z4817 u23 23) u87 87)⟩,⟨⟨Z384,(R Z7418 u52 52),Z384,Z384⟩,(R u30 Z1468 30),(R u113 Z2511 113),(R (R Z5421 u23 23) u87 87)⟩,⟨Z599,(R u107 Z1815 107),(R u113 Z2937 113),Z5682⟩,⟨(R u20 Z992 20),Z2051,Z3463,Z6422⟩⟩,⟨⟨⟨(R u65 Z226 65),Z7191,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1349,(R u45 Z2307 45),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z403,(R Z7507 u52 52),Z403,Z403⟩,Z1572,(R u113 Z2603 113),(R (R Z5531 u23 23) u87 87)⟩,⟨(R u109 Z659 109),Z1879,(R u107 Z3037 107),(R (R Z5752 u62 62) u126 126)⟩,⟨Z1095,Z2079,Z3680,(R Z6767 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6918 u16 16),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1140,Z2178,Z3826⟩,⟨⟨(R Z297 u78 78),(R (R Z7315 u16 16) u52 52),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1407,(R u45 (R u14 Z2333 14) 45),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R Z506 u78 78),Z7695,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u30 Z1636 30),Z2731,(R (R Z5576 u23 23) u87 87)⟩,⟨Z811,Z1967,(R Z3234 u64 64),Z6054⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6954 u52 52),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1281,(R u107 Z2229 107),Z3883⟩,⟨⟨(R Z352 u87 87),(R Z7359 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u60 (R u20 Z1428 20) 60),Z2435,Z5241⟩,⟨(R u107 Z554 107),Z1768,(R (R Z2836 u87 87) u120 120),Z5627⟩,⟨(R (R Z931 u81 81) u84 84),Z2021,Z3395,Z6304⟩⟩,⟨⟨⟨Z180,Z7023,Z180,Z180⟩,(R u30 Z1320 30),(R u60 (R u43 Z2248 43) 60),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨Z390,Z7430,Z390,Z390⟩,(R Z1513 u94 94),(R u49 Z2532 49),(R (R Z5510 u23 23) u87 87)⟩,⟨Z605,(R Z1833 u97 97),Z2982,(R (R Z5700 u62 62) u126 126)⟩,⟨(R u20 Z1000 20),Z2056,Z3495,Z6438⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7215,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1356 u94 94),(R u45 Z2312 45),(R (R Z4968 u23 23) u87 87)⟩,⟨⟨(R u65 Z437 65),Z7571,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1588,(R u113 Z2614 113),(R (R Z5536 u23 23) u87 87)⟩,⟨(R Z665 u78 78),Z1885,(R u107 Z3045 107),(R (R Z5794 u62 62) u126 126)⟩,⟨(R u30 Z1104 30),Z2086,Z3688,(R Z6775 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6924 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1145 u94 94),Z2204,Z3854⟩,⟨⟨Z309,(R Z7322 u16 16),Z309,Z309⟩,Z1411,(R u109 Z2356 109),Z5042⟩,⟨⟨(R Z510 u78 78),(R Z7833 u52 52),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u128 Z1658 128),Z2779,Z5587⟩,⟨Z821,Z1985,(R u128 Z3246 128),Z6182⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6966 u52 52),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1292,(R u107 Z2234 107),Z4739⟩,⟨⟨Z357,(R (R Z7388 u16 16) u52 52),Z357,Z357⟩,(R u60 (R u20 Z1433 20) 60),(R (R Z2459 u16 16) u64 64),(R (R Z5283 u62 62) u126 126)⟩,⟨(R Z586 u16 16),Z1774,(R u56 Z2844 56),Z5642⟩,⟨Z936,Z2035,Z3433,Z6350⟩⟩,⟨⟨⟨Z189,(R Z7056 u16 16),Z189,Z189⟩,Z1335,(R u60 (R u43 Z2252 43) 60),(R (R Z4866 u62 62) u126 126)⟩,⟨⟨Z395,Z7449,Z395,Z395⟩,(R Z1517 u94 94),(R u113 Z2552 113),(R (R Z5516 u23 23) u87 87)⟩,⟨Z614,(R Z1862 u52 52),(R (R Z2995 u124 124) u126 126),Z5720⟩,⟨(R (R u20 Z1012 20) u52 52),(R u56 Z2063 56),Z3614,Z6480⟩⟩,⟨⟨⟨Z247,Z7246,Z247,Z247⟩,Z1362,(R u109 Z2316 109),(R (R Z4974 u23 23) u87 87)⟩,⟨⟨Z459,(R Z7592 u52 52),Z459,Z459⟩,Z1602,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R Z746 u16 16),Z1889,(R (R u60 Z3075 60) u64 64),(R (R Z5821 u62 62) u126 126)⟩,⟨(R u30 Z1112 30),(R Z2096 u120 120),Z3719,(R Z6813 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6874 u52 52),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1125,(R u109 (R u107 Z2129 107) 109),Z3758⟩,⟨⟨Z277,(R Z7295 u16 16),Z277,Z277⟩,Z1389,(R u109 Z2324 109),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨Z488,(R Z7647 u52 52),Z488,Z488⟩,Z1611,(R u113 Z2713 113),(R (R Z5558 u23 23) u87 87)⟩,⟨Z773,(R u109 Z1930 109),(R u109 Z3145 109),Z5972⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6932,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 (R u20 Z1220 20) 56),(R u43 Z2216 43),Z3862⟩,⟨⟨Z335,(R (R Z7338 u16 16) u52 52),Z335,Z335⟩,Z1419,(R u45 (R u43 Z2393 43) 45),(R (R Z5223 u23 23) u87 87)⟩,⟨(R u43 Z522 43),(R u128 Z1669 128),(R (R Z2786 u120 120) u126 126),Z5600⟩,⟨(R Z829 u78 78),Z1992,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z6242 u16 16)⟩⟩,⟨⟨⟨Z159,(R Z6977 u52 52),Z159,Z159⟩,Z1307,(R u107 Z2241 107),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R Z378 u16 16),Z7407,(R Z378 u16 16),(R Z378 u16 16)⟩,(R (R Z1461 u84 84) u124 124),(R u113 Z2506 113),(R (R Z5305 u62 62) u126 126)⟩,⟨(R Z591 u16 16),(R Z1782 u97 97),(R u113 Z2924 113),Z5656⟩,⟨(R (R Z988 u81 81) u87 87),Z2048,Z3452,Z6406⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7177 u16 16),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1343,(R u107 Z2275 107),(R (R Z4903 u62 62) u126 126)⟩,⟨⟨Z400,Z7484,Z400,Z400⟩,(R u30 (R u14 Z1531 14) 30),(R u113 Z2557 113),(R (R Z5526 u23 23) u87 87)⟩,⟨(R u45 (R u14 Z628 14) 45),Z1875,(R u60 (R u43 Z3005 43) 60),(R (R Z5736 u62 62) u126 126)⟩,⟨(R (R Z1091 u81 81) u87 87),(R u56 Z2068 56),Z3654,(R Z6726 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1133,Z2175,Z3762⟩,⟨⟨Z289,(R (R Z7302 u16 16) u52 52),Z289,Z289⟩,Z1395,(R u109 Z2328 109),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨Z500,(R Z7678 u52 52),Z500,Z500⟩,(R Z1624 u87 87),(R u113 Z2720 113),(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z808,Z1955,(R Z3153 u126 126),Z6042⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6941 u52 52),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1250 u84 84) u87 87) u120 120),(R u43 Z2225 43),Z3880⟩,⟨⟨(R Z349 u87 87),(R Z7356 u16 16),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u60 Z1423 60),(R u109 (R u107 Z2419 107) 109),(R (R Z5230 u23 23) u87 87)⟩,⟨(R u107 Z547 107),Z1731,Z2830,(R (R Z5615 u62 62) u126 126)⟩,⟨Z926,Z2017,Z3339,Z6298⟩⟩,⟨⟨⟨Z174,Z7012,Z174,Z174⟩,(R u30 Z1314 30),(R u60 (R u43 Z2245 43) 60),(R (R Z4820 u23 23) u87 87)⟩,⟨⟨Z385,Z7419,Z385,Z385⟩,(R u30 Z1470 30),(R u113 Z2512 113),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z602,(R u107 Z1818 107),Z2942,(R (R Z5685 u62 62) u126 126)⟩,⟨(R u20 Z994 20),(R u56 Z2052 56),Z3464,Z6426⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7192,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1353,(R u45 Z2308 45),Z4954⟩,⟨⟨Z404,(R Z7526 u52 52),Z404,Z404⟩,Z1578,(R u113 Z2604 113),(R (R Z5532 u23 23) u87 87)⟩,⟨(R u109 Z660 109),Z1882,(R u107 Z3041 107),(R (R Z5777 u62 62) u126 126)⟩,⟨(R u30 Z1097 30),Z2080,Z3683,(R Z6769 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6919 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1142 u94 94),Z2201,Z3829⟩,⟨⟨(R Z298 u78 78),(R Z7316 u16 16),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1408,(R u45 Z2334 45),Z5029⟩,⟨⟨(R Z507 u78 78),(R Z7743 u52 52),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1650 u16 16) u64 64),Z2734,(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z812,Z1979,(R Z3236 u64 64),Z6056⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6959,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1284,(R u107 Z2230 107),Z3884⟩,⟨⟨Z353,(R Z7360 u16 16),Z353,Z353⟩,(R u60 Z1429 60),(R Z2456 u64 64),(R (R Z5245 u62 62) u126 126)⟩,⟨(R u107 Z556 107),Z1770,(R (R Z2837 u87 87) u120 120),(R (R Z5630 u62 62) u126 126)⟩,⟨(R (R Z932 u81 81) u84 84),Z2028,Z3399,(R Z6332 u52 52)⟩⟩,⟨⟨⟨Z182,(R Z7027 u52 52),Z182,Z182⟩,(R u30 Z1324 30),(R u43 Z2249 43),Z4838⟩,⟨⟨Z391,Z7434,Z391,Z391⟩,(R Z1514 u94 94),(R u113 Z2549 113),(R (R Z5511 u23 23) u87 87)⟩,⟨Z608,Z1837,Z2992,(R (R Z5707 u62 62) u126 126)⟩,⟨(R u20 Z1001 20),(R u56 Z2057 56),Z3510,Z6442⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7233 u52 52),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1358 u94 94),(R u109 Z2313 109),(R (R Z4969 u23 23) u87 87)⟩,⟨⟨(R u65 Z440 65),(R Z7573 u52 52),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1591,(R u113 Z2616 113),(R (R Z5537 u23 23) u87 87)⟩,⟨(R u30 (R u14 Z688 14) 30),Z1886,(R Z3047 u124 124),Z5797⟩,⟨(R u30 Z1106 30),Z2088,Z3708,(R Z6788 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z6925 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1147 u94 94),Z2205,Z3858⟩,⟨⟨Z328,(R (R Z7327 u16 16) u52 52),Z328,Z328⟩,Z1412,(R u109 Z2357 109),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R Z511 u78 78),(R Z7834 u52 52),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1659,(R (R Z2781 u120 120) u126 126),Z5590⟩,⟨Z822,Z1988,Z3263,Z6186⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6967,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1293,(R u107 Z2237 107),(R (R Z4749 u62 62) u126 126)⟩,⟨⟨Z359,(R (R Z7389 u16 16) u52 52),Z359,Z359⟩,Z1440,(R u128 Z2477 128),Z5287⟩,⟨(R Z587 u16 16),Z1775,(R u56 Z2850 56),(R (R Z5645 u62 62) u126 126)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z2038,Z3434,Z6356⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7058 u16 16),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1336,(R u107 Z2269 107),Z4868⟩,⟨⟨Z396,Z7451,Z396,Z396⟩,Z1518,(R u113 Z2553 113),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z615,(R Z1863 u52 52),(R Z2996 u124 124),(R (R Z5723 u62 62) u126 126)⟩,⟨Z1076,Z2064,Z3616,(R Z6715 u16 16)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z7252 u52 52),(R u14 Z262 14),(R u14 Z262 14)⟩,Z1365,(R u109 Z2317 109),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126)⟩,⟨⟨(R u14 Z471 14),Z7608,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1604,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z5552 u23 23) u87 87)⟩,⟨(R Z747 u16 16),(R u45 Z1892 45),(R (R u60 (R Z3077 u52 52) 60) u64 64),Z5823⟩,⟨(R u30 Z1113 30),(R Z2098 u120 120),Z3722,Z6819⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z6885 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1127,(R u109 (R u107 Z2140 107) 109),Z3759⟩,⟨⟨Z283,(R Z7296 u16 16),Z283,Z283⟩,Z1390,(R u109 Z2325 109),Z4991⟩,⟨⟨Z489,Z7669,Z489,Z489⟩,Z1614,(R u113 Z2714 113),(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z774,(R u109 Z1931 109),(R u109 Z3147 109),Z5976⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6933,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1221 56),(R u43 Z2222 43),Z3863⟩,⟨⟨Z341,(R Z7339 u16 16),Z341,Z341⟩,(R u60 Z1420 60),(R u45 (R u43 Z2394 43) 45),(R (R Z5224 u23 23) u87 87)⟩,⟨(R u43 Z531 43),(R u128 Z1670 128),Z2787,Z5602⟩,⟨Z883,Z1993,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R Z6248 u16 16)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6978,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u30 Z1308 30),Z2242,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨Z380,Z7411,Z380,Z380⟩,(R (R Z1463 u84 84) u124 124),(R u113 Z2507 113),(R (R Z5312 u62 62) u126 126)⟩,⟨Z593,Z1784,(R u113 Z2928 113),(R (R Z5661 u62 62) u126 126)⟩,⟨(R u20 Z990 20),Z2049,Z3460,Z6410⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7178 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1347,(R u107 Z2277 107),(R (R Z4923 u23 23) u87 87)⟩,⟨⟨Z401,(R Z7496 u52 52),Z401,Z401⟩,(R u30 (R u14 Z1533 14) 30),(R u113 Z2558 113),(R (R Z5527 u23 23) u87 87)⟩,⟨(R u45 Z634 45),Z1876,(R u60 (R u43 Z3009 43) 60),(R (R Z5741 u62 62) u126 126)⟩,⟨(R Z1093 u81 81),(R u56 Z2069 56),Z3656,(R Z6732 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6913,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1134,Z2176,Z3763⟩,⟨⟨(R Z294 u78 78),(R Z7303 u16 16),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1403,(R u45 Z2330 45),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨Z501,(R Z7679 u52 52),Z501,Z501⟩,Z1625,(R u113 Z2725 113),(R (R Z5572 u23 23) u87 87)⟩,⟨Z809,Z1956,Z3211,Z6044⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6942,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R Z1252 u84 84) u87 87) u120 120),(R u107 Z2226 107),Z3881⟩,⟨⟨(R Z350 u87 87),(R (R Z7357 u16 16) u52 52),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u60 Z1426 60),(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u107 Z548 107),Z1742,(R Z2834 u120 120),(R (R Z5623 u62 62) u126 126)⟩,⟨Z927,Z2018,Z3375,Z6300⟩⟩,⟨⟨⟨Z176,Z7018,Z176,Z176⟩,(R u30 Z1318 30),(R u43 Z2246 43),(R (R Z4821 u23 23) u87 87)⟩,⟨⟨Z386,Z7424,Z386,Z386⟩,Z1509,(R u113 Z2515 113),Z5432⟩,⟨Z603,(R u107 Z1819 107),Z2946,(R (R Z5691 u62 62) u126 126)⟩,⟨(R u20 Z995 20),Z2053,Z3465,(R Z6430 u52 52)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7200,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1354 u94 94),(R u45 Z2309 45),(R (R Z4966 u23 23) u87 87)⟩,⟨⟨Z405,(R Z7557 u52 52),Z405,Z405⟩,Z1584,(R u113 Z2605 113),(R (R Z5533 u23 23) u87 87)⟩,⟨(R u109 Z663 109),Z1883,(R u107 Z3042 107),Z5789⟩,⟨(R u30 Z1100 30),Z2082,Z3684,(R Z6771 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6920 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1143 u94 94),Z2202,Z3830⟩,⟨⟨(R Z299 u78 78),(R Z7318 u16 16),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1409,(R u45 (R u14 Z2336 14) 45),(R (R Z5034 u62 62) u126 126)⟩,⟨⟨(R Z508 u78 78),(R Z7759 u52 52),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1656,(R u56 Z2750 56),(R (R Z5580 u23 23) u87 87)⟩,⟨Z813,Z1981,(R u128 Z3238 128),Z6086⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6963,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1286,(R u107 Z2232 107),Z3885⟩,⟨⟨Z354,(R (R Z7372 u16 16) u52 52),Z354,Z354⟩,(R u60 (R u20 Z1431 20) 60),(R Z2457 u16 16),(R (R Z5256 u62 62) u126 126)⟩,⟨(R u107 Z557 107),Z1771,(R (R Z2838 u87 87) u120 120),Z5632⟩,⟨(R (R Z933 u81 81) u84 84),Z2032,Z3401,Z6334⟩⟩,⟨⟨⟨Z185,Z7031,Z185,Z185⟩,(R u30 Z1325 30),(R u60 (R u43 Z2250 43) 60),(R (R Z4847 u62 62) u126 126)⟩,⟨⟨Z392,Z7442,Z392,Z392⟩,(R Z1515 u94 94),(R u113 Z2550 113),(R (R Z5514 u23 23) u87 87)⟩,⟨Z612,(R Z1858 u52 52),(R (R Z2993 u124 124) u126 126),(R (R Z5715 u62 62) u126 126)⟩,⟨(R u20 Z1003 20),(R u56 Z2059 56),Z3572,(R Z6476 u52 52)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z7234,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1359 u94 94),(R u109 Z2314 109),(R (R Z4970 u23 23) u87 87)⟩,⟨⟨(R u65 Z449 65),Z7574,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1599,(R u113 Z2617 113),(R (R (R (R Z5540 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R (R u14 Z693 14) u16 16),Z1887,(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R Z5816 u62 62) u126 126)⟩,⟨(R u30 Z1109 30),Z2090,Z3712,Z6789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z6927 u16 16) u52 52),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1201,Z2206,Z3859⟩,⟨⟨Z330,(R Z7328 u16 16),Z330,Z330⟩,Z1413,(R u109 Z2360 109),(R (R Z5049 u62 62) u126 126)⟩,⟨⟨Z512,Z7837,Z512,Z512⟩,(R u128 Z1660 128),(R (R Z2782 u120 120) u126 126),Z5593⟩,⟨Z823,Z1989,(R u128 Z3300 128),Z6210⟩⟩,⟨⟨⟨Z139,Z6969,Z139,Z139⟩,(R Z1301 u81 81),(R u107 Z2238 107),(R (R Z4770 u23 23) u87 87)⟩,⟨⟨Z363,(R (R Z7390 u16 16) u52 52),Z363,Z363⟩,Z1442,(R u128 Z2480 128),(R (R Z5290 u62 62) u126 126)⟩,⟨(R Z588 u16 16),Z1777,(R u56 Z2856 56),(R (R Z5652 u62 62) u126 126)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),Z2041,Z3436,(R Z6384 u52 52)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z7173 u16 16),(R Z191 u84 84),(R Z191 u84 84)⟩,Z1337,(R u107 Z2270 107),Z4869⟩,⟨⟨Z397,(R Z7463 u52 52),Z397,Z397⟩,(R u30 (R u14 Z1522 14) 30),(R u113 Z2554 113),(R (R Z5520 u23 23) u87 87)⟩,⟨Z616,Z1866,(R Z2997 u126 126),Z5727⟩,⟨Z1077,(R u56 Z2065 56),Z3620,Z6716⟩⟩,⟨⟨⟨(R u14 Z267 14),Z7255,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1383,(R u109 Z2321 109),(R (R Z4978 u23 23) u87 87)⟩,⟨⟨(R u14 Z472 14),(R Z7623 u52 52),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1605,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R Z5553 u23 23) u87 87)⟩,⟨(R Z748 u16 16),(R u109 Z1918 109),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R Z5837 u62 62) u126 126)⟩,⟨(R u30 Z1115 30),(R Z2100 u120 120),Z3733,(R Z6824 u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6901 u16 16),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u109 (R u107 Z2141 107) 109),Z3760⟩,⟨⟨Z285,(R Z7297 u16 16),Z285,Z285⟩,Z1391,(R u109 Z2326 109),Z4992⟩,⟨⟨Z495,(R Z7673 u52 52),Z495,Z495⟩,Z1617,(R u113 Z2718 113),(R (R Z5565 u23 23) u87 87)⟩,⟨Z775,(R Z1939 u97 97),(R u109 Z3150 109),Z5978⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6934,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1241,(R u43 Z2223 43),Z3864⟩,⟨⟨Z344,(R Z7341 u16 16),Z344,Z344⟩,(R u20 Z1421 20),(R u45 (R u43 Z2395 43) 45),(R (R Z5227 u23 23) u87 87)⟩,⟨(R u107 Z542 107),(R u128 Z1671 128),(R u56 Z2795 56),(R (R Z5606 u62 62) u126 126)⟩,⟨(R u20 Z894 20),Z1994,Z3321,(R Z6254 u16 16)⟩⟩,⟨⟨⟨(R u20 Z161 20),Z6980,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u30 Z1312 30),(R u43 Z2243 43),(R (R Z4814 u23 23) u87 87)⟩,⟨⟨Z383,Z7413,Z383,Z383⟩,(R u30 Z1467 30),(R u113 Z2508 113),(R (R Z5418 u23 23) u87 87)⟩,⟨Z594,(R u43 Z1789 43),(R u113 Z2934 113),(R (R Z5678 u62 62) u126 126)⟩,⟨(R u20 Z991 20),Z2050,Z3462,Z6418⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z7186 u16 16),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1348,(R Z2294 u124 124),Z4932⟩,⟨⟨Z402,Z7502,Z402,Z402⟩,(R u30 (R u14 Z1536 14) 30),(R u113 Z2602 113),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126)⟩,⟨(R u109 Z657 109),Z1877,(R u43 Z3018 43),(R (R Z5745 u62 62) u126 126)⟩,⟨(R (R Z1094 u81 81) u87 87),Z2077,Z3672,(R Z6748 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z6917 u16 16),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1137,Z2177,Z3764⟩,⟨⟨(R Z295 u78 78),(R Z7305 u16 16),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1404,(R u45 Z2331 45),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨Z505,Z7683,Z505,Z505⟩,(R u30 Z1627 30),(R u113 Z2726 113),(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z810,Z1962,(R Z3232 u64 64),Z6050⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6949,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1255,(R u107 Z2228 107),Z3882⟩,⟨⟨(R Z351 u87 87),(R Z7358 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,(R u20 Z1427 20),(R u109 (R u107 Z2421 107) 109),Z5239⟩,⟨(R u107 Z551 107),(R Z1754 u33 33),(R (R Z2835 u87 87) u120 120),Z5626⟩,⟨(R (R Z930 u81 81) u84 84),Z2020,Z3392,Z6302⟩⟩,⟨⟨⟨Z178,(R Z7022 u52 52),Z178,Z178⟩,(R u30 Z1319 30),(R u43 Z2247 43),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126)⟩,⟨⟨Z388,(R Z7429 u52 52),Z388,Z388⟩,Z1510,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5509 u23 23) u87 87)⟩,⟨Z604,(R u107 Z1828 107),(R u60 Z2962 60),(R (R Z5696 u62 62) u126 126)⟩,⟨(R u20 Z997 20),(R u56 Z2055 56),Z3467,Z6434⟩⟩,⟨⟨⟨(R u65 Z232 65),Z7213,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1355 u94 94),(R u45 Z2311 45),(R (R Z4967 u23 23) u87 87)⟩,⟨⟨Z429,Z7568,Z429,Z429⟩,Z1585,(R u113 Z2613 113),(R (R Z5535 u23 23) u87 87)⟩,⟨(R u109 Z664 109),Z1884,(R u107 Z3044 107),Z5791⟩,⟨(R u30 Z1103 30),Z2084,Z3686,(R (R Z6774 u16 16) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z6922 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1144,Z2203,Z3831⟩,⟨⟨Z300,(R Z7320 u16 16),Z300,Z300⟩,Z1410,(R u45 (R u14 Z2338 14) 45),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨Z509,Z7764,Z509,Z509⟩,Z1657,Z2770,(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126)⟩,⟨Z820,Z1982,(R u128 Z3244 128),Z6118⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6964,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1287,(R u107 Z2233 107),(R (R Z4737 u23 23) u87 87)⟩,⟨⟨Z356,(R (R Z7383 u16 16) u52 52),Z356,Z356⟩,(R u60 Z1432 60),(R (R Z2458 u16 16) u64 64),(R (R Z5266 u62 62) u126 126)⟩,⟨(R u107 Z558 107),Z1772,(R u56 Z2843 56),(R (R Z5636 u62 62) u126 126)⟩,⟨(R Z934 u81 81),Z2034,Z3432,Z6336⟩⟩,⟨⟨⟨(R Z188 u84 84),Z7032,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u30 Z1326 30),(R u43 Z2251 43),(R (R Z4857 u62 62) u126 126)⟩,⟨⟨Z394,(R Z7448 u52 52),Z394,Z394⟩,(R Z1516 u94 94),(R u113 Z2551 113),(R (R Z5515 u23 23) u87 87)⟩,⟨Z613,(R Z1861 u52 52),(R (R Z2994 u124 124) u126 126),Z5718⟩,⟨(R u20 Z1006 20),(R u56 Z2061 56),Z3578,Z6478⟩⟩,⟨⟨⟨Z244,Z7238,Z244,Z244⟩,Z1361,(R u109 Z2315 109),(R (R Z4972 u23 23) u87 87)⟩,⟨⟨Z455,Z7576,Z455,Z455⟩,Z1601,(R (R Z2675 u120 120) u124 124),(R (R Z5541 u23 23) u87 87)⟩,⟨Z724,Z1888,(R (R u60 (R Z3074 u52 52) 60) u64 64),Z5818⟩,⟨(R u30 Z1110 30),Z2093,Z3716,(R Z6801 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z6928 u16 16),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 (R u20 Z1214 20) 56),(R u43 Z2213 43),Z3860⟩,⟨⟨Z331,(R Z7333 u16 16),Z331,Z331⟩,Z1416,(R (R Z2381 u78 78) u126 126),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨(R u43 Z519 43),(R Z7843 u52 52),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u128 Z1661 128),(R Z2783 u120 120),(R (R Z5596 u62 62) u126 126)⟩,⟨(R Z824 u78 78),Z1990,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R Z6234 u16 16)⟩⟩,⟨⟨⟨Z141,Z6975,Z141,Z141⟩,(R Z1304 u81 81),(R u107 Z2239 107),Z4772⟩,⟨⟨Z365,(R Z7392 u16 16),Z365,Z365⟩,Z1445,(R u128 Z2481 128),(R (R Z5296 u62 62) u126 126)⟩,⟨Z589,(R Z1780 u97 97),(R (R u56 (R Z2865 u52 52) 56) u64 64),Z5654⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),Z2043,Z3437,Z6402⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z7174 u16 16),(R Z192 u84 84),(R Z192 u84 84)⟩,Z1341,(R u107 Z2272 107),Z4876⟩,⟨⟨Z398,(R Z7479 u52 52),Z398,Z398⟩,(R u30 (R u14 Z1525 14) 30),(R u113 Z2555 113),(R (R Z5521 u23 23) u87 87)⟩,⟨Z617,Z1869,(R (R Z2998 u124 124) u126 126),(R (R Z5730 u62 62) u126 126)⟩,⟨(R (R Z1089 u81 81) u87 87),(R u56 Z2066 56),Z3639,Z6717⟩⟩,⟨⟨⟨Z270,Z7270,Z270,Z270⟩,Z1387,(R u109 Z2322 109),Z4981⟩,⟨⟨Z475,(R Z7624 u52 52),Z475,Z475⟩,Z1608,(R u113 Z2708 113),(R (R Z5554 u23 23) u87 87)⟩,⟨Z750,(R u109 Z1924 109),(R u45 Z3121 45),(R (R Z5852 u62 62) u126 126)⟩,⟨Z1122,(R u45 (R u43 Z2103 43) 45),Z3735,(R Z6843 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16770 ok16770)
