import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32059 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139654889996480) (lf 57349) (lf 57349)) (node (lf 1279072873654419468) (lf 9664151568) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 1008922871206674490) (lf 565315) (lf 565315)) (node (lf 1040479) (lf 1098955282677366796) (lf 1040479) (lf 1040479))) (node (node (lf 79790579942186610048679940) (lf 3326257) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368199) (lf 10603446300) (lf 1368199) (lf 1368199)) (node (lf 13893214411) (lf 9298167936022699835476) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 828752502127525924) (lf 7449944167) (lf 7449944167))) (node (node (lf 43431850270731) (lf 3309929) (lf 43431850270731) (lf 43431850270731)) (node (lf 15906218125) (lf 7527046288075924013086) (lf 15906218125) (lf 15906218125)) (node (lf 62127843385361) (lf 1004403882979688484) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104127590605) (lf 801730896981262372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840616371454885892) (lf 1335354) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855785096216887446) (lf 864785690750517292) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2023635) (lf 8560027915313891016712) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 1044942872669356080) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1204363) (lf 3227913) (lf 1204363) (lf 1204363)) (node (lf 88521357598865) (lf 113259361976336) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 936826793187737614) (lf 843877) (lf 843877))) (node (node (lf 92919001391241) (lf 3375425) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999397) (lf 112155286732828) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082829) (lf 1004392885984198664) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282128667113555558440) (lf 1071947981517602854) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892837519) (lf 3228021) (lf 13892837519) (lf 13892837519)) (node (lf 130854635749518) (lf 105563719991326) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085556881) (lf 116010825220144) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194347) (lf 7674674287159932289060) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268893319) (lf 1135023667417153620) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9298077842039919706156) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 9002839845076273135624) (lf 14564368585) (lf 14564368585)) (node (lf 2089207) (lf 9003083062545895768114) (lf 2089207) (lf 2089207)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 8855193843688383250456) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 112163608428616) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 7010501419716539875348) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3375437) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 1144019866924613660) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100949364644900102929465414) (lf 950352989393338382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1925227) (lf 129753110380592) (lf 1925227) (lf 1925227))) (node (node (lf 10035389090457605734408) (lf 3408255) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 91882494649641645356941328) (lf 94569274638376) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728707) (lf 1071984268823871592) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 8560118003799113007142) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88520954929289) (lf 774698303697944592) (lf 88520954929289) (lf 88520954929289)) (node (lf 16913006764) (lf 138546787074100) (lf 16913006764) (lf 16913006764)) (node (lf 1810635) (lf 9002677717688710758412) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 9003056050843736145988) (lf 2072827) (lf 2072827)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 9597689991) (lf 9597689991)) (node (lf 125905424130181) (lf 9298086838244058185752) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455598217) (lf 123158993305676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693605) (lf 7674647256766074994708) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017453136398098442) (lf 3490139) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 1135020364117164060) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434573) (lf 122607895838776) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722662989) (lf 1062963872007028816) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 936836693155217544) (lf 138546786885660) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339638464533) (lf 7822338313941447966760) (lf 31339638464533) (lf 31339638464533)) (node (lf 778329) (lf 9002677715489687502856) (lf 778329) (lf 778329)) (node (lf 1085498367919587536) (lf 8707800044979138199594) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7969822190145161560200) (lf 756683906128085008) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 15033172020) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 9002749775282748817420) (lf 6510321693) (lf 6510321693)) (lf 17114783983)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 10551960982613777399822) (lf 8265006115321614434320) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 1144030862041055290) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 9002812825677532119052) (lf 2089183) (lf 2089183))) (node (node (lf 79791760605869320014209028) (lf 3277107) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833174565) (lf 864783491727163420) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 1044925284241702948) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956875) (lf 3244397) (lf 9731956875) (lf 9731956875)) (node (lf 16040419495) (lf 86865311334430) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 122606686961702) (lf 132505178595533) (lf 132505178595533)) (node (lf 8855504637150434525356) (lf 1044925280483147812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 83572884127876) (lf 954870336271843392) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287171734) (lf 11543150636) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 2023623) (lf 7674593206973476683784) (lf 2023623) (lf 2023623)) (node (lf 1135041812513980628) (lf 1099008059235991600) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863954577) (lf 123154966773776) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 8855365002464456196160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 765699907515662356) (lf 876647) (lf 876647))) (node (node (lf 6198790635083801870468) (lf 3506497) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128457) (lf 105557411708956) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 950373879711924232) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404841) (lf 828755800662409258) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695672361) (lf 113260301500446) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178546321) (lf 950360688390766642) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773485263) (lf 8560145024297365651492) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671546503) (lf 16107724912) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 8265096202707324796972) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564270233) (lf 8707800026287440527368) (lf 14564270233) (lf 14564270233)) (node (lf 8389615675) (lf 9002893914660080746552) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 900803493190074392) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 6567806583544469602324) (lf 1925283) (lf 1925283))) (node (node (lf 11476885643) (lf 3359055) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279962452104) (lf 1080973869248479260) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100949364644899552838074382) (lf 116008409235476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960491) (lf 1098976176351641650) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 3539327) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920815357093109794) (lf 11274715176) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 64327135043605) (lf 6272523563778688778248) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 801734195516145706) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094446217) (lf 927820693310242832) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956063) (lf 13422362676) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 87970325856268) (lf 2056415) (lf 2056415)) (lf 2072797))) (node (node (node (lf 10134610055) (lf 3227943) (lf 10134610055) (lf 10134610055)) (node (lf 1026913085091496068) (lf 9371900836136794882072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 8265096221399022469198) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 7674674278363839266836) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787531) (lf 3440993) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403964941) (lf 1080987063388209180) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523123217) (lf 114359947386960) (lf 44535523123217) (lf 44535523123217)) (node (lf 68726792233005) (lf 1071984265401319528) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 94562496708652) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 8855364989270316662824) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974931) (lf 87970057420808) (lf 974931) (lf 974931)) (node (lf 16577896691) (lf 855781789896425520) (lf 16577896691) (lf 16577896691))) (node (node (lf 3959660571) (lf 9297915697060171284496) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 17046683700) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 6567806579146423091212) (lf 8389369933) (lf 8389369933)) (lf 17114833137)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 105014166282395) (lf 109960827043856) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 1135039055815114810) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 8707745985290935238668) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 92919001325703) (lf 3211577) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663433) (lf 1080956277062172700) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 131956428636256) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 765703206855852070) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431687) (lf 3285391) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819161231) (lf 864777994169171998) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 950363986388828202) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 7010564478907416199204) (lf 1957999) (lf 1957999))) (node (node (lf 116558232961156) (lf 13423108168) (lf 116558232961156) (lf 116558232961156)) (node (lf 35737953542169) (lf 1080958476085575724) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777753) (lf 828737101985349640) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 8707691962986127622194) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 2483101701) (lf 3375377) (lf 2483101701) (lf 2483101701)) (node (lf 123708011454617) (lf 711652306021744664) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302181895) (lf 9371900858127027437632) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 936836693356052500) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3195205) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447402149) (lf 139646432919580) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629901) (lf 116009215295500) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108474212521) (lf 1062942981286101034) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44533509398543) (lf 3391869) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416572945) (lf 9298113863140357341214) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855378520966094717072) (lf 1098994319501459506) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 8707908128071660404772) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 17046986878) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104751532957843482) (lf 131952938975276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007709) (lf 639588116121894924) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 8781713129760258621496) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221666949) (lf 3408159) (lf 13221666949) (lf 13221666949)) (node (lf 55528894308389) (lf 864774695634288664) (lf 55528894308389) (lf 55528894308389)) (node (lf 99135754527527676485861384) (lf 131954818023496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 801722100888240148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559947) (lf 3539279) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380184383522) (lf 1008918473160097820) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092566125297862) (lf 116009618112550) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 1062950677867495480) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697043081) (lf 13087408144) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308920467) (lf 11274764328) (lf 16308920467) (lf 16308920467)) (node (lf 121510330671253) (lf 720654014831771656) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194349) (lf 1098971775351783466) (lf 16175194349) (lf 16175194349))) (node (node (lf 119307817394313) (lf 1134986279256293392) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953575583) (lf 1144026463994478644) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 936836692819181580) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 1324114368224616482) (lf 139648178307096) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560226109437932765320) (lf 9371900865823608832078) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 9002866873271107174420) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403915789) (lf 16912449564) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395977) (lf 134154579869812) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824868412175078228012) (lf 6789149506826970382372) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1220629) (lf 918841537910636588) (lf 1220629) (lf 1220629)) (node (lf 16577405107) (lf 9298113868637915480104) (lf 16577405107) (lf 16577405107)) (node (lf 581655) (lf 1044923083607834632) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 882806686598234160) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 94567664025616) (lf 10671579283) (lf 10671579283)) (node (lf 175926222979120) (lf 954868679756480570) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305037) (lf 8560054939110678544396) (lf 15101305037) (lf 15101305037)) (lf 17114734785)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 8191210140627843104918) (lf 112159850332176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 7600959383852160712768) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101305041) (lf 765699907113009166) (lf 15101305041) (lf 15101305041))) (node (node (lf 92918464454789) (lf 3506491) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061861) (lf 918828887084204060) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947140) (lf 139654083887216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 855775199403425830) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 3457393) (lf 10671480971) (lf 10671480971)) (node (lf 104465014505614) (lf 1144001175226892318) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085556937) (lf 1062965521945559082) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438291535) (lf 8707664933691781955620) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080579607) (lf 13825761358) (lf 2080579607) (lf 2080579607)) (node (lf 1405158271937314856) (lf 109962706092076) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510288969) (lf 7674647250169005228040) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 9002866889763781591090) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 7822131139562495524888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)) (node (lf 1876163) (lf 1098966279941685268) (lf 1876163) (lf 1876163))) (node (node (lf 2885804043) (lf 3342661) (lf 2885804043) (lf 2885804043)) (node (lf 101716168319113) (lf 1008911876090232860) (lf 101716168319113) (lf 101716168319113)) (node (lf 8707854109071898132620) (lf 882782498349154316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8855486620552901755048) (lf 104464342564912) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398537) (lf 3506557) (lf 44533509398537) (lf 44533509398537)) (node (lf 11215908654132547092496) (lf 131951999451166) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 1099000916973879352) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 828753594659766310) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988168) (lf 8855121781696298680336) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 16913006764) (lf 139649520484396) (lf 16913006764) (lf 16913006764)) (node (lf 1007643) (lf 666609713886167052) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756268) (lf 8781587032269226901566) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1006706695) (lf 3178789) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 109961363914776) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035271) (lf 8855365009061525962828) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047258181) (lf 1062930883168043028) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3490133) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 1144026463994478620) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092016033906830) (lf 14966587440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1071961175657136190) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674566190327676371080) (lf 286748) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 105564391079976) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 6051198663690790535176) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 8707691958588081111082) (lf 16175177961) (lf 16175177961))) (node (node (lf 7969714099905612644488) (lf 7526983229984559317008) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117023) (lf 1080980466318344244) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810525) (lf 6272631652368769122316) (lf 1810525) (lf 1810525)) (lf 115457101795695841518534718))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766215) (lf 927828389891653660) (lf 11342766215) (lf 11342766215)) (node (lf 1663051) (lf 138552290541646) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 747687708834709540) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401546) (lf 3342691) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125901) (lf 7084306415907579953182) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395921) (lf 122606552743972) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057823949) (lf 6567806592340562624548) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190542357) (lf 426019) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819259559) (lf 131952670539816) (lf 12819259559) (lf 12819259559)) (node (lf 1777863) (lf 738665108900970504) (lf 1777863) (lf 1777863)) (node (lf 68727329169461) (lf 1098979471933243440) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164980977407000588) (lf 927820693310439440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953526433) (lf 13422362682) (lf 12953526433) (lf 12953526433)) (node (lf 16980353229) (lf 828739301008605196) (lf 16980353229) (lf 16980353229)) (lf 16980385985))))) (node (node (node (node (node (lf 90117) (lf 139654084690112) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 7379562399781945344016) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 1080980466318344250) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 6789203536828359393292) (lf 778271) (lf 778271))) (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1892519) (lf 1134993975837704220) (lf 1892519) (lf 1892519)) (node (lf 15772262603) (lf 9371954912317672259668) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 855774099891798052) (lf 7047274535) (lf 7047274535))) (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 8855211861385427648542) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 1098994318561935396) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104127393965) (lf 828752495148138532) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 83418980840616371656237060) (lf 548922) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107989974287270054) (lf 918828887084269612) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728663) (lf 9002749773083725561864) (lf 1728663) (lf 1728663)) (node (lf 13724936101521842143284) (lf 1062957271447273520) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1597579) (lf 3293449) (lf 1597579) (lf 1597579)) (node (lf 106113677910169) (lf 9371873810140984098832) (lf 106113677910169) (lf 106113677910169)) (node (lf 8412670172896167502018) (lf 112163071557696) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 9002812826777043746830) (lf 876645) (lf 876645))) (node (node (lf 110511187435657) (lf 3408193) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 426012) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 1004393985495842824) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960348811304) (lf 1098969579281874982) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7600770206283894702214) (lf 3277173) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176328683662) (lf 9371810767442782191646) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132505178579089) (lf 116011630624816) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 8560118002699601379364) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253527) (lf 15033720928) (lf 1253527) (lf 1253527)) (node (lf 12416524441) (lf 8855364991469339918380) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 7674701293364533772296) (lf 14564368537) (lf 14564368537)) (node (lf 2023655) (lf 8560145035292481929272) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10000343173) (lf 3375389) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 92369177608216) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 7822347338732888768584) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 7674584206371291693076) (lf 1892515) (lf 1892515))) (node (node (lf 10403045515) (lf 3391821) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962468516) (lf 918844280247222300) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 116009215361044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449976939) (lf 130852622024752) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 918826688061014056) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 1099008065611399276) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 9002839861568947552294) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954912905) (lf 864770297587531792) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 139646432919604) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 738678309214519308) (lf 2056413) (lf 2056413)) (lf 16980549869))) (node (node (node (lf 10134560903) (lf 3326245) (lf 10134560903) (lf 10134560903)) (node (lf 774711505958748292) (lf 8855392002071987912728) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128107668906181) (lf 131955086458956) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564549) (lf 8707664924895688933396) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416811) (lf 1144027563506122780) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 122608298491966) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930637) (lf 1071971071261786192) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 138546787147804) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 8265060171711282511912) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 738678308946083848) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 8707908131370195288106) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 7527028265980833103888) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 1144037459110920244) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 6272640659568023879692) (lf 6241820749) (lf 6241820749)) (lf 17114783935)))) (node (node (node (node (lf 155659) (lf 3195139) (lf 155659) (lf 155659)) (node (lf 10551960982613777367054) (lf 8855301925681393827856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 15033172026) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 7674674273965792755724) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 3309875) (lf 84122371432583) (lf 84122371432583)) (node (lf 22542605918217) (lf 918826688060915740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 138552693194836) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 1062939682751217700) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431691) (lf 3309933) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819193999) (lf 10603626526) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 116009885630506) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368015970476) (lf 1062939679261065252) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 954846693886673028) (lf 12886237248) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989973884518550) (lf 1135001672419278892) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1630359) (lf 8560036922513145774088) (lf 1630359) (lf 1630359)) (node (lf 138554908754148) (lf 7231952437086679138354) (lf 138554908754148) (lf 138554908754148)))) (node (node (node (lf 1089541) (lf 3244301) (lf 1089541) (lf 1089541)) (node (lf 123708011454623) (lf 131951059927056) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 113262583201856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 87970862727188) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3522881) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 116553870163996) (lf 57728185999369) (lf 57728185999369)) (node (lf 121510062301325) (lf 1004417075240370184) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608430249) (lf 882798996190953514) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 44531361898509) (lf 3187075) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 8265096195010743402526) (lf 35737416605713) (lf 35737416605713)) (node (lf 132506252353681) (lf 1004403883919212594) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718443) (lf 9002866882067200196644) (lf 17114718443) (lf 17114718443))) (node (node (lf 1302679) (lf 16912769148) (lf 1302679) (lf 1302679)) (node (lf 34638576115739) (lf 116559775957036) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008925627771322520) (lf 8781587002582412951560) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8523833403) (lf 9002947957855609290808) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11074117765) (lf 3490077) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 927825091356950552) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 6789167512429386874900) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3408207) (lf 13624500363) (lf 13624500363)) (node (lf 1400875) (lf 13422362652) (lf 1400875) (lf 1400875)) (node (lf 131405666967695) (lf 950367283447365652) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 855785095008075832) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 1597475) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920812058490978322) (lf 864783491727310888) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762089264516544363790356) (lf 630578717843881992) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 828755793683021866) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 119307280490633) (lf 1008885487810871312) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705567) (lf 1144024264971190324) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 828750301762093068) (lf 1728715) (lf 1728715)) (lf 16980549869))) (node (node (node (lf 11208351879) (lf 3260711) (lf 11208351879) (lf 11208351879)) (node (lf 1026915284114751620) (lf 123155503644696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906121) (lf 8855392031758801862734) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 8707691946493453205524) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835723) (lf 3473761) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 15033171996) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 127557510103144) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 1071986464424575084) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 918828887084204067) (lf 12013723795) (lf 12013723795)) (node (lf 12819308723) (lf 113260972589096) (lf 12819308723) (lf 12819308723)) (node (lf 679959) (lf 828750301493657608) (lf 679959) (lf 679959)) (node (lf 16846332147) (lf 1062947375842476080) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080595987) (lf 774698304234946576) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 1144052852273938484) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 6789167508031340363788) (lf 6241755165) (lf 6241755165)) (lf 17114833121)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 105014166282383) (lf 7600977371862391160848) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943859833552900) (lf 16912449594) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 8707800028486463782924) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 110511187370119) (lf 3277113) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128487) (lf 11274616860) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 138553498501216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 91270202916902) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671497359) (lf 3342703) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 954849988058759198) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 950367284923760682) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826572574827) (lf 7231925407792333471780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 116558434312324) (lf 13422362691) (lf 116558434312324) (lf 116558434312324)) (node (lf 31339638497305) (lf 11543199788) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 936823494652854280) (lf 6510288981) (lf 6510288981)) (node (lf 138554908639444) (lf 8781478939281100046386) (lf 138554908639444) (lf 138554908639444)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 4630585349) (lf 4630585349)) (node (lf 123708011454609) (lf 83566373601304) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893181639) (lf 8855446067257749012544) (lf 13893181639) (lf 13893181639)) (node (lf 1892581) (lf 1044923084413141012) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3227973) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101716168335497) (lf 918839882200645660) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132676) (lf 950352989259120652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 1098971778305130538) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175837705) (lf 3416479) (lf 26939175837705) (lf 26939175837705)) (node (lf 62126769446953) (lf 9371900839435329765406) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609906966672) (lf 1099000916571226162) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 9003074047650059616292) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330428896601853558792) (lf 17047249022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11585104749883086422042) (lf 9298239971626505338924) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761883) (lf 7674485122781442850828) (lf 761883) (lf 761883)) (node (lf 1144052860663513322) (lf 9003074058645175894072) (lf 1144052860663513322) (lf 1144052860663513322)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 10201022488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912455614661) (lf 138551887888456) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 828743699055116308) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559941) (lf 3375445) (lf 15944059559941) (lf 15944059559941)) (node (lf 10994736873683535806474) (lf 1080976068271767580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8191291231262545068174) (lf 122606687879206) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 1071957877122252856) (lf 16846282987) (lf 16846282987))) (node (node (lf 114909770817677) (lf 10939990040) (lf 114909770817677) (lf 114909770817677)) (node (lf 133052920774802) (lf 1134999473396072488) (lf 133052920774802) (lf 133052920774802)) (node (lf 134704470204565) (lf 639585917098639368) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 6789203553321033809962) (lf 16175194345) (lf 16175194345))) (node (node (lf 119309428072601) (lf 1143993478645252112) (lf 119309428072601) (lf 119309428072601)) (node (lf 17114341567) (lf 13825065012) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 1044923083876270092) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014))) (node (node (node (lf 13745036271623) (lf 3195179) (lf 13745036271623) (lf 13745036271623)) (node (lf 10847144904496058220550) (lf 756691601501437980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262138234951729288) (lf 8855446074954330406990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 9002893894868871446548) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835717) (lf 3162467) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234469) (lf 17046683676) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418185) (lf 134155385176180) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016824881924623227781164) (lf 7674593222366639472676) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (node (lf 12819308711) (lf 8855446054063609479208) (lf 12819308711) (lf 12819308711)) (node (lf 974871) (lf 1062937482117349384) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 936849882931986480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 9297933711458680799248) (lf 10671579275) (lf 10671579275)) (node (lf 12953575609) (lf 1008911876090232890) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 8707628891700623392780) (lf 16980386013) (lf 16980386013)) (lf 17114603713)))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1138823) (lf 1138823)) (node (lf 8191210140627843104910) (lf 9371864802941729341456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 7822320312737077985344) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272273) (lf 87970460073998) (lf 15101272273) (lf 15101272273))) (node (node (lf 92919001325701) (lf 3522875) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 927836086473162780) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344237589254090412032012) (lf 139654889193596) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 882796797167697958) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706443) (lf 3482023) (lf 13892706443) (lf 13892706443)) (node (lf 130854635782310) (lf 7822284265248361283614) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178579145) (lf 1071972721200316458) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 8781451909986754379812) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 2080563219) (lf 13826023502) (lf 2080563219) (lf 2080563219)) (node (lf 1405154423310975000) (lf 7600977387255553949740) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288921) (lf 9002812823478508863496) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 9002893911361545863218) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 86871619387416) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 1876131) (lf 738671705970737172) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3375433) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 1080969471201902620) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854107422429315212) (lf 936825693877698572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1049465172316979368) (lf 107762877497392) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11216124835161333661736) (lf 138549069316126) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 942163) (lf 1062965523690389572) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 1044926379994775590) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560971784) (lf 83572547584016) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2064576) (lf 9372080991117006307372) (lf 2064576) (lf 2064576)) (node (lf 104576584825608356753915930) (lf 6567707499954620760076) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1711436586065756252) (lf 9003056047545201262654) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 7822338305145354944536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 114912455614601) (lf 113263388508236) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258149) (lf 1098959680723877908) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217805837) (lf 3359067) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053936882281627786) (lf 1008919572671741980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1712209) (lf 116010423418930) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1098982773421408318) (lf 15772246187) (lf 15772246187))) (node (node (lf 936828446616682632) (lf 1335324) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 29140480991253) (lf 9371810772940340330536) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 6567707497755597504520) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 9002839863767970807850) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 86871082516496) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564831) (lf 14227767348) (lf 1564831) (lf 1564831)) (node (lf 6510321749) (lf 738667307924226060) (lf 6510321749) (lf 6510321749)) (lf 17114816759))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766215) (lf 954849988058529820) (lf 11342766215) (lf 11342766215)) (node (lf 5302231115) (lf 139651802185806) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 765702107344224292) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3178857) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11611185293) (lf 92369580261406) (lf 11611185293) (lf 11611185293)) (node (lf 62127843418129) (lf 950357388916310052) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091597) (lf 6789167521225479897124) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 548916) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577454259) (lf 138549740404776) (lf 16577454259) (lf 16577454259)) (node (lf 2023641) (lf 6567779555349635563528) (lf 2023641) (lf 2023641)) (node (lf 64328208916533) (lf 936853181466918960) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1279072873654468628) (lf 1080943082922737680) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581241) (lf 13690830906) (lf 1581241) (lf 1581241)) (node (lf 1135030266232471756) (lf 882782497342357516) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16175079617))))) (node (node (node (node (node (lf 155653) (lf 138554573062336) (lf 155653) (lf 155653)) (node (lf 10551960965571011592206) (lf 7527136352371890192400) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 14227767354) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 7674647252368028483596) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1384489) (lf 1144001175226662940) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 131955623329876) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 882795697656070180) (lf 7449927719) (lf 7449927719))) (node (node (lf 43432789794823) (lf 3178861) (lf 43432789794823) (lf 43432789794823)) (node (lf 12819194023) (lf 94568603549726) (lf 12819194023) (lf 12819194023)) (node (lf 114912858317001) (lf 1099000915631702052) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007368016167116) (lf 855774093315014692) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235091) (lf 1597498) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974287270038) (lf 1008900880973856812) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827015) (lf 747672308155727880) (lf 1827015) (lf 1827015)) (node (lf 139104664576213) (lf 1098992666072973360) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1335443) (lf 3326217) (lf 1335443) (lf 1335443)) (node (lf 123705863954585) (lf 116557896908816) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 7822347334334842257472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942181) (lf 738678309751390228) (lf 942181) (lf 942181))) (node (node (lf 110512261177481) (lf 3440961) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339370061833) (lf 138546787024924) (lf 31339370061833) (lf 31339370061833)) (node (lf 130305886871693) (lf 950352988990685192) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960214593576) (lf 93469226172458) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 114354779979824) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114734831) (lf 8707691955289546227748) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671546515) (lf 15033983072) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 113261241024556) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101272265) (lf 7674728314962298044424) (lf 15101272265) (lf 15101272265)) (node (lf 2056315) (lf 8707718987882426777656) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3391773) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 44535120437257) (lf 8855365006862502707272) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 9002749779680795328532) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3457357) (lf 11476787339) (lf 11476787339)) (node (lf 1044928033423917192) (lf 927851479636181020) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 122606285127700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742795) (lf 134151156957232) (lf 7315742795) (lf 7315742795))) (node (node (lf 88520417992845) (lf 3473791) (lf 88520417992845) (lf 88520417992845)) (node (lf 32439150206995) (lf 954855485616848936) (lf 32439150206995) (lf 32439150206995)) (node (lf 1728659) (lf 5239505895649074839560) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 8560226090190170095654) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715631349909) (lf 900799095143366672) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244511) (lf 12885426228) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 747685508469276684) (lf 1810587) (lf 1810587)) (lf 2072821))) (node (node (node (lf 11208302727) (lf 3162407) (lf 11208302727) (lf 11208302727)) (node (lf 1026915284316102818) (lf 116558433779736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128106595131529) (lf 138552156323916) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564517) (lf 9002812830075578630164) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136398098436) (lf 3375457) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 24741897609229) (lf 1080980466318344220) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 107762877620292) (lf 53331750412361) (lf 53331750412361)) (node (lf 68727060930605) (lf 1098992669026058320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 10940039198) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 112161460944936) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 747685508200841224) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 9003074050948594499626) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080612379) (lf 8855193839290336739344) (lf 2080612379) (lf 2080612379)) (node (lf 35738356228145) (lf 16107044916) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369941) (lf 8707610877302113878028) (lf 8389369941) (lf 8389369941)) (lf 17114718399)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 86441664369572064459407374) (lf 105562780467216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55530505183301) (lf 1144037459110920250) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843297) (lf 8707691942095406694412) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454791) (lf 3391797) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241189) (lf 927833887449874460) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 139652204838996) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 1071946882005975076) (lf 15638257831) (lf 15638257831))) (node (node (lf 87420906365063) (lf 3342701) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040583339) (lf 1134993975837884446) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 950357389318963242) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298226494919463764140) (lf 1098968476816900132) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 116558434312338) (lf 13087801408) (lf 116558434312338) (lf 116558434312338)) (node (lf 1515577) (lf 1144008871808237612) (lf 1515577) (lf 1515577)) (node (lf 2023575) (lf 7674611221371986198536) (lf 2023575) (lf 2023575)) (node (lf 138554908754132) (lf 7674674294856513683506) (lf 138554908754132) (lf 138554908754132)))) (node (node (node (lf 872488965) (lf 3293453) (lf 872488965) (lf 872488965)) (node (lf 106113677861009) (lf 138548129792016) (lf 106113677861009) (lf 106113677861009)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 801728704534691860) (lf 843843) (lf 843843))) (node (node (lf 7379454313395251101828) (lf 3547567) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168335525) (lf 123151745237020) (lf 101716168335525) (lf 101716168335525)) (node (lf 121509793800333) (lf 950340894631034892) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388489) (lf 936842191719497770) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 26939175854089) (lf 3219847) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446957) (lf 8855392005370522796062) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966728) (lf 950367285460631602) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 8560226089090658467876) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (node (lf 67624193450035) (lf 9371900847131911159852) (lf 67624193450035) (lf 67624193450035)) (node (lf 778333) (lf 9002947931467330224136) (lf 778333) (lf 778333)) (node (lf 17114833147) (lf 8707908139066776682552) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1008889885857579032) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 9371900862525073948744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 8707628896098669903892) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 58827831861259) (lf 1135017065582231580) (lf 58827831861259) (lf 58827831861259)) (node (lf 131405532717199) (lf 1062965520469164052) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 882806692772347960) (lf 16846266603) (lf 16846266603))) (node (node (lf 114909770817679) (lf 89619861766160) (lf 114909770817679) (lf 114909770817679)) (node (lf 92487031319405306755432466) (lf 918826688061063208) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 7674476113383164837896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 882798990016774186) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 119309428007061) (lf 1080943082922541072) (lf 119309428007061) (lf 119309428007061)) (node (lf 1432179870104240158) (lf 954875276826345524) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056403) (lf 855771899526365196) (lf 2056403) (lf 2056403)) (lf 16980484317))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 131951596797976) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 116562057658446) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 8781478922788425629716) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743109) (lf 3490145) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926672416805) (lf 1135030259721961500) (lf 59926672416805) (lf 59926672416805)) (node (lf 53331750412305) (lf 129756533358700) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 747687701318516772) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013756563) (lf 918828892922937388) (lf 12013756563) (lf 12013756563)) (node (lf 12416606375) (lf 8265096200508301541416) (lf 12416606375) (lf 12416606375)) (node (lf 778263) (lf 855771899257929736) (lf 778263) (lf 778263)) (node (lf 16443662515) (lf 1098976173398310960) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595979) (lf 7084324422609508073488) (lf 2080595979) (lf 2080595979)) (node (lf 175926223028272) (lf 900825483422728250) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369885) (lf 7231889365801174908940) (lf 8389369885) (lf 8389369885)) (lf 17114833089)))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 1204357) (lf 1204357)) (node (lf 87421577519247) (lf 8265060158517142978576) (lf 87421577519247) (lf 87421577519247)) (node (lf 117111747322053) (lf 17046683706) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 8707908114877520871436) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110512261111943) (lf 3359035) (lf 110512261111943) (lf 110512261111943)) (node (lf 57728185999399) (lf 1134999473395925020) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928820162573) (lf 139653010145376) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 801732003874881574) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124972175) (lf 3375473) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040386703) (lf 10603675678) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573265) (lf 950373881993625642) (lf 123709085573265) (lf 123709085573265)) (node (lf 69826572574799) (lf 7674647265562168016932) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 35737953443865) (lf 105564659515436) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 1044909887320358920) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 9002839868166017318962) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 1409392645) (lf 1409392645)) (node (lf 864779649745617040) (lf 900803493189877784) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15503794375) (lf 123158187999296) (lf 15503794375) (lf 15503794375)) (node (lf 1925349) (lf 1062937482922655764) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3260741) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160359) (lf 927847081589604380) (lf 128105521160359) (lf 128105521160359)) (node (lf 8117504253868195217548) (lf 950357387305697292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461640) (lf 97867272699952) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361882121) (lf 3441021) (lf 44531361882121) (lf 44531361882121)) (node (lf 62125695639569) (lf 8855446048566051340318) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906933904) (lf 1062965522885083192) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114718415) (lf 765703199339659302) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573011789929414664) (lf 1144052856904466556) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16980123821) (lf 9372026947921477763116) (lf 16980123821) (lf 16980123821)) (node (lf 1007691) (lf 720657313635139596) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 9003083065844430651448) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7231862348606289805445) (lf 3490079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274414894044227608610) (lf 105563317338136) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147973) (lf 139651399532616) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 855765297221992468) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3391829) (lf 24740957921293) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 13690830876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125297806) (lf 116009886548010) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 1098979474886524984) (lf 16040943819) (lf 16040943819))) (node (node (lf 114909770817673) (lf 13087473688) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339638579237) (lf 1144006672785031208) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 7674485120582419595272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 8707664936990316838954) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119309428007049) (lf 6346391609265000529936) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 1135020364117164084) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 1062937482385784844) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102))) (node (node (node (lf 40133315338247) (lf 3244331) (lf 40133315338247) (lf 40133315338247)) (node (lf 10847144904496058220550) (lf 86865311154204) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 123159127523406) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 9002947938064399990804) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 3195235) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234445) (lf 1144052852273938460) (lf 11611234445) (lf 11611234445)) (node (lf 44535388905489) (lf 1004393987374891044) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873101) (lf 8560036937906308562980) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46731190509587) (lf 113260637044788) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416508055) (lf 123156577386536) (lf 12416508055) (lf 12416508055)) (node (lf 1777875) (lf 1098966279136378888) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 1044936275599491120) (lf 2007157) (lf 2007157))) (node (node (lf 86871821664394) (lf 9371720687753653223440) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953575585) (lf 12885426234) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 9002776796880513089548) (lf 14832804045) (lf 14832804045)) (lf 16980517089)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 8191210140627843072142) (lf 8265069165716397735952) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 8265042170506912530496) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 936836692953399310) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187370117) (lf 3162431) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727649128485) (lf 11543085084) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947084) (lf 630578720192692232) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040680) (lf 1044926383753330726) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10671480967) (lf 3506545) (lf 10671480967) (lf 10671480967)) (node (lf 130853293572238) (lf 8265006123018195828766) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724066449) (lf 1098994318964588586) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503521126143666995278) (lf 9002812838871671652388) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268893331) (lf 14228414548) (lf 10268893331) (lf 10268893331)) (node (lf 11511056563710483300376) (lf 8855355984270085161004) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973286937) (lf 7674674271766769500168) (lf 5973286937) (lf 5973286937)) (node (lf 2023667) (lf 9002947954557074407474) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630683653) (lf 3375385) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 756688303771942936) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 7600977402648716738632) (lf 15503777927) (lf 15503777927)) (node (lf 1925351) (lf 6567779561946705330196) (lf 1925351) (lf 1925351))) (node (node (lf 10403029131) (lf 3408201) (lf 10403029131) (lf 10403029131)) (node (lf 128104447385737) (lf 12885426204) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 1062926485121818636) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992019110232232) (lf 114359947362352) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10035389090457605750796) (lf 3359103) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11216124826914660876304) (lf 139648580960286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 679955) (lf 1098994320709419076) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 6789203551122010554406) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 711647907975233552) (lf 84122774184073) (lf 84122774184073)) (node (lf 16913006764) (lf 113254932627508) (lf 16913006764) (lf 16913006764)) (node (lf 1827037) (lf 6789068428839538032652) (lf 1827037) (lf 1827037)) (node (lf 1711436586065690716) (lf 9003074061943710777406) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (node (lf 95119098552453) (lf 112160387203096) (lf 95119098552453) (lf 95119098552453)) (node (lf 128106595147913) (lf 116561923440716) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852630117) (lf 6789203541226405904404) (lf 7852630117) (lf 7852630117))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1080977167783411740) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 101165807853624) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224444023324234301610) (lf 936856485370658884) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 936836693155233932) (lf 548892) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412517) (lf 7822320299542938452008) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 6789068426640514777096) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 7674728333653995716650) (lf 16175177937) (lf 16175177937))) (node (node (lf 7969822186296669536392) (lf 9371657637358869921808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2089151) (lf 1135023662652096564) (lf 2089151) (lf 2089151)) (node (lf 6510321741) (lf 6567779557548658819084) (lf 6510321741) (lf 6510321741)) (lf 17114816751))) (node (node (node (lf 40134926016521) (lf 3211569) (lf 40134926016521) (lf 40134926016521)) (node (lf 15503532199) (lf 1008893184392282140) (lf 15503532199) (lf 15503532199)) (node (lf 5167996939) (lf 8855446078252865290324) (lf 5167996939) (lf 5167996939)) (node (lf 9003074085041038983332) (lf 90170691289124) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401540) (lf 3211625) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218149) (lf 9371702681051725103134) (lf 15906218149) (lf 15906218149)) (node (lf 62128917192777) (lf 1004400584444756004) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104396091565) (lf 8707628904894762926116) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46732801187861) (lf 1597492) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 139649252048936) (lf 12013854871) (lf 12013854871)) (node (lf 1777815) (lf 6789140484234552836104) (lf 1777815) (lf 1777815)) (node (lf 13724936101522781798452) (lf 1098982770468175920) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1279072873654468620) (lf 9664102416) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581217) (lf 954876376337989690) (lf 1581217) (lf 1581217)) (node (lf 794719) (lf 936825693676109836) (lf 794719) (lf 794719)) (lf 139654890127584))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 90119) (lf 90119)) (node (lf 10551960982613777399830) (lf 7600923328666862616592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 1135023662652096570) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 8707664920497642422284) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869320014209030) (lf 3227955) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 92362869375004) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 9298239993616737894484) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 936838893184614436) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 3195245) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 9297933719155262193694) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 950352991003951142) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298240007368016167084) (lf 936838887815643172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108257235077) (lf 954868685058244672) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986675349635222) (lf 1080958476085526572) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1826967) (lf 6789149491433807593480) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 1062977062656868400) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 106113677910161) (lf 8855446040869469945872) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 8265069192104676802624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 747685509006147604) (lf 827459) (lf 827459))) (node (node (lf 110512261243017) (lf 3473729) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728186064937) (lf 139646432870428) (lf 57728186064937) (lf 57728186064937)) (node (lf 130306155323589) (lf 122604673695752) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 801734202898137130) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 3252619) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941055115281) (lf 112160789856286) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085524113) (lf 134154579509296) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194319) (lf 9002839860469435924516) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 16107462768) (lf 1237139) (lf 1237139)) (node (lf 105565532782744) (lf 9298086849239174463532) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272217) (lf 8560226073697495678984) (lf 15101272217) (lf 15101272217)) (node (lf 8523849851) (lf 9002866893062316474424) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13221568645) (lf 3440925) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 9297933715856727310360) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 113263120072776) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 765693303735009300) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3490125) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468488) (lf 1008916274136809500) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 950352989795991572) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742763) (lf 828760198708920370) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 3506559) (lf 114908697059469) (lf 114908697059469)) (node (lf 11289668610479358230546) (lf 1080956277062271016) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1744981) (lf 720652915320127496) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 8707908129171172032550) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 119307817394325) (lf 918813493921284112) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823350956091) (lf 927851479636181044) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 765699906978791436) (lf 1827019) (lf 1827019)) (lf 2072813))) (node (node (node (lf 13355786375) (lf 3211559) (lf 13355786375) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 9298113859841822457880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668971721) (lf 139651667968076) (lf 128107668971721) (lf 128107668971721)) (node (lf 6778560549) (lf 7231952420594004721684) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743115) (lf 3408225) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964965) (lf 14227767324) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 116011631378500) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 1062977066146562152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 9298077839840896450600) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 765699906710355976) (lf 680007) (lf 680007)) (node (lf 7986896947) (lf 828760191729549360) (lf 7986896947) (lf 7986896947))) (node (node (lf 1946378259) (lf 92368640737296) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 16912449588) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 765688905688498188) (lf 6241820701) (lf 6241820701)) (lf 9408965512754617893054)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615247) (lf 9371810759746200797200) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 16107044922) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 9002839847275296391180) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110510650499207) (lf 3178809) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061863) (lf 1008898681950502940) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928551710733) (lf 9372081013107238862932) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911047) (lf 1098968479770247204) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3244399) (lf 9731956871) (lf 9731956871)) (node (lf 16040419471) (lf 1144001175226843166) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 950360687853895722) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298240007367613317292) (lf 6789203550022498926628) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954846693886673028) (lf 13422362659) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953542185) (lf 954857684640153644) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002143725928598) (lf 8707628889501600137224) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134706416615636) (lf 8560118010396182773810) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1409359877) (lf 3326221) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 139647641436176) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 116561118134336) (lf 5302198343) (lf 5302198343)) (node (lf 942187) (lf 828750302298963988) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3178821) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 92919941079177) (lf 475164) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 87970326142988) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789388457) (lf 1044928582776586282) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361898505) (lf 3375485) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695672337) (lf 116558836432926) (lf 62125695672337) (lf 62125695672337)) (node (lf 8265082710607389065360) (lf 1062965522482430002) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203773452495) (lf 9002947946860493013028) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1253401) (lf 17046683683) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 123156845821996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761931) (lf 720654015100207116) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 9003056044246666379320) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074183301) (lf 3359007) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 10200973336) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 123158724870216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 9002776801278559600660) (lf 1597603) (lf 1597603))) (node (node (lf 1155085) (lf 3490127) (lf 1155085) (lf 1155085)) (node (lf 10994520700901422022666) (lf 954875276826345500) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532684431) (lf 122606553661476) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 1044936279357980728) (lf 15906726091) (lf 15906726091))) (node (node (lf 88520417976457) (lf 10939924496) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 1080956277062320168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726246480931749908) (lf 8707493781512778776584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488242360368) (lf 1062942977795948586) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 101715631349897) (lf 9663905808) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581247) (lf 13690830900) (lf 1581247) (lf 1581247)) (node (lf 1728667) (lf 882793497290637324) (lf 1728667) (lf 1728667)) (lf 2089087))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324080283297005574) (lf 138548666662936) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 7969930299079227113608) (lf 9298113889528636407886) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 9002839851673342902292) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787525) (lf 3514795) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416781) (lf 16107044892) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434513) (lf 129757338665068) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824881924623630434348) (lf 6567788577942053109796) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 7748434236364146507923) (lf 918828887084392492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606359) (lf 116559507521576) (lf 12416606359) (lf 12416606359)) (node (lf 974919) (lf 936836692550746120) (lf 974919) (lf 974919)) (node (lf 16577880243) (lf 855785088431358000) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 7527046280379342618640) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 918839882200645690) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 7674611223571009454092) (lf 15101305045) (lf 15101305045)) (lf 17114734817)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 8191075032088930599054) (lf 8855355968876922372112) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 7527172407557188288576) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 9003074034455920082956) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432581) (lf 3391803) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727112241161) (lf 94561490010140) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 138554572243056) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 828753601639153702) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 3408241) (lf 13892722831) (lf 13892722831)) (node (lf 16040583311) (lf 1134993975837933598) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 1044951123436044330) (lf 132505178595473) (lf 132505178595473)) (node (lf 69826438324303) (lf 8560090981101837107236) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1677910035) (lf 13691805772) (lf 1677910035) (lf 1677910035)) (node (lf 11511056563710483300376) (lf 7527172396562072010796) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385241) (lf 6789203534629336137736) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 8707718984583891894322) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 10200776728) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 131954281152576) (lf 13490512007) (lf 13490512007)) (node (lf 1990885) (lf 1071944682177413140) (lf 1990885) (lf 1990885))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 128104447402121) (lf 954868679756480540) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707800064226900869260) (lf 950360685840629772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1080992019110461608) (lf 101165807632432) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44533509398541) (lf 3473789) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446929) (lf 123155906297886) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609772716176) (lf 1098994319904112696) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 9372026984762366017742) (lf 8707628905994274553894) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330573028832560988180) (lf 684626311687372816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1573036) (lf 138550008840236) (lf 1573036) (lf 1573036)) (node (lf 614427) (lf 6272559594774731063308) (lf 614427) (lf 614427)) (node (lf 14020088513050675347548) (lf 8560226103384309628990) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1105927) (lf 3522847) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 8265042148516679974936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 8265069198701746569292) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 936830091722620948) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3424597) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234443) (lf 1135019264605519900) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125265038) (lf 14161281072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 1062953976402378814) (lf 16040943787) (lf 16040943787))) (node (node (lf 720655664502898824) (lf 10939170844) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339638579221) (lf 8265006128515753967656) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 720657313366704136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194321) (lf 9002812842170206535722) (lf 16175194321) (lf 16175194321))) (node (node (lf 6789122479188201341064) (lf 7084261372214724771856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17114341567) (lf 1144027563506122804) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 1098966279404814348) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 13745036271621) (lf 13745036271621)) (node (lf 1384615) (lf 864777994168942620) (lf 1384615) (lf 1384615)) (node (lf 8560262142083443753096) (lf 131955220676686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 9003074038853966594068) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3309923) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 15906218155) (lf 756691602709479454) (lf 15906218155) (lf 15906218155)) (node (lf 62128917192781) (lf 950352990869733412) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 765702099828031524) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 29139004497941) (lf 123156241842228) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405095) (lf 9298167911833444024360) (lf 16577405095) (lf 16577405095)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033)) (node (lf 68727329415221) (lf 1062950674377408560) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1279038238836817932) (lf 900799095143563280) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581247) (lf 954873077803057210) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 801717702841729036) (lf 16980353237) (lf 16980353237)) (lf 16980517057)))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1597575) (lf 1597575)) (node (lf 8191210140077751713934) (lf 8855364976076177129488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 109964048269376) (lf 125908377247941) (lf 125908377247941)) (node (lf 8302034753247350751392) (lf 6567779558648170446862) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261111941) (lf 3350935) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833158153) (lf 1135001672419213340) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082885) (lf 122606285029384) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807456308923179341512744) (lf 1062940782262845478) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892706439) (lf 3195253) (lf 13892706439) (lf 13892706439)) (node (lf 130854635782286) (lf 8855301933377975222302) (lf 130854635782286) (lf 130854635782286)) (node (lf 132506252353741) (lf 116010422517808) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192090831) (lf 7010591500505180471332) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671562903) (lf 14228676692) (lf 10671562903) (lf 10671562903)) (node (lf 12953526441) (lf 112161729380396) (lf 12953526441) (lf 12953526441)) (node (lf 15101272277) (lf 8560117987306438590472) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 9003074055346641010738) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 4630814725) (lf 3408153) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 7527028270378879615000) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 8855355999663247949896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 6789140490831622602772) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3424585) (lf 11476770955) (lf 11476770955)) (node (lf 128105521160329) (lf 1135012667535654940) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695823) (lf 1098994316951322636) (lf 1695823) (lf 1695823)) (node (lf 1080992018976014504) (lf 127554087092272) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10035389090457605750792) (lf 3383707) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11216124835161333661712) (lf 7527046293573482151976) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1745107) (lf 1062963868517163088) (lf 1745107) (lf 1745107)) (node (lf 62129856946225) (lf 9002812839971183280166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094462613) (lf 756683904920027152) (lf 101715094462613) (lf 101715094462613)) (node (lf 2064556) (lf 475188) (lf 2064556) (lf 2064556)) (node (lf 1810643) (lf 8707529812508821061644) (lf 1810643) (lf 1810643)) (node (lf 1711436585663037532) (lf 8781587035567761784900) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 2617368583) (lf 2617368583)) (node (lf 125905692598437) (lf 113259898847256) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107132035269) (lf 8855446073854818779212) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693637) (lf 7010564470111323176980) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 3473755) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 13825064988) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 116010826072120) (lf 53331750412365) (lf 53331750412365)) (node (lf 1941613) (lf 1044949473497514064) (lf 1941613) (lf 1941613))) (node (node (lf 936836693155233928) (lf 1597468) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64324987412501) (lf 7600977385056530694184) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 7674512142180183867400) (lf 729171) (lf 729171)) (node (lf 16175145169) (lf 8707746001783609655338) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969822190145161576584) (lf 6346436645261274316816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 1144030862041055284) (lf 17114325151) (lf 17114325151)) (node (lf 8389402717) (lf 8707601870102859120652) (lf 8389402717) (lf 8389402717)) (lf 17114816703))) (node (node (node (lf 40134926082057) (lf 3244337) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 1080950779503951900) (lf 127004935774343) (lf 127004935774343)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 1892455) (lf 801730904363253796) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3228009) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 774706000816341022) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 950360687451242532) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057627309) (lf 9002776810074652622884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 83418980840614172431630340) (lf 475171) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577355943) (lf 94561892728876) (lf 16577355943) (lf 16577355943)) (node (lf 1728711) (lf 7674584199774221926408) (lf 1728711) (lf 1728711)) (node (lf 13724904574675183108148) (lf 936856480001851440) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164980977407000588) (lf 1143993478645448720) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 13825065018) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 1062926485121531916) (lf 778319) (lf 778319)) (lf 139654890127552))))))
set_option maxRecDepth 524288 in
private def p32059 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x197c24b84010dda24244858811102e22cc416841302fa038c05b837985e63632130c28506f236641308d9d06ae0d6483990631abe36b46c682dd04be097417d82fd07ea35346d4887110e621d43638809101a20444828867110e41d481f86ed0c4219541388da70562362281fc2851b261d146d382b120d236243b18813869e0024137426184c20bcc4095027920a1bb2409d06f04c3204c15d8da7055a36241bc8d99050a40fc015804b00a609840278d5f06be36b481390671b19409e0b18da50cb2100434190270da21f2c386848b04e221944338809101a22bc4428413069e151c3b1878ea04f36946a68da9096e125c813503f90260aec6d382ad1b121a0c1bc8d99050a364c122826b0ca619d433d86791b5236946d6874508021d9481f8d8d12de02fc07a8125067a21fc1389059902221a24b7c24504d619ec6d286751b52364c6a684b7092e25bc4f7503f8d9e1b1c43c88f98c62206c47c48139b26091416e8813207e363247ac04b04d5204e16e82bb1b4e0ab46c4868306f23664142824520f236ac409826b0ca619d433d86791b5236946d686c308021d94318905911e9204e15d8da7055a362434183791b320a146c9804b04c2013c6a68d5f05de0d7c0b18da91b5a1f2c3c582710ec621ac409834ea0f30b741568d8906f236641428245061e355402f826f10ca219c404880d11f6202c83c826b0056012c029804f1a9a36946af80b50802058c00750798576369c1568d890d060a146c986530cea36a43a2869ca0ef0b746c98245002602fc1358d4d0cea0bbc6d45063848a0d5c1ac8d5f20c636b283ac48b092e3fec6d25073848a0d5c1ac8d5f1b5a0bcc831c04f0cf209aa267c40500da133c347843e86f309148318d5f009e05a41bc906584d618dc1a946cf8d8e0b42366c6cd0d9e175a1fac2dd20ca364a1bcc2f31b1a0b748318d5f20de0bec17e8d4d1b5202dc36382d500af21c44398809101a21ec4338d9d02d209141a987710ede192c02782851b26015c15883791b4e368c3a283e50675015e6548cab1b1209bc02b805f0052355406380c30bae06240c881a30b4617dc1c481df07ea0eea837cd8d05ba0a148378d92a0e32194495887aa0c7418c6c682f320db091483686350c6e0d4c01082daa0db09141358013002a0d4c32282daa07f0b841718d4d1b52012c81f5063850a364c83182dd20da3674837c2ad057636246d3868304e2219c406887320cb41941688d4d0d8e0bfc6d4506d84be0d946d6906b8eda41a63e2878aa0c7419c6ce836520c636b2833c2851b26091415682bb1b12369c341827110ce203443990651a9a012c13586751b521b1c17182d0a0cb02dc17082cea0c70a146c982450cf21db413580190056012c0298d4d1b4a02dc17082cf10e221cc404880d10ce418c13b8d88a0c7100413886210cfe1a1481186511b56125c3658da8a0c3219c82fc92d10e54176122867904c9416e0b183469027204c4445059901a219c1385057910624ac4475055a082209a829c40300a619ec21350518fca200a827c40300a619ec214504d8da20b6a825c7b5078141263419047847e09c2822c17f1077205c41d5043848a19bc1325041925621c281fc67504d540f6004834a897b15f41c444b7897a170425b503b890a12e281cc8e3105940de4159035924e22ca819c76d06a540c61228262a05f0914029867b04cd40b6484902b924e2172814c6610076096a813cb8312da0d5c1ad8d9d1afe09ac1328d9305760ab44b58da6a04b1b6c06582da967f19e43b68353002a09aa4b7c69912da09ac33a8da9061e1d143b08b9c92d7362434c8293167e2e0c341896b12de00ac025805304c2013c6a689ef1b4a357c32c90251b1a0c3c6d58741173a1d8436887c70e19409605b9023101221941385023904e22bc071817d0825408633a8760a03f1bb4438892b120927be6a68d5502b604a44f7501d8bde167c30f470f86021c2e38586350e1d406e120805f04e5406649f884ea02f1a1c35a50158cda1ad2809c76d0f1d40464fe8a250ef228b2807c9fd149e01ec5e4447780b611da806cb410d362e62805cc1f14b20e445e45009858e0b0433786b4a00f032c2eb46bf8d7e2c92802c6050b4a149c30f46bf95f61a6c59c46bd8d7e18cc35e50038c0a14fc2cf858e9b070a4c1438d809ab335646b0835b1b0535661af835d1ab13fa630285070902134a231c6071fd1115623184550b1d400636987369fff3f4c10f8ffd83e600a223bc68304e911c623b857908e13fee20185530cee10aa369c6d50da6175a7fcc5a903b93fde2d481de91ab239c352c93311a91a8e35286210d453fd646b8929108d3fce2f081f90c223fc64228fef9266239a467c47b0935207640e88ce8adb15cc2b687d29fdb181c21984810a0a134a7f5c6050a1a3fa621984d69fcf10cc302850d09a53f9624084b29fc71dc41a94fe1909e24fc41e4fdf8c0607bc3d582091fbb1f4c7edc85511de251a7ecc7a30ca107860f483ae83af07842be81d69faf032416d4fd58d8e1baa7e9c1a503e2087a380c66b0d6916b637b87010ca1158629c85610b5a15327e8c5fd0b26176c3094fcf8bba13e424d4fcd9b5636a439f8d929f9717f4281859b0c2d3f262ee85fd09f203062cd860e817b02f406085d69f8f013c1354fc5847a095a7e1c04901ed) (ReplayFast.packedGroup 6 0x1f1c3a8870684c325bc1308d8c859b25bc6c48d8d04820de414282c70cde18b41668d9904e2219c4068873110a0ee44b78d8d048241d402b82451f8e357c0b1834b0c5e0b4c05b88f4877325bc6c6888f211d0b36316896f1b123634120907506f20a141388867101a21cc16682fb05fa35346d480b70d8e0b4a166c379050a36746c482cd1b46015c6c983e512de3634120862d04e22194404907510f60cec39c8867101a21cc45782c70cde09144b4826b063600ac0258053009e1a1c6a68da51abe402405b844105a6188c59f84110a9236b2166c379058e19bc12282cd077209ac18b804b13d50ee61668379058e19bc83a805707720fd2809c24110ca21c41398811800e0b4a1fac3cf17010ee64b78d8d20ea09141f1826b0772012c02987c71a9a36946d48fcd0cbe407a166c62d12de36246c6824106f20a14166827112de36346d586c9048241d4433880d10e6223c16942cd92de3634120901307ea40f41668810a07b25bc6c6824120264232414c92d1051404e1bc862d12de36246c6828510e62034433901b20f920464b78d8d048241d481e462d8c5a25bc6c68811111f02dc837481186f236243428dab0c5225bc6c6824120ea0a141698873101a219c137805f1aaa0c5c6d1896f1b1a09041bc828520ea18a416988711012223c6ce80572116364a316cd890d0a36ac33f862d0c5218841bc82c70cde36744b78d8d048241d41428d93212a00ac0258053009e35344f58da51abe02dc18b881105a6368c6cc887107ca202443d88af06761ce480484410822151c2a490131b5942561bc82c7212719bc848c24504d540f616980b920f920464b78d891b1a090483a8379050a015c314862b05a621cc43a880d1022219c443903d04dd423e4b78d8d0482423683a82d304c31b1c130508b87ca0e62844c3fd1add201e403800ea10f08fc3428270a0e704a419c496f85e60914844866f04d6012c4f5830f0616368c4b78fcd0da241ca4f5cd4d20ea015c6c98d5502b604a44f5496f86f242241588d8912de367483a82851b260f94843508992de0de413b82c6a10f0cec838908492df0bcc84386d706f20aec6d39075048a0b6c00980bf12dd421e1bc82bb1b4e364c6d5874120ea015c12282f3170e1d8433a86d120e609aa83acd93048a0b7483a86350cea36a417782e31a9a363405f82daa10b08fc138826f0d0a017c6d5830f1aa9420e3a0869ca0eb0b746c9824520ea36a417788f4a0ff249c484507585ba091483a88f591ea353248fc91f125a23f283dc403085712bc21550778802198c2a48412a0eb0b746c9824505c23634368907705b53f1e1228fc6a0e7004c16d4379848a0de416e826506f2364c33a8da905de098c6a6506d9256220a492c781030220ec492506b910e249c43a506586223552831c06d0b1d40fe201842a92472444491496b816e0b4c43a8811110e0d2a1bcc3791b5a015c6c990671b4a198c4b5866f0cea369c6d4874504c6353425b849717060bcc80f8d8c84c7091402582fb04c5407e363824120c525ae1bc8dad20ce36943318401048a099413482f305f60bf4015804f1b1a35346d48d5f048202dc36384970a920b4c2098871125622ba1bcc2450cf20de41798264902f24b443e43798cf209141328d8d05fa36a43638679207e090417d90671a9a369405b84970cbe420a02bc05712d60b7440b8dad05fa0de240bc057048a407c134804f1abe012c6a6802b12d60b748338da5080241b433182f305fa36346d48817016e125c16990412045407e4b5906f12d60b7402b8675203e36346c9866f1b4e36a43a288170ca6419c6d2906d20c702dc24b908292d7015c6c9824504ca098c33a804b1b5241cc4b54057848a015c8358d9d20c6366459f8dad06ca419259fc245167d41966af804f02d24192835c057073e0eda02bd06d05ba0bcc6c680571b3a0bec17e8d4d1b5202dc363907a80af015c130c2fd1b51015e1c682611b320bcc6c682dd20da1b1c17d8d4d016e41ac6d683651abe015c169506b84c2366412f906a84c30bcc6c682dd20da0bec17e8d4d1b5202dc363907b1b3a0d646d683571abe41b416e82f304c2363417d8d4d016e0bf46d486c70752368c12e8d9320ea41fc1588da70caa1d14841c6ed120a202443882d2a1031104214507f9b1a1b1c1428d8905a621cc406886704e209bc342805f1b5641f618b8d54a0f7363414282ad057636246d3868304e24184169481b9036243283cc92b10c941b61208d8d05e6090c6cc824120da363280fc2f312d509866c9824504c2407c16e826504c619d40258da920e70bbc6a6501f84c2091480f867505fa099280fc26120ce369420082451b520de46d6865d102e25ac1798d8d203e09a4015804b009e35346af80b7092e408c82082d4a03f09841bc8dad12d60bcc6c688171b5219748338da51b2619bc6d38745203e41be17d8d4ca03f02dc24b901f05a9419e12280530cf609a24f7c65d080200e424b84130ef21bc24b5cda91b260914817826504c63694337804b1b4e353425b8745092e2e744f7896b062a1d8240bcda91b26091436186c71b563634179902f04c636940258d4d096e0c3c24b89ee86f336a4122867904ca09a4015804b00a6013c6a68da51abe40fc40b86c706f140fe6d48d930e721d147e68da7105b1a1c35b48179b52)) (q (ReplayFast.packedGroup 6 0x277a1dccd9304d6368c07e8d990752363416683071aaa0d146a68129016a015c6bf803705d60c246d5885b10ba24b4493887d10560cf406f87391f9a1d0424586d105ee369c3348708868b09ac6d180fd1b320ea46c682cd060e0c241248d9300ae35fc84e82f510d236a47e686c10cc20bb41a2885b10ba24b4493887d12121bac37687b509160ee419d83e307790ee66c980571afe0bd414c8d9d077a12bc07c43459b26015c6bf826b1b4603f46cc83a91b1a092484e8da905da198443486450c6a0bd405f82cd060e08f41a282991b3a0ee412d802b076e03d4257c3f902bd0ee602b8d7f01fa36641ae90691b590d166c980571afe09ac6d180fd1b320ea46c68249213a36a4176866110d21b0416683091f9a0bd42578907125a21f41dc833a859b09ac6d180fd1b320ea46c682491b26015c6bf823d1b120a1c1a28d55061e36ac342827110ca24ac4828859059a353484e88691b521b0433082ed095d0b3602b8d7f050e03f46cc823d05d600dc0df825706b60d7432986670cc2357c1668dac868b364c02b8d7f1b120a1c07e8d9904d6368c1d48d8d047a03fc02f832104de1b5c4328867125624b442c880b0c4a06fc1a288691a9a00dc05a82570c4e003a434c249017e0bd416d46258492015c6bf82eb111e02fc6a642518c4a188411e8869110e09c41288348921b0b7484c4811847a0d1c002825a8d9f08f41d482e70d9d0c16322878a84d709ac02b8d7f1b260a641438d9d06e63622135c0fd1b32015c6bf823d04d6362418283130622364c6c68dab1aaa0b7c364908b10ea21e4493889f10ba24340df835b06ba357c6d684af0ca6199c33082cd9b4a36a42a982cc895f03f46cc80571afe06fc1ae8dad06b6357c11e8257005600fc2158da51b523f347fd827389161bb2135c0571afe08f41358d8d04e636a433086c705ce0c5c493887505a6000c003825720ca09ba18bc23d10ba21a412b800104dd09ce07e8d9900ae35fc257827306ba0d546d68d9d0f960fcc1dd427384d6363402b8d7f037e09cc42c8d5512560c5c4b744af84d6363402b8d7f05be364a135c0571afe09241868d931b561a1482388651256241442c826b05d60bb46a6909d1b5109ae6d580fd1b32015c6bf823d037e0d741aa8dad1b3a0fcc2578da91f9a198436186ed04ae122c01f826a895f0bdc82641bf80ae35fc11e825304aa00ac01f803b006e19843328da51abe35346d48dad095e3fea07ed07d1b12425c5c380fd10b224ac4388865037e367402b8d7f1b260a6411e908504e209bc6c68629102141f683e8da3212e2e1c07e8859125621c402b8d7f047a0c141898311211e36325c3cb871b2541f60df8d9d1b260f9484b80571afe0a64125823d2136363418383091aaa41f46a6909d1b523f3433082ed0676205c12a507da12e06fc6ce80571afe364c14c907ca13b1b4405f82f905b5426e0df8d9d1b260f9484b80571afe0a6416f80fd10b624b44488398a0fb0bac09480fd0672205e40b885a93d71a1483e40fd837e367402b8d7f1b260a644f540f981f2004c07e49eb80ae35fc11e825504a619944f58daca1331f141e05097837e367402b8d7f06c20d8c6af8dad211b092c84650958cee1e2a847cdab1aaa422e364908a84e7017c11e908f04e61884314825520ea422a847c23d10ca219c495892d10b221cc12a8623211542360b49032a11702e416950898bde156283ec23d051209c283ad04110b141be47188b6a0cb41e442c504d8f960f0281ec1c5074d40860b4901f809206225c0c6c70de125a6344865090131cec4b44707886e00a20dfc0571afe364c0df82870e0d1dc6200854908210b3e11e82df01720b3c43a892710ba096a0dfc36d037d154605c880c839b216c40b833a837f364c12580571afe08f46548cab101224ac42c8b871702095c015803f007600dc6d28d5f1a9a100c0b48189032207340df81c50aa2404c31b87710ede02f42c78029086e01b421384a30bae07d41b5821ca02705a4804c24b06a52e0602b8d7f0cca36b43b68b80970f092c02b8d7f05ba0bac16f82ed1a9a36346d480bf20992e0602b8d7f0ca619846d487cb0f1527ae02b8d7f005600fc01d8da51abe154c0b48190885719c402b8d7f005600fc01d80371b4a357c6a684030aa610aa404cd891012364a4b7cdab0d0a1b2480949698d861baa47ac0b502520372404c87110ca015c6bf823d101209bc3148685000e017c6d58d5512d20b4c47a496980ae35fc16f88f5861e3632447c0571afe0b7416f82db1b19203611e82df059d202602b8d7f047a0db46c4828704e11c1e1b68d888c5b16842c743f58cd21ada1bcc0510aa60642166c7cb0f2509ae6d2826180ae35fc1ad835d1abe36b40288ffa80af0de402b82610562369c1568d9d12de36341209075050a364c17e82fb1b5235343638745016e0b4c438880910f60cec19e83e5025241946d1405786f209841568d9d1b2609ac6d183e520ea015c8448b8084d709841bc82b11b4e41d402b8d93048a0c4418989eb1b56012c3a0826b20422e1a130d075059a015c13083b907f62e02130c379050a41d44b78d8d1b120b3415d8da70d0609848098809120a23ec6c982fd05f636a46a687450caa407c34f86ed1b4a1104245905287730f8c1db426192de363436086c70d9236a46d5867504c2) (ReplayFast.packedGroup 6 0x213c49e842a895f17b4257488383e6041c10b48739fa221c61f5886591da23bc454485d927e24f2257c3c9095d21562cd861290271f4c49e893f11420faa408c43308e9203649989309017180c1e281ef040d1c6e49a86950a991b3e46c88ef12721eea34ac92911ad1a4e2f386258a72164c2a688d51fa1154e30087a705f21f4c4988933128112be30087a705f224c44998851128210ae10385730fa5104e2a688d71252211c0fd43cd8f76184c1dccfef12610d4e4778854869f3fc40fd434d926621121a4c3eb068f213c1a2c93f11410c5e0d187a107090be63d387ba85a307ec167c84f059b24fc42142738c0a4072135c1f30431095e01f825684c317d420a855684a31a54349858e837f1914324816d06a5001602b8d7f1b26001416f82ed05d636346d48d4d001b092484e400b809203ea002c2cd1b2603f46cc80571afe08f41288125000a0d1c6c482611b4e0a7432d81bf10b224ac438888311e609ac1a6800d0016058c4068d5f1b1a0c241838dab1aaa1a0409486311a9a1b0c05f80491b520bdc07a426b800a364c02b8d7f04c2369c14e81bf10ba249c48488591256220c43883471b120b3407e8d99047a18bc1688d8d061236ac3a0905b1abe00141a38d8904a204941668d9300ae35fc11e82d11b1a0c1c6aa81291a9a012405f80f501ee0be42458da90cc21bb2130c00504a204941668d9304d6368c02b8d7f04c2367414c83e5037e216442d892b125a227444883cd072e080c0d78d6f07fa08d2130c0fd1b3209846d6876500ae35fc3328005068e362416682b50d1a03f46cc80571afe08f46548cab06ea0ddc1a4862711123694488803f0771098600283471b120ad434682cd01fa366402b8d7f195232ac1ba83770c4e369401f84af02c609cc6af400584c2362407e8d9900ae35fc1aa8d9d06ba36b41ad8d5f059a364c11e800508561f2c33882731b4e0a7432d825710b2218449588e310e2220c45b880b0f161e4c6d286450ec6151c200834f0826002c245880d0e1a0bdc6c6427384d632ac139400584c2362407e8d9900ae35fc1aa8d9d000a0ad46b783f9059d09ce34687c507f61892002c0571afe36a433080fd1b320d746d6835b1abe0b346c9823d1b4e0a743a28273124e217444388ff04ae00ac002803f069e369431584030cee154c840869e84e7364c6d48da70e8a015c6bf829d04c2362407e8d9906ba36b41358da310ea21fc48786cf067636341f183091b561d843e286c30d021c6c138c7cf0ffd098607e8d9900ae35fc1ae8dad059a364c11e8287068a369c32d8683062e09c4493886510ce2424495892d10b2221412b8005007e10ac1a78da51b5218bc130874504e50d1607e8d9900ae35fc1ae8dad0cd6364c143835b1abe0b3411e87c520d2202c3b18da50cce00fc12b885912562194441881284a303f46cc80571afe09441f183451b120d1c1ae8dad0aa31f141dd43479b26015c6bf828701fa3664166823d037e21644958865110609bc0048346868b09dc166825107c6364c1358da307ca36746b788110aa2369c07e8d9900ae35fc11e82cf207a0d140df8d5f124e21640b1887510fe24ac19e88830e820d346d5862f06120b446c6455181fa366402b8d7f056a1542408c26b1b46364c6b783e51b3a0f8c16680fd1b32015c6bf8285053a369c2a8c2cf207a357c01d8163095f1a3407e8d9900ae35fc11e8ca919560dd41bb83470c4e22246d289110cce0ee642f825a859f03f46cc80571afe0d6c1d381c51abd09461668d9301fa366402b8d7f047a0b3c6aa82511b120c541838dab1b1a1b241688873125a21f419c833f050a0a7439c84ae84a30a1c19c887f124e094418b42cf9b26015c6bf823d059e3624143805f067241c413742cf859e0ee46ce8d9304d603f46cc80571afe08f46558551124e21741a2835b06ba357c6d687c510163694333803f04ae0a746d382830c49202e33b85530f25189615a866b074e1adc3c9878b06ee07143a9901d0ed61f9c4004551859a364c02b8d7f10ea21fc2a88339067e3634142829d0e720c24257cda71f9a1a341fa4345859a364c07e8d9900ae35fc11e885d110e06fc14e8da70d1a0d140df828501fa366402b8d7f0cd61adc3ac8da90cc220421dccd9301fa366402b8d7f06aa0a6419c8817037d0d166d686650eca096c002834c859f364c02b8d7f07720b3c43f892710ba06fc14c8344859f0ee41668d9300ae35fc19c833f050a0a1c14e87391b12369c34686b70ca619a43368fcd1b4a0c2401f82cf1b190ee607e8d9900ae35fc1aa834587f63672166cd9300ae35fc1dc82991b3a0fec1358da301fa36641d48d8d059a0c246d58307068a056c6c980571afe35341758d5502520ee414c8d9d095e36a436186611f9a189419f887d0e1324b448386eb0d831ed41dd462580ae35fc13582cd1b4603f46cc83a91b1a0c1c1a2815b1b2635341758d5502520ee414282991b3a0a746d384af06120f141e38da90d1a35346548cab06ea0ddc3138da5096e125c4ec86251435189e33684550d7518963f385d5043d12be6d180fd1b320ea46c6824919561b4417b8fd706ea087c4ea83c507f627b21dccd9304d6368c07e8d990752363416683071aaa0d146a6812900ae35fc01b82eb02b608f41dc8257037e198432d83551b52369c6ce82f7056a))) (q (q (ReplayFast.packedGroup 6 0x9a612282688847100c2114429880610a23b9c5430ee53f5e1248fd682df15140b74265848a0992133c24504cd187e302861e8abb14fc2ae45578a7e155a2adc53f0ab512262038488884b100c21244278806109a269c60709a510fe202843e85b7092416d44d58c0e1352268c60709a1135e30384d689b3181c26c47e78c121f9a6bfc0571afd366607e8d98843b182c10e42178c16085a10cc60b0431086e305821a9b471694862479b8f36368a812c24920493f4e3058fd28237046c014511b83560f6c10fc60b043d10d621a858e8183166c2fe81b91f9a030288cc48109711f0e3e184b6a22f18fc35b441b8a7e1e1c20d51158d121aea889c6070866163a888c89710a1441e0ed81df030a42ba441c60b110543c62a48d268e371de438d50c58c0a17c428c861ea0ff068c7fc48b3a0fe22ca654c5ed195521163bc8844925324e4463c8ef118d1c6e29c85ed0e3523b646c893891ab07940fd48558f4e17b43dd43cd8bfa0f3238dc7bb02fa1c6a086c5fd10a9041e083810d005121162f690e28c2717f43094767995206ca0ddc76703762112455c6030332081a427c5e702f232aa0ddc1bb220e2e545a08bb121e217f419983f1148a22ac46a885483771d9c8838b95037615ec2c885a70b522ebc3d68609168217f42f08bb10666184c47688ef115224741f683c30fce2e64806871109fa1d3a0ddcb95220e1d9c0dd88458fd62eba0ddcb41037617842fe8b9312522ec486283f113e2228445188a9127e24cc477884f108a23b4655860f0c2605c45cc85652212202c582492986662ec23b3d107172a2d043b38b9312522ee2875c1711b1924a687887ab078e2ec45228333102615cc2b190f317111d9e3b389290b4e2eba494cb95168206ec494493d82e2076a494cb95172607a43b39107168224a45dc86010f560f1c5d78bb10c0a17cc19983f1102622842b9893f069224f458287d5044a1c5430f850d174924a65d78bb90d7a1eac1e388130ae60d24582822521d51d9e5ca860d0ece2d0245fc929117d152e29c817919563fd42a5510f8e220c6a886d0ef07cd442e4788cab109b22b44265107972a1fa48835109833e088405181d8a20f2d043fa8767975e2e4c5dc87ab078e1d9c2b181bb102525ae49f8601127a1f4a3b3c1e90bc217f43d583c70c26239447388ed127e24cc4778895127a211445483af07621f4c3ea8cab03fa437c12181630ece1b244b551058bc21eac881c1e90796221644291018aca3f762b18fdca1ff035c6e850fd8442067c305811302be085c045809703e23ff287ac19f0442182c1ef90f4a1f7182c1f08218a1f303bc01450f78a72152a87ac113043943ce0bb90c907e143c61ca8a44a1df0d3445150ed922a1d3a875cb4117620ccc8068ebea1d310bc22750b78bd642da873c22f2009104e2f38412a1cb05f40fd50e382fa104a40ac00f11c62052870c5e103ca4076301901ca1bf0e3c1f550dd833206da2acc53f0bee156286dc3c907d543664738933108a07f286bc1a31fed43560d1858ea1a7068c0ec40fb8b52028c0b0815f017603ec026804908de162c0ec50d1822e3f9a46cc8ef11b120d64568834919324fc46441bb871e2e220d9c1bb0aca06ca867c5b90b6207ea866c51b096d432e1af81faa19306dc6c4c8411149246629f8d8884c314fc13045559236246220dc41b0aa9431e0f181faa18b0cc41f888a911de23b430a8fd12102136c28184ed09f22eac5cc8bb1174a2e7c2fb84150df63f92850c5972141430e18383888a1f23b447788a907e1118e2878462a18305e40fd43498c060d221a3c3c503320fac1a3880aa17f203445150bd8bda05dc84b8b87036d42ee1e58fdd8c023f72409c601102542e60f49096a16f035c0fc50b58902175a1c1c72510090e061c0858d070542ce42588ef12713f767ee8206910f068c2d181da87df0d1c1f74345868a0fb22dec5c50b7a221a858c0a31fed42be04b808b005142b63d486cea11f0e8484748979266225a3cfc79b0f3e19422acc5a30ab142ae45688aaa1532514466c91b11993f3e7e790a78b6e07f2852c07b0371428e19b83f0a14305e40db509f81ae375284ec3650369183e2cc84fd0c1d426e05e8028a133145c26b509782ee07ea215c07b03690b360f287a7079607ec166842aa11f076c0ef80432111422e0fd82cd1279422630583d1210a018410e50858c160f44444826b03e200a2840c59909fe184242ac5e110a941f6089823aa0b71c4418f48ff914222a449f88ef109e23b447f8206a09b14fc844501d90aa0664478820710af22b442b4ffb8be2148430f4fef8bc2166c42a8fe1836e3f36474884192522102498c93312621ef26d5c8a1115224fc477884f11da081c2d9861286930d241034345868a24f2490c9271241223e447884e9b4b1ec43d786509b47150c3d787729b2714fc2fa85589b1b14fc2ac4d89882a15526aac53f0aa9353647788ec995707a40fd4ca983f62e1e1a6883e93db07940cc82d1040d277e7f081b693b3066440549d587860fb2059c1a9086e163a058c0b1002202ca4b7c84f127e243e45083ec91ff159430948d787ba0c5a46ac8ad11e122de39587310ca122760bc84138a72104a448c7a90f7522163008884911f24fc472442b8c0210aa444c60b07a2221e0d58218910b184c472893f0857) (ReplayFast.packedGroup 6 0x48ae089821c944718042ff8a22a4530f5410e48ab83ca22aa912c6e32449489e06b85eb03f948963d487bca3c7048410d517d8912175a106d1e30419237646e89388d9f1b3c2a650ad8b2e17943bc90ad22f9488e02792218cf242424efc19913be22aa060c07b0181487e2d8861288b3119c22c858ea43b1a2c344858ea437486452bc5930b2e165452b521994ca166c63f52178cf21e3a903d2070c213f8633a82ff21213f267f08fc8a42b102c87b48ed91da0be282fd05f10f9484e0f485ed03f936be6d78d510266386a908c5030c2923562f088d4a1af029c1d190d6a41f206c376520d83d207f2905d0410481482642090a0a40f25ac472520580f206ca0c9c5f90df612ca0c6c193002a0632483c4f901ae241a901c0790ecd48061a68ca8a3cb179c8f28fd0a3ff148c0ad51fd908a2e228fdc8db108547e63f98bb8801f035c068840f1172003a8fbc04b01e947d60628028a3e70c1c10f51f1890247be09084d891f323e4039800ea3db1e9c38d51eb995247a67f8810ca3cf05e42f3810d23cb239c1a688d4869f0d3c08651e3a2d2131a8f0c4070bad477e03e813ea3bb23c441a813ea3b7176c30851d98ef222422c6c58d043d475e1408028910b07bc1e587ab110947560259090a3a709dc16146b18d561ac432851d184f20b02365c6cb0ca146260819189098904ee081813aa39f040c102518783de461a397c8b910c51ca639787290ca147363398426a397079410351c9887e163a8e3c843203223248c7d18f040911462a48450a38b15cc3e847018cd61c048e1c63f0f15226e1d7889b1275470646a91bf9fe2184a8decd4d0c2546ee3b5878aa37302ec07a51b78346077a8dac43309a141fe05383a320fd44e6473834d101a44e28d9c5b5093946c649c91af9a9a18528d6c47b11b546ae0268424900f201c48251a98b1a076a8d3c5d3097119de33b8428a34b040c10451a3885e43ca8a0c5db0b2613c420591408223044401451a1843e046608c811d0051451e07f90278a1212048a34fe58a123f92318c631204d467e13c806ea33b02840eb519b8142077a8ccc60b0b1215fc3f382110bad465e0928238a32b19ec81f5193919a23aa8c8c19f03bd463e2b884c2a31b137c879518b8b02175a8c4c5b70409461e1e588aaa30b130485487d0a3073fcc164517f835645fa8c0c8bf089945fe1ed8218a2fb17940bd87790a9945ee0d587a107be0e128bcc40902e2155a8bbc0cf097545d63d083df0fcd45ce24e9171918a21228b7c061015545b6055916b803a06228b4c8cd10a5459e2db849aa2cb012407a5163890619428b0c3db2245457e2d68483096545762da87d0a2b716e43e951598ca21c7e243871f09a1455e02180aaa2ab00840c451538dbe1d32875c77521d5133636984cd0911454624284b4a29f011c2124dab835a36aa8a6c11709a91f0e48c84150f85452e08b815ea29306640f28204a28f1c9c26a51458bc2184c0f288e5203208128a1c5d50fcd450687b86a5123b239c308481d89821d2c40e891ca27f0694014513d8f4e1f4a89dc5d309b144e686787baa26f03340144935926a1eea89ac677084d44ce6cc83551afd1e4e24084d08f1b1e4c31b878c902f3f1440b8340a26316dc261512f8cb63f12896c1a502dd237e1e1821e902b205446f512b8cda109a894c5ed1121449e0a480991221449613b8320a24709dc1c451218dae0b6a88ec053220f19ec84850f388f61302871c34d120542662f0911ca1133554842c051084d203e40780dea103044c0ad503d878640a613b8380a0471c54260480f901e20aa7ffc1711b253fce02180470aad3fbe0d680670b1d3f7e36f87bc9b57069c0144d838932130446488c093db1004811493f8b46441a499c39121e524b62f390e2925706ac842492783564222166c5ed059917f62fe8fee923717f46d549138c0627b244ec5e7113923fe2fe88fe9223182c7ff49078bfa3fca312c5db0c49240e2f6909691ef0f2c7ef48f38c0e4262477c5fd2101095e33382568167182c05948098caa2022456c3f92079185e1488d8288ef0a5c23b434b847a40a2104c603041109be11f826e85a717f430b424384860d2a120c24105a50b5612082d4881f100420744118802104212ac23d04a9096e11e825a898717fc261454d8a7215322a7c5390a9d18562fe86148fa718043e9420d8c060832102c6030409082e301820a8fab18043ea47d18c021f423ecc6010fb113262ff84c8898f17fc26344c18bfe1302262c5ff0989096611e825884a708f4129489b915a226a46ec8ef11b9212e477884a901f249c4074837924e20da410c927104122c649688b090b724b442d48e3925a241a462c91b118920ce48d8832903324cc40c48c39266230a446c9331119236e49f88da912b24fc44a489f913e244a470c89f120522e644f88b89047238c41148939222224a41cc911107118c64958630900f24ac403463191e618c246fc8f70c6116ee46f85ba91bb23842dd48db91b616ea40cc8dd0b75003e40c800e901f203c00750bb8f5607bc85d511f8d0609d611f82748c1f17f430750698cd641a2103c603040d44762cd86118bfa184248cc5a10bea2462884c19f04311f5e30087d6883717dc20d4ffb8c0a3fea862c5a9221109ae305826aa0ef00f483b5033849640ca7f1c24b1fc5)) (q (ReplayFast.packedGroup 6 0x18d48485311880a15042c74f838c1214fc2fb87ad01793e0607380ed0051043e0878281207d3cce7998f8105da0b7c7b24f819f120b9c7a84f7f9efe37ec7c084950eb23e0a987ce010a9236e27b9cdf909263dca7a6cf4d05de0b847af4f4d9f060ba47a6530d8c6a18f435d416f833a05ba8d4c57b235116062c0854320120e1a3abc15d0eae0c7a81fc43700dd287623a846f0cda40fa370c4fb09ee138450e40898a72178c40c4087810e0004044440d89e61b842068498a617068c05083a303bd4c261ee87a103460e8c89153078b4a143430f4b038dc61ba4581530583560f6c10e52a38a2a187c2bc857d09a6174c10b52158bc64852324c643048e09243248737063530fe2f49224987b30f461f528185424a8a257c1e5095d43ee0cf928084af06ac87d423d847a095a96cc59f25b1106e2d0841aa52f0e840d19296a4bb1c5492e87d4a3cb05f48f252f3875e226444b835312824bca981c96f041118b629f862ca603139497fc42f09814bf680c86030f52202c0f7856b11b513362eb80c70999115e0338457087d360e23d8d82a5f721142dc871aa5f311ec94c46cf8ef21b3a97bc59f0bde355297ac407080a145408b84d2a5c7100c20286410c721694293846d08de029435b52e18806192c31c85a30f163552722c595133d362e71e8e6f06aa39126bbc52925c5185e6bb92e10c2e3bd414d8d8aa487490c7fb52f383de4bc61e592ef8fa64bb62b982068327148c0c952eba5d23d641768f4aa5d30b7c1738f76a5cf18242a0840521ab1e8486a51a587964692972c5090327100c2038192a5c7100c20280a30b5211ba706c403080e17e437d84ba9bd737e470682e31bd54b866bb8d951e120a2c79d52df8bb643648ed52dda1323fc485c52db83560e22716ce2d06ba389296cc5ef0aad227606a80d716011efe2cb889c8f731ee42d887be911f18544478208a0f70134339907aa5af13d460e51d1811a4742391c7230e42194296ac277070d4b4e38a8c2a88ef1b74328423f847e11da968c06501514b3e12482db0c8e00a2966c66f0096099a677c50f1fa133666678cef05da3362965c0590102208443a520b8cde0af40228266a3af06ec54e4b97892e2e5a2e4c68d07eb1d641fa45c78b92171c39086dca0d70b5c8eb4d09a0d6090a67ac76502c6090a653c6c70481328e364920a994332846848ca7051633e2650cca3050e0a446504ca399460a6c67a52c98d861bb2963c04301594b1602c8082a587049c02c8080a583028495fc27705812d6e2cc8c1a95fb177c4424af98bb6221257bc6090c162bdc304860b15fa2be41e58b5a95fb182430583c5078e2bf295ec33b10fe416482351038bda1ea488152af80b64aba05cc0b904814aee02d8274a57318243028802a56f216483c9046a56b1b2412052b38e821a0434f4b4b80be4aba57bcb4b15ee0f245aa52b180be09d2957c68504e94ab602f911e83f307942f081f896d313b42818b68a3b7164c8ed52aba1b21852954c6050c1608e2953c69f254b2384437507580c2048a82fd05f06713eee83a82409e533ca41b18fbaa5470a741518d90a54300c47e252458d02196c922929f806e3f1294ec6c9067a417e82f82408c43188431486eca53722e4412523387aa48ca2fec177072617f27fdc5a7045e3fea94cc42f09ca130a94bc5a70462076a919c2272465499e2cc8c50988b01040a19266987f311461f84e518b130f627b84eb09fa30f2622c4df09e231120dec063037a4a1294ac41f09654a4e232866d008e10a209dc4e302754a462cc84e50c214a3e0b380c30051497e2cc925ea51b1664169528b83560f44113821ca4e717846c2c8710c25109e023866d08ca109a6bcceeb1d861d1477448eb8aaa23aa6bbcd79053a0a4c1548d769af335e4151828d1b0935e69398d78a513110420752879ae23a741458e88a01b40345d85285808602ba941c83511e14a0611182188283035c0a0527f809640c293ecaaf01aa280293dc35713f949e67b38f6f07523d2a496c1e9125924761a6891c9e673bfc79982e31e1949de81286d71fae175a93ac09b012200a2939c2971dd949c68f490b89ccb3b2c1aa8e829cbb39747328f6b05be3c62732c2e305ce3c0272ecf551e920bb477c4e3d9cba399478e83651c7939961b183611cc939767ca8e5d06ce3c3a937c67504c90806024819083ef07dc2d98200a4db11b415f846ea4d7177430852698bba13dc3085267817603da7e7c8e711860d342f08fcea4cb013c2ae5263809e014c2ab52618c76005c32681890f16363292fc5df0c2149762da84c0a4b708742e9858b09b14966338878aa4ab355492a8d8ca4af36346aa816924ab01440c452538a6a098429944d789ae13542c592518ba6087a130c5a104c1493e024804d0aad041e9208106a49b09e418c4107820e3ff6920821d043606a47fe524b8212043c0145249813202340144fe180963f82060c4ff0181491e2cd8612a48b1a7c4708862a45b089c91652078f56481a921c57d0b1611ca888d111075d49060f881a5043148fe2818aeea25b1de4312472f8e5e103a069c1f12259003e069800ea47b239c086523b83e2175a91cc4cb0a6548de02080f6a14f429c24e52358e2a1f5a89fc1a9227d408e279847b085e408a919c113043548c606b8db4a45f05f471c522d87aa) (q (ReplayFast.packedGroup 6 0x25ae4b588a08faf406442e87d50fae16e4976491b87922284454891b10ba353490fd21f0ad951560958614a8a719bc7e341ad835a31b29ddd22127764242a28c407080612ea84ec7a70f79388684e81b89b6736cc0998e20a89f1cd4a17525d8fae15bc92e443b890210ea98fc59b263d5136925815aa263232480c8103041608242b89130a897066410548658a062192a22c7a107ba4ff49d5486590ca0b4a356c6ad288951262be838aa88f0e341c254458d4e1942a21c2810631510624280cca3c315048f0543f8f42364c20f857d27fa3692a1ec1c3058d50ee28182d2983313b460c5439897612dc2408534a86f068c1d192d4a86b02449c154338bbe0be2866c6fb219950c637d851b096550be08b850b285b120426a542b87721ef2a14c7a90dca1ef2284c4810a1212e285ac6072169463e46490190b7216d48c754238842155a8c4d4232311509e45888fca31313b48c45425820650928a9c4810a0a4a4425c871122a550968c494238ae2131a948c4810a0a46d28dfc07b027d460627685dd0c22239480c88c91e8b11ec081918e882f105c2594f2d89ca46049484da79b4e3cb41458f4483f317848df81f8a137160c0d0909aa843487435b51c18bc24702a0fc1790a99507606781f6a7f7139c260515f819e4fea355c5f90a3a029448c84150f0a11c4355915f0d61506e6c6855d0b42414aa0cc0ff2249505e40993f9a7f20faaa0ac04f0321504e19683eca8230bc4760540f89fa0b4aa06c67b0851502e1878760a0e341c4137489f913e21baa04c557226a36328c6c42f251a2394464918ca80f46f44545405878a0f2455853b98bf203c438193b8a807013c818540190ca3f429ffc5a9030e10729fec24b048e0e2a9fdc15702c203fc26d84c2a7f3228c1a690ce91d723ac3a753f791fe0faa76dc7c51db54fd643882d2a7e707941a453f18eea41329f7c6b310054fb614892ae835b03fc7f6410f811e06b408753eba72a2ff29f4c78527554f9e33986711aa94f9644393e382e22352468c8d110ae08129f0c5ed0dd24f0c9efd0b30f794f7616e83bca7b71dd42ad53d981fe05729ebd1e92425310e62184fd09ca31aa621cc4909d6310a60dc4f118354f569258156a7a71b7c6f582e905de3d2a9b5c5e526d54f4649c8d4d0c1d40762ef901ca63f177c98f53cf80c200a29e6c0d727970fb49e4d0ef03f94f1e25491aaa78b148413953c38bd6036c0fe53c18baa0e0a9dfc1ef25e54ef629184b69117058c44543838f420f741c153bb883e15729dcc4810a1612e25dac6e317694ede85583eca76b0cdc1f650458be2147c30f488ba08a222a8d2c1ef23494ece19583eca76303540fe5315866e040c98a53af814a05829b7d24f01ed1ede24c936f0f6d107620e8ff3249e498c02a496f92de081a9d6c6e30bda035c27d81fd2367212442688c5127646ca8d1c4dd23454eae45b9370a75309dc3d083dd071145c623d849ba2e2126a9d3c38d02e2221a5eac73517a94e9619b810326054e8e283861ea743149c1395261804a49829cfc41f25ed4e760ef81db07124e6e14092c6a303460447453998bbe184a9cbc72526e14e5639a9370a7270f8c1dd50958aae42546c65391a16607f28e3c10308f6471c0fe538f899e163a9c6c5eb01ae0cdc0fe90ef07e14e2e19983f0a713035c8b99226a70f0c1c181537788f64dda21bc1a1086d10d63d184348867181c21985430f3a163a9c2c67308454e0e0d183a303b94e062f48890a6ff09dc16243ef87de08229bec6db09114dee27188cea2d3040c23d85e90c0607bc1e287a9041245a4428856b103142fe1e290bea6f31024225537789c6130a826c59f20994dd62d284330a1a11ba383c4050e0d4dce418813ea6e31e841ee87e6a2d3180c23d810309c645a41028567103221429b7c4090eea4bda9b6c51504e54dae0bd86cea6d319a435a438387061f9a9b3c7871b194d968378410a6c7029423a536188f6232446d856721e54d0631d864d0f15470e23e929c9f5b18cc8e1489b913622427d1cf3126823eb2794cf291f454d7e13b935d87120e043ce9008a32b014c8ca535b809e09a28a5c4690d791446288914aa6b3013c0885357a0a64bda9aac59f209a44d496c462d8dce0cbc06c8dfe886f10dc3165353a04a175a9a8c6d105b54d3e2bd857d070d4d361658343076544ae22f912aa69719d413447058cd21ad431e8704976b1ba45da53498af615f41c24095886e0254239534784f20b12182c63506094cde99b9258a68b1dac3d9863523754d0e9a18ed08f1318d4322878896ab1ea43d38b54a68738d40d88d72a6830a647c3533f84ee4cf61c08389034e40227d8cf771f5a1d047d845778aee175a99dc27706314ce633886730ab94cde31b86450e094cd627d8ee0a667137c93541118cea4242085c10b02214cc633c8268887710ec26c510f84ee443a997c5170e4e4532996c607086618b2995c67b23a94ca61dc8890897b15ec25e506b864241ac18f5327840a03fc26c532580ca02b2991c6790f1514de39a87e70ba2135426c84330a6d4c862eb86d30e6a122298fd0dd263b3f3492352259fe6076285fc5e9244a42fc1f6516988f6040c102916909854c6e1e483490b72204a8d9c7bd0b6246ca98cd009071510e63d1843920054c5e37187b8a62b0f14981531385b6) (ReplayFast.packedGroup 6 0x4f2a91c17921ed234e46988c9234554860898107249e3fcc0ab492992521ef2a0fc5e7283d24d634a85b9126936260bb83911b1207dc423834d1082228c0d9813907e1362609b813510630fc46c481b28277035c7a288310275547e2fb85d6a16742cc42a54fd8bda0f240f2949d29fa12bca8c812906ca0b44104551d90860d3442e88e72a371f4c2b186128737066c1cd551983ca0f240fe8843203221748e585732279545e9c882f8a97b42cc0ff50af833e088444194bd215d04f609e861493ab03fc09489d5043d545639a942ca38f079406b84e3238d4f8e473834d27c553ae05081dca8035004a7546cf8bca1654367501d83de4072a89c5d30b8a147420c80ef0969538e0cf94e2a84319bca1055118cf24d6aa3ec58f08ba077a125c24b048e0e02779c65928f9369ea888ef3052e369aa88c24d0546369aa87c5f5082a12caa86c3e102421f9c2e885d509b2162c10f439b86b20e6aa85c0a71fed542608c830b248114ce29989190a69541e1aa8f9e9f771b1ca7980b71f75517ea2f8c128933126439d844aa73b068c9ce550596162cec3bc8b2eaa0737240938d68a1ab182486a4ef785d23bda22dcc39185e1de45e2406788b6019c21f5501848e092418e54ff992e2f943bc8c84a137067484d53218c121f7499054fd879207943d3881329f715cc1a454f98b4e08bc98554f7885e13a4081820ca1cb068c0ee83890116028ca4450578bce43921cdc39b20ae090aa7ac02f0cae111c2a48411284e1a8295dc031257641947e254f38cc20bc494f50a78bda035c84e89391096231c85353a391922174879856f0fa149ae2f893a287730ee493552f38f5607bc1e592f2a9e305dc8f554ef8bda454a1a7c177069d53b63d481e0a80f501c1f651bd8ac646f2a75c3c707d553a61f18382a9cf09dc18e54e5824250b6283942ca9c708942d3948329620862a70c2cb0605537e1c7938a91371ea444d515ba936239248dc8a1123623fc42e856322b5440688092f111c94fd61c8859b27e916362c687e6a9bb0f243eb890e8df31be43284f2d8b3210bc79654db9fe65022a6cc5ef1fe64d52a6bc1ab0b99535626f926b290a23922e6c21920fa087a23bc5410a86172c2e68476a9a719b421440b98d8e02e2a66c491088a103a9b2c66100764d94a6654d186b60d7c74742d58d8e0b52a67c6ff096d4d96430854926c953361b3834a88cb1194a5f54cb8a923b9296bd2d71411307660e84e9184d532600d801301594b2639e92c883ab075423580b088cf119c35e42438eca090aa63c65b04b15316437887904ea001c1204fb99f72187476c54c3835645742ea821ea9830f2448954bf8cda1aea852c59d21491c1e2d487070052024c23751e387aa478aa54c1150a2e52a2a5ec14b042f07c410b53ff824208ec98249318dc617b43d390231262232a7a2c8c9203207947a251718bd6413497b8171081245c40fb52a38a2a4a8a8a8c0a30b5217d420a82610a3a4ffc23781850e0e03a48a84b8185ce2e020b3c16703e923460d188d0a977176c2ee85e1159d234611688d0a9731de4496488f83ca223aa46c22920094a0ea43813da50604f2a45d48b291952de83c906d257618ac121529b8cb2111c043929b081d52d67f88ca8a96724e46a691daa963077c0ed806100864a3aa57c5450a7e06423aec4b509760c543ae87e70ff952b63258019201206448d48384a453067c1119228a44b168c0c39224a957067c91654a9833e220c10b815f03e242ba48ec5e901ae247490954a78cb208fc20788b110cd52962b28571089d10762d0841ca94724ec3dd54a1851e411a36cc6d905b5527e47288f1112a42ac1d783eb0686511aa4ec7a7079207944b783ed0ae625aaa4dc8c910ba1312a4cc5ed069a203465493f11121525e421892f195244a49f8c17127e152567e883b92251524e02294918cde09a2a47cf031e460a4c778548d9cfa3a041538e889c7f38fc1af8f26a917522c14e82991d9d522e75f82a11d6d522612891c8a2a705dc4894fed9fda03fc19b9152a90f177427c8614a90b17fc2ee91aca8b3059c0c447918a7e150c3c851bf89fe46fa238c51b083212cc25a8759008211c28aec7a10fcd131626384c50ade4572951c115254608a42e085c509a6162c10b48d1874242c2264c4ed284a2394a2c88d08417082c10485710ae616dc2dc84c921521f62a41c19f044a0872a40c01500260bcc16d8645201127b632f849713d951fe0168655092e51f6223840ea8f707944b75479866e143c90845538ac6154aa3bc22d261551d611181a307423fdc04e8926a8e71784309547181f23752a37c0f9213d4c9e0bc8912887707bc1e28208832b06542c59326823f047c21d546d871e0f9a880c1ef0f564404169542591924064a1251df8662477a468c61505a616bc468546b8bbe1852a34c8e7101a519e2ef9428868f0e441a352a384524a8a90ac595242927b601c89eca8cb120c36e54638bbe4ca49cc54618bbe50aa978c1ef10ba40643d592f0a8bf1de4602545d87921c543eb5153827a033c8a948d18aca2342a2cc5b30c29234608188d10989462608184ed28b218541e188e50fce4064464871123114ede9db88f0a26313b4898528d89fe4a32a2dc38f07e15166276861522622392a2bc75f0eb212da899c6ff0a3612e26ced1331b39))))) (q (q (q (ReplayFast.packedGroup 6 0x2a643718619266a270477084e121a22a6a7a0c9df17621fd41de49df97321fec5d889df0ff22eda4efcf41153a1fec4ef86e30ff2368c385909320da5232849c0f91e8b427c4f84f419b462e7a581c5c51111277e54e89df14892c063718f4093bf47e43fc89df160a2edc4f881e527422eac2cb91fc93bf1fe46d189df113b049407c8b07113a2c043fd870b160637524efc1250ff2368c0f290931742277c0b8818d216e17bc1398843260e136c7a28ba6a12707940cc8da3024a03e430085ed0f4e2e7c06b9227238e32bc421884d11b61fec80c893b08f208143de80ff0dc63f9c5d1506d8b8a48ca467c071119d406e1c8817b21b910ae2ce842a9e830494a3742cf804e00640c49354840f079446a82cf040d3cf62a2923a9e733fc49134ef39e863bc41ae8f3c959f17945674d919d3a0a8473c4d879b22361c1438d7c9d6718fc3d1900907093abe021916c9d5702ec7e14e918796454a73dc22d233538a6050823899eb0f4c1c44b8b9e820a7479c4acf8b2a1532523c51d097128f6021818e93bf03e45d08a9f148e2e2c4f9817724612496011802703ea478248fc1e510890dde31f86ba86eb0dd41bb9488916b50949b948b1a0ba209693290308f17089c12b47838bce4c9a3bec5eb238d1b9e0f2819921791a860f289de8397139c97f4085895244aa005c08500160ba4171954105ba39f475d932b1b91021600582e32a8239f4042800b05c6072c75f44118c5606420e5c00b05d21b7ca9a82dd2a8d0216204800b05d20b8caa082dd010a110422384430396104473e86a104c640c40228d468d430ae46b441cb9cfa013c9118dc91ad23af40a880f901ea12ac00d8021015606440e58d548c57168c6aa441180160b8c7159541001610441718e7c895b0d945ed4411810a110c223865f00160ba417186df2a7e3b142a48dc91ad23af475b826302a20d9414282af124a3a4c245868320ee22d4837892312021e0c372869c810b002c17482e32a82021473e82631b910df614b82aa810b002caa0808500660a1432f82e905c639f46b482af08223a4c34192a52035021600582e905c6550416e84ad0c561a0c73e8dc91d26012c15682af24423adc6b48ec5010a0d941ac8e2b1d6a05a41be81910312168c0ef44ad850a197c00582e905c6550416e84ad1cfa3724208804b1ad2488476294f50d422b3c71544ad850a12b432f800b20361b9c47e89011162208c207848b050a002c17195411cfa3a4c3c582af024a4b146b446e7850a197c35044ad8cbe219ca9d886e88230b7473e8dc91c3601148dc42ab8d06111c019865f294e08fc37392a6810b197c01982ab010a103c37486e70efa247c3514085916a41bc49189010efa1b94351400b80163aa47798eab0cbe1044aa08e7b0dbe0b74a9f84ad05720aec6b395371d4a3abc0429535104a5512256ceb30cbe1104818826304ca013c0228dc70cde38a46b384971d5e15243b888af20f241b42568eb3147a0a5c748836d19e928f65a189191689002e77984112a8239ec36f82dd071a002ca9f8eb32062099402780450cde38a46b392431d5e0d9415581b11479209647e8e2900962092005d5411cf63bcc755865f0822110414286df05ba54dc75295350096488475991d50cde3abc3a286a311fa22c43b88e290016359c05280a7124a24640c64771807a1dc2779d5411c3239ea753c163296d386602982dd220d2b3e47e88259162002a256c35f1d4e0db411f8e908823550473d86df05ba54dca9a804b20620b74aa08e7b0dbe54dca9a804b1d4a4884759865d1c32359c14284ad1f8e19bc33d8eaf1d56111c3a28acf001700cc22384111de6151c24581910042002a256c2dd2a8239ec36f95372a6a012c70c8d671c5202147559053281a12b49dd4085805e0a1416e95411cf61b7ca9b953500963a949108eb30cba424c83788b912022094aa28ea9036202142238eaf2a8f19bc8ea5545850a0ab415d8e911d5e1a0c22387450d3d424e01782dd2a8239ec36f95372a6a012c9108eb30cba1dc422390931d5d3866aa08e7b0dbe0b74022920b1d5e1954a9b8ea52a6a1d14aa18285055e3a44341869d11f641e49588e192373050c8dc554385ba0114818554185da0b9c7524cf599ea3a9a042c085010e016409291b91c3154fe16e867923aa54f6a9b9534aa7722c4470840f0dce1a7a952d2a50d41296e83c823e8f9b125c2a48a5a8f1754e44928ea50f160b743e683be959f509c351478b9b920b9473e867505ba2b3c3e5878b0c8a1c32567c2dd0cea3f1c71581111d8a49940298ebb0a92289406a80d9159d54e616e80f8924b0b74a9b80f92a691d962a4803d02c61d941af8924aa6f54dc17782e91d4954de75882e11d8154d66e48dd505c6371aa44c281291154ce114952aaa63046448851359b1a155c9c1907f008e44d2a97c2212a551f5e1e487d6a55717840f480d52555527e42b894910a6233408184c58e2a13122b6c94110a21eac2b6880a91f307a4a4f407780ee23e2a0ec1712839234e4699214a4cb014c932552d84ae17548ba552b82264c12a94c5e702f20f14489515f87421e841c4490f87924bc448748cf885e11ec8af88ceaa4f10bc27484c6a2b7456c8ed413d819e04f26a0c73f0e8a3502867c1e512de0fb42b988a1114621741a690cf0fa554962f080d50656) (ReplayFast.packedGroup 6 0x1f24492819f07c211344cb84b50a6a11fe110922a889b13ac8ed88e9117e239c46185db0b3210bc23d840b09324632080c07700ea266c08089a9134a26b44cf84eb07ff422c4be41019352266c2018407134a26544d684eb24be1ea42ef88e7101a30fc3de9429132e1b7c4b985f528a212cc078853480ef01d44c6899b00ee26a48908100859f100c00c8027059d04064ca84e70fd60402167c18925b104064af8955132a0064013801f135a1e84080818b133e54a40bc896721da54cc4a880ab00f6186c6af41018b3e5264876885113b2259a06dc7a90bfe11ec46e407780ea26a432380750c821cdc4c6899b132a257c4d984e703d20f1c8cd8715128a2334811899700ee259c1ed8fb880ef466c4a38353078e461c9d289551ff6254203ac99b00ea265403b895e8113265c4a889ad22d2259a03bc07701121fd42019233132d022603b8089035e122c16780da811317ac26e847b0fde1fd44da81e9085e17fc4aa822f220e39144cf8539081602242dd88bd11962314467844c81b717ac7228955133e102c2a540778fde064c06d8019004603dc0f4842f0bfe100c1ff801f1296265c4a889b308f613742f580d7244e471c3d5884312ce32bc46488db26c20894261853b0a7a32f465c87190e2e02ac4aa81010cbe01dc64e40db832607a436f80db09b6265c4a8847b0bd64e2206dc6df032607a4323863908fe1c343da84c5132e11ec26e85eb2786036c8b9447f832607a437e89b50032008c07b899712a217ac23d85ff09d2489c06b88431976236a0c9c4030032101c011851e80eb26544c6899b134a166403a847b0bba4ccc47288c925f2468c07f871112be07a423f89b3032638fc4b3447fa666239442e87ab078e1f4c2b494d48327221497e89b30fd226b203ac997133626940c984e50b321ce42ff83ff12be07a42f082d311ce0d344068cab03fa00d40678e0d12a20354068894b135a25cc3d487bb0f7a1bfc32e94510bea267c29c854902ea2064796847f00ea201c37641938806265c0c99233877a48c629180f1299d487e2fa92e0a3fb150420285a321a942662618711213147ee2a084050b5243528fcc2292789436696c922325ed426607f8e3f87be530a28fc5f10a3e12cc25a86ff01e938f60f485e12132035486c4d8b9b1638f41ac835d1c7d47864729332a3af3c3c7b382df1ea546e61ea90faa36b51ec428832d069a225c40683b120ab1ea42f6921319521ef401a80b701be41546534caf824a17fc245847b0bd6489c06b80f7108632bc46d49b58f561ea44da519b878e45b28bbc4df290a2394a35516d8f561c543ea5153872a4e2a89cc59726d544862d392e6a20f17bc9704d8b9c7a362c1ab835b1e4d0af615e9492a1ff089ca9550ed8c1606ac98850d7967a319c3be8c7aa1a3178496e50cf8bee355285ec7a1100542de32b84470ee1429e08681772271427e3b69033267a009c7ec509385e64c4a845c5df296647627f6c5032555384e4219226977704a46a348f3822648cc18c832103e6448208ac11511e52ed62758bb18e2a456a5d2c59b07d6228445288a910ba21046a6921f036d2e864a288cd23452e66420842a953f1c4407f942c913b1c5487644c5976e131444e483182ee20c244ec7eb177113165db8ba10ff22e5454f87f9172a2e842f987f5153a2ec45c48177113a2c14a9989f11b12428c45088a3114a229c464885d069a2104419855503ee06cc06b807b024e2e7c5cc8fed098a2e925d9c121204d2e865d08a4497470a247ba4ba197462a740f287f903762e545d083c90b4e17cc5c487f5176225b419b8ba529ba4c0c867871101fe05c40be8feb285a4e0ca6d8baa974f1eac9df4ba3953a1fe40dd8b0507460f6c125897329c52e864f887f929f2475a5cec7ab13bd2e6e1ef81ab278217325c8c6df22ed2c1e79c94869603035ca438ff103ed2a66198945a93eb0e848db49f380a244aa4e0c34d27c925c63098565101525b62778e12916b2a64957489d83320f249f9461982424c1209dc85d11921c54277925c81f718645cc83b7153a368c07d80f90ff21fec385813b113a2e7c06b8dd50fe62ed45dd489d8fe627d209dc0fb13e2368c07d80f90ff21fec385813b113a22d44e0897112da51d24e0c5eb01ae11ec6578dd513821b8c5db49c18c022ecc5c887a703d247ec90948b59b461fe444e819f0ff61c2c45a80d71baa270498385c507ee08624e0cba30dc62e9a45ac7fb1b462e745838b9a8277368c07d80f90ff61fe42d381e50742068c86b929703be2d040b88071027627cc2869307138216fc2e085d90f4e444c8da87950e22422c3e8413b916a2e74271813a916b040c38a833509de22d24f9c70b17362c045d149c1976627cc4e08ba096032c045d34e138792082a583cda30ff21ce4385850d260e17145cf80d709f6384c37191e3160d237646e8c3e81f7368c29380faa0db0cdc85183ed071a0f0ca71420b8e2a527c081820a9e8b1b8c27d90a68c3318645cc4f418e6a54b24efc3450fa918667a08da313be186480280f9173e2a744f88b9501ae0cdc6e44a9f87222e2254cd065254118667a085f30c322eda4e0c4fb21fd18664e087391b4617cc385861901f22e7c3718f448c33368c5cf86190e72368c2f9870b0b821b8c77084e121a22e924e0c7391b4617cc38585c1153e)) (q (ReplayFast.packedGroup 6 0x44c090830f204a266c1fd84190fe21fdc1cc82ab0d7611c45a080d913d22a545a98b7716ce13e495540d996822d5406c89e1137e278c0f493e081b32d0406c86e888e316f423846e995162d345af8b63072f13b495540d989160364374947085572d041cb82aa8733191431a900904ca0c146c542ab9dd23bac1558ec2872f0fec5a083e3072e219c7498eb70d0a411c43588930731219e17682ef05563a240258dd285570bbc17688671cf2370c02680411ac60aac742486780a601140258dcf1b8a0aac6a3439780563a7c7608ed11dce1a14a50886710d6216c44994c7072e3a2c022934288332d0406282db0da218f431a811302420c3c35b84190e7735e439d873f0e823b9a39dcec10e763afa20cc9e516e62da420c499b87aa067c4cd857b135914be25d852e936b067c21386ba93370e840ed44278b5202740ec421b87aa0734305821b0b8a173c2ea9277064110665488b73148238f45a7434b883212ea0e6c1cd061e4c1217bc1ab26b9094e0898320839b0bdc17982f505ba109c1ea924104a60d2c0e6899b1d1907361f18287136a36d40e68e36936b0f54920835b06ce0d841fd8ec720663b521a5ce2b1cfa0d6c1b38eb520663b12129c2531d8638ac73e8ec10696216483c89eb07f63ada129c3e304a63bac7468e3706960a1c42f889307f60e64769425387c6266c14382531b6a073671a94f30e7e07324cdc68507c63a2c39f92bd051e0fec74042538d0a0a1c01d92b704a5109e1f18ea11d26389c4cd8dc51cf23a7c1a586c30e7e1984431885b103621f4376833b0916125c14e829b1d363a742138d6493370f54920899b1d2a40243b781ab135b0fec1c4499b87aa266c7139241136a3a8c1ae83591cf23a5c179804f135a500a4dac9b51cf20fec1aa8e96936b0bcc91149ad874a06224cfc64b2011266e1ea924113363a541ab83fb1d2d266e80490330c8a3a8c4448fd706ce0bcc73c49978c6e445a447c5e1111d265639a950c92fb30fc82a458d87c21cd4090950d0fb616324b9c4bb097214d42308ff8901f1cd40cf83e10242543410f85892275041605a8105101d252e0c88029034224fa49ec84320ad23762f090a6919f0e3449e447f833e11fa45ec3a51cf5201e277820a84130794104455f80163b022a5d2091149139e0518ff889bb16648d188c923c10ffe34d90e88327438c4734019930a266c32386410032064c1ff89a90a96259c3f689b30e6e1eac38a84dd134a13ac2af895109ce2554111895f1dc6178429a86150b522394876885d0f2a1f42273c4eb0fda26cc38a87ab1f962394464885d0fa215bc260895f0b5e139a2afc99b07fe26a426e89a509d600640c9854b12ce1fb44d987150abe25542cd82d311ca526c07f928a8abf00642a594ab12cd152e4af8193003213744d291050fda26ca26ec1930ff200621ffc0190fee064e00c899b12be152c4d481930ff626920c9c9ad0bda07a43d4840309ba255440383ff243e265c30a88e511ce52142af819287ff26b426e8955100e26b41ff899e89bb07a426e810d133e239c1a6870c900f13b427289511aee26522a5c9ad12be17b40f4899b100e152c883921f134a265c61f80db1272157c6a692688a97201c4af89ad0032266c4aa84dd0a96269226ec1e90f52100c2cd810d11ce064c4cb85f509b9152e201854a900f26b43d4899f100e25542cb936b12f9201e4cd89ad12be07a42f6899f0a72036c4cb8019117a26943d482311b4626547228806917b26b44cf87a90b26201e38d897c8e1b178486045bb84460f640d5915f0b4b54b418a821c89bb043426e88e68a974b6497b853d82e21dd429d44dd8bda100c203834d101a07f45c887bc832720341a685e103d21ea490994d50f7a125c1fe8ce480ef0f6487d407585764d6a00cc075131a266c03b899f003226942ed895f032626a4275861511ca239c42e834d2336213c4d991fb12a9064e0f48077133e100c0c9895109da4b7c06780d701aa265c4b9851b299d064e6bb8955011347a442740199336263403a8077133e13744aa853912be179c00c853d135100664af81e90032008c6bb87f5032625444d6899701121ea41128cae8a7b257c0f4873925c6254429e8225262a259a29ec73925c625444af81e90032008c6d1899701b632bc4d687ab0fd626ca26ec0750b4a266c4c68077133e13743fa89a912be213ca94884312ce217487687a1233626ca26ec98d00ea266c03b899f135a257c2f287a90a7217fc201840703d2213c421884d11b624ec23d89970be214647ef84b280ef01dc26e89a48a7717b428fcca9109a24ec44844dd859e17bc88390e70fd61fd44a889b31352113619b87ab078e1c544ef40778b4201dc4af81e9089a26b490f87a9132e45dc26f855f28d624744738951101a35dc61f89a8889b100c4af85e10bee155c0b88cab10860d3442e88e723fa26cc30987ab078e158c3e9407792aa0064013818900ed04061e38ba480ef168420185570ab6257c2ec85f70eea043499489ac80eb266c03a8077020211342fb89a9134a265427584dd12aa257c2f084e7a5ba25f226ec5990806168c4af85570bc205c4885940e893349a48c991a2889b263403a80770202266c2018407134a26a44ca899f09d6176c8ed88e511ce21741a6919b136618243d6895f03d2213c0fe8955019e) (ReplayFast.packedGroup 6 0x62c12683790d960c0a331c14d19a909d613a8ca4842b122c25482151a2509d6685866304e9108e3aa82591a1e0ad435e43f58cd21d6c35c427580620a6c34e886311c2218481c885920f2062c16e85cb0a7e16fc68a81390d46345c1fa8441088a344c33694d30846013424584b919661d649b480df0cfe1a3400382751a0d0fd612c8d0f027200c414d869d10b621f4430882303160b7415b80831982016c68382b50d1a0c541fa8d1b1a321cf419e46a385361d2422486a28d9714fc22084471a26129c9c2469d83160b747e286650cb634742c08d168cc7187466a43798a7e0de2317c53f0a8a072451e4629888e287a12aca5b1a0d06ee0e78cd4831714fc0c58a951a39062e685818b05d60bb46598d1904aa096468781bb07f2335212ac36716ee331a0ddd04b0a7e41ec6898b77198e15243e38bdc8317342c0c58b4103760964687853f06ce331c1d1818c8377342c0c58b4104b2343c332825510b241e40dd8d17057e0ad46528d0700b609ba0ddc6651a16062c12a885b10fa218c470881b10be248c34e8bb70f8e346429f87450dd61bcc314862f09161a7c3c084410816344c8d5914f19663294099833c83171a745db82591a1e0fec29f8285053a0a1c14d81bb1a2e341c65292931a260db4686866319aa062c663469d8a7e2e243bc8baa8783150c2a086690d950e76020857f0aea02bc054815108d90de622084470892344c9e38d14856f0164096808284db0c5468d425986f214fc12c8cc704da2f6c0bc8aa284db0f046528259198e0de41368d070a8614fc6858299073a0adc9498b451a2615245a68d1c873b09644f28d0b05320f046528cc700760de41368d071a2e196ca63885f10c6224c4708b4b01420e744fe83e5066e344434e86810626346a5a5cd0b05320de45a44a958f8a1e324f2c379149d0f0612c8cc706f20e342c1857500e206c40ee8a4e810f14fc02694d3010a110468a8139010d096629f854516ee064402882591a260de4659824d0b9616fc68c84bb05e2125c1818b8284b30de429f818d035e0e342c185750a8a064402181df194a0a7c0288d130cce2ddc659803704b20ff44308823207227943e383c093cb2794660853f05ba342c0998081010e001c22280df1a2a102c5a5437986c20d8c6638d1d0b02345c1508b77196615141bc8b691a262a546524b77809252ba54ac6711a32160468b844705e22a52338c7cb0ce116062a1906884db0e34136858096e7053c66a4b698a7e15140218190831714fc2a2804303152d2e0a68a248e3b1c7466a489f808215042a280bb279d1c7629f85450317070c0c545778aea15da342c6851696227c38e4b6785ba0b8c7e38db696c74f4c6f582e11eb12d7e9e98f7696ab2d5417582ef05c23bf25aac8fb1bbe0b7c6f948fb85c60bb46ec4829a0a654446aa479186c6541a000c8fb11fa41e4414911f0002038a338c6710f212d4e1ca8b48969f07949814b4d8cd61e3a581d05912112a5624b821495231b249579061048125a63ce896894834c3c6fd42d3a8c20b4a48dc3c91235287e01994a693d700cc94d491d89f224724f4c3c52201085601f821493cb00b496147658bda4272331c6630ec9278e0d1915e93c3165ca9149b58b3e53624d6c65f2999266e3308b808b0315142c040b985c602e24b7d481212524de2cb941e83ab0afc0ea47718cc61dc2479d2f5003121ae065937c90cf4b9400c4403880650fa200d50120d5003e200800e90cb17fc9b045818b0616023c4c5f9286117962f291d88e5f166c86e46d7809e0622369c7d12152549a368c2c3039e0b12323c4f9250511a62f584690b6e16d49ef922688d317ac06b849d271223142dc89370f7910760f293b086970cdc4b783ed0aca219211ec2cb20b50856333872f047907363308fc481f306fc36940f585da0bbc6e140d98bea508a00fc3fb039a007c1ea88f2803f0d2c06c811d01ea085414281cd07ee008c00f82db0c6a18f436889b501f2107473c8e9305323a5a20ec41d1cfa0a3c740441d80560474142828b050e0a246c38f771bf2011c058866105e23dc4220846904b63dcc397434b81b20a140e6826481eb2c0c07a411d86960474a47828f052a3c221a5c34b17160a641508f3a86973bc477682a71de90476143828d174503d60e680f507aa007e124924100464b3c00f811d1ff903d607a80d9050a0734812801305b618d431e86d1097612e41a5902f008e185c3af86b881eb073406c8285204a02fc434800d0c6a18f41ea88f301ea0134020804b0966185c3af86b68833182c2eb858304310fce2bd9448842b073406c828504ca4094124860b0f1214fc20c83f300461b6416d88f30c8e1b5c19083bf2a1217dc2eb841d261a085430b9225016110660e6841901b20a141328d8b0f8a0efa3c4c1cd08320364142826507f6362c1fb87c500461e2416d46e989be287a011c2490026008c0628ffc8833092420c82db07aa1914238d2412011106600d8013004624aa132c265206218d400982da87333e7473a83571f55086e6d08d6106ae366a06cc1cd07aa086c062924105b6191480483d501b20e7c1c042ab9b7a37041ac8dba81b3073410d80c505b61b441ea9241023a4b3c18780d9248218f431a83fb0ff21fec1cc86b7055503660e6821b018a0b6c368863d0c6a0f54920811d259e))) (q (q (ReplayFast.packedGroup 6 0x12ec177849716ca097c5cf41bb801233dc01d818b1a3a343c0c08cb30162344c02285cb0b7e424417e8d190976060c24b8d0d06b22f3a0c5c5430a7e485a0c0c00919ee00ec02282fb244234740588d130a7e098c5bb82b9198e343c2a484ac8163002467b867b016214fc0048cf7209e00ec23091950b9616fc25c82fd223900ee685800919ee172c29f85bf194a06ec0d7803b1a2e062c154818105fa32cc68c81330e8a091c6899195209e12e428d851d1455091e24b89ea8077002467b803b1a1e329468585cb0a7e16fc337858105763474131904320ce4d6c65982fd1a2612ec6638d19092e15245b08bcd052208561af8d0706da34320ddc00919ee00ec6878ca51a16172c29f85bf037619bc2c082bb00c23474131904320ce4d6c0158cb305ba0bf468984bb198e04cc68c84970a921f3483b8bcd117205dc41780e48377002467b8ca51a16345c1548181196604cc0c582dd05fa346432a87450376344c223947f092e41bc48589010c421a7a0ddc00919ee172c29f85450b7e465482780530972063c28d851d198e26e44fd817b1449062e68b8181001233dc652857f0aea44746898473088e06ec33893591a3a062c66341bb9a2632cc68585cb0b7e346425d82ef172d062e652800919ee00ec687911d1a26111c68582a90a7e152485b8b5d115e0ab412a41819a163294154800919ee00ec687804b05f60de41318fe116ee4244910911d055a346466386531a3a344c6838745216e1a0ca13869e807732940048cf70b0615d41c68017198e07740d881811a2e062c659804b05f600ec1bc922114920d9468e418b8302345c652800919ee0e3400b8cc7036215d42c181dd1a1614fc2bf813303164654827911d08ea0bf428d851d1a321d144dc418b9a16329409981811a2e002467b838d002e331c0d885750b060774152857f1a2611cc4f58447092e292468c83650ce234720c0cca5001233dc1c68017198e06c42ba858303ba342c15281811966062c1588cb3001233dc2e585bf2086419c17e8d130976346424b8a3e8317341c02d802d1a1604cc15281b10102207c0c18d0d06ae3a9a0c1c5430a8a40220c0c00919ee052633780b180960bec84840878a3a056a030c2bb292100ee29f857f0aea11cc23a84a92329005e29f8545282900260048275198d002666a82591a1e005c0e780611982002468e803b010e345c0c5824d1a16052414e8041029e1a7442c9079255a341c15992d080c3002468e803b010e345c32d801703160964687824d0afe15d40308181030633540e78d0b053a1a7443188e10292010444f839d22de091c220926d1a0e4acc10a80b11a361ce430e92388307005c0048d1d007614fc02386770882021c68b865b1a160a7434e88630306238468392b304d906060a181498ce20c0a004c017001206040a48cd4830300240c582dd0076021c68b865b06ce096c430906f002e06046898771088634540aa8cd48303005c0c585cf0b9615042a280470306341c12380651f0244da004c18b05ba00ec0438d170cb60d9c12d80091a2606046838183810e345c341828d002e011c43188e110b241e40c5824d0a7e342c9588cc1030610a4220846101621d2468a41838c7619cc44f83028303005c02382591a1e0acc03281bb015102c632d828d0d061a7a004c18b05ba00ec0438d170cb60d9c12d886120de217c41c885920f2005c12c8d0f0a7e152483b8771144a110405882850566341c34192b11982060c8b780411966035c0c08009223d060e12c8d0f002e0acc043824d0da23352058c48b0a7e02c45124087802e062c16e82591a1e14fc15f92931a2600fc333808704ea331c2c08d1d0a9228941b3825b10c241bc41d90770ee2122c22080b1816253240d7818301ae48dc6594275802e010c38e4087802e021c29f92931a26335412682591a1e062c00b862f198e32cc092803f05ba05540a48d15060633042498671016a347406f903720ed021e5b980168063054418140179a163294018818b05ba0a6c34e885b10fa0fd468a8139002e346c3a1833c802f32941fa8d1500620a6c34e886311c2218441180171a2e196c3a484490d3e0adc3418cc1062a341a00bcca507ea345409c803105361a7443088230a7e1a1c04383c1048e005c683805b0106110422294d31a25021e65283f51a2a04e4018829b0d3a216c43e8861104641bc13a818b05ba093429f857f0aea346418189ad0e8e344c1a0866d009a021c1f18429143a06bc078823b19a90fd6652803105361a7442c90790b9211043518d1707ea198c660805904de108c6834663994a17243518d1707ea1d5422082750996198c29a43f5994a17243518d17088200c414d869d10b241e412c8d0f1a364fb468382b50d1a0fd43c0873f1a311726652803105361a74430882303160964687824d056e33042e48cb3060604cc041805b1a0e1ae468b86690eb60ad434686b68b93329414d80310d3a218441182b71982216483c827504b2343c0a386cb1a2e08542e4878111271d5491c47819a2e3294018829b0d3a216483c82591a1e346c9f68d07056a1d7c5bc45c98e7248e468d93ed0e7e341c68c82b50b9108560c582dd04291b2e14d80310d3a218441182b71982218c470885920f2196c9598d1b062a08fc68346b99a16062c16e8cb3062a346c3a092448d47) (ReplayFast.packedGroup 6 0x290c52f88bf0aba13f4217869b26f1147e59c86e714d911263d781a70f5a170c28f84490b861eb43d7845108ce1a8c19e80770182090c3adc1e9108a31fca788a648d47164484a8697a432164c2cb8a6a8a3f1d6c00c87a108460f5c3d7933d050636940d3877f0ee2119c19e867708a201dc06082430f5a14cc2e885c30a3e42542c886a3083e1a5c25d853501e20efa351c1e90bda1a040bb90b9108e21043518b7507261e02351cc3d21a11a0652e8a6b077229b228fc1e90d46486c3408a64834f11440c687af202605c43d0842307ae030412180770bda170c3d283850afa069c92a87750a3d1e961fd84228eff1e8400c875b08460f5c3d787b10efe194414183fb26791e2e92a818c8eff1b7c060824300ee07a42f6877f02e207ec06082430bda1e949ef47818ece01fc86e8b248eff1b7c06082430bda1e942e1933927be0cf422880770182090c0f49057120629923b8c5d508460ff412b46978ba2170c94a46818d022cac5b683930dcd1a0662190d088cf1fcc211433d88a2293c12180c100ee108c228833d08ce05e45ed4467949e1fcc8f58be0867b108c3408451149e19dc21180c1048601dc5f2859b03d217b43d2833d021a0ee4473834d101a32a40fe88910f7a05c406787750dbe2f3c201c5c30aba15ec2bc83d70f5e174420184b905061cc499e8697073e119a3adc42307ae0fec1254749a0aa0eca3a1c3fd1d951c760f485ed272244a2365d4f1166d1ae62cf92548d47295c422469d819e538233bc7f108450046008916a8ce705dc1c9920288a3108c3f884508ca71bfc07884b888a3090c060842308a219cc1fe86530fe61e942d185910e3631fa339c243018201dc211845107fa19cc0f486670f4a17b42e885c30f420f4c0d183a10ca60e142c885a90b463f8c3ee83b928e6312c62e801511ce13f41a682d303fa1b7c067873b29a612ea339c3fd0ce5114612180c100ee108c1fe86770fb61a7422886738ce6168c329445187fa1ebc0d183a10ca60e1498485910b52168c8098b490d7a51cc5e48bdb03ae23a427e869b292a01c445f8450877313dc1dc8c3e8d3b108c340c7f317c119de1eb84228ce707a45f28667190919c6a33897c8ccf164c422427d84fa0e2219ec33d2479198e00991548cb74c8c9ab44d1834652241c544c782ee29521cec45b178a30bc496859318690ade2f692270dc6035c8d9413d80f6050203bc2b717ea01dc3f88c0e80ef0adc5fa8bbf0486030403b87f3181501de2f687ad0baa17443d285c300ee294c0bb810d214e239c47488f10eea517c1a6880d117e210441a88d503ee1ef458a80cf0dbe1b8c1ec81ab17f61e2c10f89190972280407f8bf909b610ac8df807b0e8a529203bc7af0f5a17542e18077027a0e72254cb1523ca30121cec5ed0f4a1eec3de877528be1b8c58a85a317f6079419e891911ce183c5fc413d9272212c58a91e511aa30140b8837881832abc0608a37027a2a8c1ce84c70486174432987dd0af216a42d184a915d613448458ae689a3136c27e84eb09a22b12254c13d073a194c2d185a90af21fc43ee82431546131c2e88ae915ca2b2484584db09ca13442544657a8561842329c7af07a6068c1d083172026076a1cecaa3027a0f4c3298243027a08b426387af0f5a170c3d0839d06f21fc45778aeb139e2b9c281908a8ca728dc060c0c1098e2baa2a0c39f23a514ce1cf933e898f1fcc09e44a98fe22b7209ec2b71579030615b8abd154603041c98a930f420f4c1c687af267d030612184a90b36177c3d787ad0f4a0f4c2a087750ca603042b8939911ca239c464880d0f7a1b7c1e985d50356087c07f878b139e18342e885c30b1a1fc456f8aef0a664ddc2768ad5098e12e439f813c8ca71504254859b0486177c3d787ad0b862a040cc931f248e05c44749095108215f42d08e21159601fc5498621873e4ea22a0caaf0b36518c12140c18b3606bc2e18541044e273c0608acb0b42246484a8ad502e23f222a0c5d50b860864920857d24a912a6551859b04861e949b58ae685931cd42648ae084871eb457885d50a82090c03b84a884871eb43108243059118be336866b1aa9090e2a082430f5e1eb42e184a907ae1e840d183a1070a404c1bc87ad095a51cc473834d03ca415c645462189521fcc6494541856e1eb461c85410fe61eb41218c930f5a17262f0923d069a42e460945418f5a29ba28ec73514c112b62c98c8a89530adc3d68c3889271784938445188a238ca23ac015015911262d09094888b178447742438f5a2f9a0b1c163006a222c121444398fe089459744238f5a0eea1fac38f0722290a1e0c59f21290e760d19013038a0e121bcc5a321290d062f681e9297a44a219ec5ed0f4a170c1a6880d03f643ac3dd42c98f5a2cea15bc7ad27250ace45183ec84eb2254450426d8356044c10f425b81420b2212cc3c925da44f212ac7ab078e0fac40991bd1151091e109814d047108566668d430a9234ea0ddc65f0e7e1b0c24b86ec8303172c29f85bf232a413c22f84b8816324843bf403b8d02195c15390828013002467b803b057a002467b803b008a342c2e5853f0b7e345c0588d13030232cc0c58d1d037618bc15c8cc72696152468c84bb092e2d845e68293042906ee0dd800919ee345c6878d0b054e060465980b11a26172c2df86751a32)) (q (ReplayFast.packedGroup 6 0x1c8a193c3651d1d0bc629f951e852b19343ce802906a21dca132cb85171a2a5c5bf910515fd093e28b84d2837f2404193401f8fda002c5f4800b0fda2bcc0df801f00160fec3e387ed0fee1f241fe83b5049e17848f28265069a239ca3986150b3226c464c8c8d09ee140c62a8c6722a228ba132c5e103ca23540fe93c302e2033c06a953701ea409488e82650976467450d424f80161fb43fc8c94837f002c3f687f915e6325460a849314e1007e00587ed07ee1fe43fb83fd003e2cf45798c15192a32647f68493145e29c40cf922a80473d9c78782ed1f21007e00587ed003e2c3a005c5c307f61f043e383f70ff21fdc3e287c907fa0ed4011832f001607940df87ab07960bc444c889706a625043e98573239506fe1fb83fb181e302c25481bf16a2093c19488251cf906fe4cb902914a606fc0bb859b2a6e07e2005c32f0fee2ce4197802307f61f043e383f70ff21fdc3e287c907fa0ed458a800b166e3fb44ed857715f6093c194881f11a20a5435e86bf1e11207e51d83931d6d15de59b8997267628ec08b90d109d62ca2005c577132e40a451d81bf00162cba2bbd02515f609941278329136e3c3467c889f06ca175c40f8e3a883304647fe432f87fa0fdc1fd87c7076a490444482f721fe4c140f9830712ae47dca9e40238ff2008c575432790723c0a011c3fb0f821f1c1fb87f70f8a1f241fe83b513c6008c4bb41bfa04a495c2be857702da4d7a011c32f204a008c16d8419037e54ac193455f860e0bda197caef065e157a4f5c0490096362a2afd52b139d0cbe197855e93c70fec3fb83fd13d6278a4fbc27705ed27ae4ad895f15de28dc0cf94ab237248a44e794b101fe048428185a315be2ec457349e387f61f1c1fb87c512ef25dc55749b7849e0ca4781497792ee2a024cbc1a3205209dc9ae838902d246a24bbc7ab03de0f2c1788899112e0d4c4a092ee85e30ec41d7834305e1170e5518bbf003e170c8828b0a8b871fe45f04295a062500c362400b835e151c0bc818d198638ac6628e3500160bbc17685c31b6a0a547124957801625d44ab8ec092eb002c758495785be3a2a4a6c997201103d64a680f51d160bac6ea494d9cfa50446e4401f8ff225345df83fd003e28cc526930521fe04844db83971495007e5518be1177e07a41fe85e1021a239c1a681fb03fa05c44ab801f060e4c124abc3fd0f8e54da172cb5505c925361ea819f0ff22efc1fe821d13ca278c4ab8977245a04844a6839712e92796090801893c71fe45f08bbf0fda067c1fe821d13c627944f592ab154527ae1fe89e5033e087407f82190b8a49049168121023227e49128a2522b61c543fb89fa93cb067c10e819f245a04844f289f909fe51d45e349e589da1394a3a89f693c72a9c916812113fe0e5c5eb49b983c622224bec5f70ab924a61778f489247248c7258f5b06be3d4a491c9231c9e0d5c7ab492386ca0d6472449219ea237d41778f649217242c17082e91cb1242e6dc82e31b7d21165b18b5e85e321141718f971f4a0d647de42e585ca242c1788ef69217376c1738de692034bac77d82e31e49237e3d581ef079644448c3489f913e33fa463d21d0d7517f60cc85fc91674bc4421489f9a06060c448c35919f5222e021818890bf0bbc6904845908a3dba41dc67923a90c9e4e7902915462a745578a93064e20ec1328532908b3df41ac8f6890770e4c193927890734ba47a5481f8192059a3eec3cb1501018e03190028fb704e40968db28e6f1cdc39d47cd8cc651648be42958c6a4752146c3d313c50a261448d911d2d0a261468ecf05123a22146c28d052a3a023d8c4db04851ebe28191dd1f9516963d081ab0b4a0e223d2cdd1024e38723b2c04f202618dc13446c5845a025c0eb46318e0617e4a1c429f8c620a7c1528f088c633dd414d8f22891f19743184259879244f43cb87990ad21e9c30085ed03ca12bca4e82592a32214440688190eca1b1432e82ef091e18c212cc1e504b11e062ef8c3f09ee46c20d3c4fb0dc6069a3bfc3a524ea075a3b8c5e127624ecca9281e301fe237a378c23327890b965aa8f0b1e9e0b946ff465f81ae212c4639167244d112632f844911661bc23add3c907cd1a8e2f08681a2163f4233bc333066228aa2e1cfd726a51636266821e8a6714cc2c68f6d06aa3c322c6c36306b23c02299cf791e060d747b3450b8bee4d9a26ac1ef078a4fda253c1ab07b6468224ed2f7210a4132233c17d20ae3fd490a44498cbe00e42074403880604c409c8d50880735a40978e1a867b3af46b781331ba1090e2fc84b8834f16dc2dc8929093906560f493ac818314548a64077834e1cd42ea858d08ce0cf4211867708a20304121807703d217b43d787ad0ba2170c224866729e2299451d8a6d0f4206540fd921302e2033c351909528c61a042bc87750f2615742538402832b210c1a6901911ce0654307932d14b111262ea81a70b1a11442338735067a108c1eb86770182090c03b81e90bda1ebc2e88a6b19222cdc85c81991086213480c893b0f42081429980ff16ea30fc26a867318c2142c51441a788ce0cf422880770182090c3d787ad0b86069c351875b08920e342e187ad0f5e1144233842307ae1e8429981a70d461dc419e867700ee030412190950b42147c3bf8a6b0dce2cda3bfd39928c653c4474877514b2) (q (ReplayFast.packedGroup 6 0x5fc0cf87e917660f6c23f86e51449066e3d9819b08a24e5a0cdcc05072e31743d980b5033628940cf8bb307b61b962f08c8d18da227c2768614872f06b4617419b8a4603c4110819b02c207241cb465ba482046410e439d8bc248420bfcb951312261c0bf43978dfe148c9188221218a1b920cdc6ff033e148c91880f1044223020bfc65b176628941cb8c24816b2cbc60287b3035a02d40bf8825103a07a42f083c511fe0fb46428333129505fe306839c816b30140d68825016a07a42f08c2f165e0f1447f8bab2826321205acc050f6606b440e8825185e2cbc16e81a3035e07a42f08c5d09aa0f144ab8971071a32ac0fe8a2502e200d49dc84e71886185444788e5016a406406f880b1056066c41b817f071e252e9848b6e904b2074412894a92e307a42f083c511fe0fb44ab81fd026e04a4447495790860d3480c88e712e1230685886e58dca23024a5c60d128701dc1c148f9861e056a412c7e910391d268828c308dcb05840ae9293281506b63d988f90b76317447c87ed0dca28940d686e5144a30143d988f90fe20b741e983a1062e0d0c3f681e90bc2321464585030f52185447288e7112a0d3440683b303fa07ec89487bd059602dc65380cf0dbe4c24181904116de2f6c83389ed066a2092372cc050f6623e43f887ed11a21d245d58c851916312c3d486e50b3213f416947498f66301447c88d1024a1fc41e983a1062e1fb41a182dd03d217846428c8b18961ea430788e511ce22541a6880d0e9106b60d68b2e91f330143d988f9103a52ac51289018c1a32147f68bab076a1ff247ccc5d180a1ecc40e87f7044622242ea85d307420f4412585bd033e087492081e90bc218349ae94ad00d652c4495857b0b22184c473834d03f607f40b880cf03ae011c3ae48c1a09e0c0a45ec07b1e59227e472885d0f560f1c3e9879511f120e60d58620905304cc75b482586ca3dc240fc1e927611ece3d98c04903b32343dbd105165d1ece532870b89262f6a0b1c8e511ce22541a6880d02c51c060b18a668df32f7c2498a688de31f3c30687fd076a002c5c746c5866e4edc908465b8a4643f22f4c6f50df1026e04d82c08a3f41044f6441d8bc22f6c6368b6f190a537c27591af115106b60f285e119162eac20e8843069a4064473947328d64a342b284ed189606b410244d989b20062287c8e728e50ffe1fe89b903f50e961b28eda84df03a487c425b82420c7a12cc3370a1d08ce455820d9fb609620dec2250b4e27d44938043252d058e0f494ed0bda44a465492132196058a0abc2332742167c2f786f10cb6209411993a10bde1fec32d86f10ff2167c0de8ff3249e055c10685ef07f6096c137938684b71af4385830705ca2d04806829f1b2a367c14c8d80841b06f400a83a507ee0fec8198380837b08cc9d086f126aa0e940de85ef04e614543fc853f0c0a096c182820c84b708cc13985150fe617bc31a863727421bc49aa81bd04b50e962cf85ef0de208cc9d0849d0c6e18d46aa904d00a206f413985150fe6096e3fc853f0c0a1ecc3e6420da3761f320dec25b074208cc9d0859f0bde1bc441287fb0ff20ffc0de820d29162d1a106c6f1037a2f3c11987f90fe609cc28a81bd17d2136c5f385e917a506f63fd87f3041a326428f83a10a3e06f40c386c4837b08cc9d0859f0bde1bc428f87fb041a09cc26d851518ee314421788390f4e23cc3fc85c304b620941ff8b79023a318c23d853f0c0a4d540c2924b13ea06f4a4483cf0f2a46143888401077d096e11993a10ff21bc42f787fb07fe170c479859f117a0e94050819d04b61edc9ea881f20a6039c86c451f846617bc3fd820d274220e43fc86f107fe167c536851f071a0e4c5bc87b715de4d540c4945902d2222459c903d29dd147e10682330ff64e846288a6d0b3a20e457787010a3d1ede93191828e0308cc9d0859f0bde1bc43fc85c311e60fdca904375879e5062106c20d0de220e43f98c670dc608cc3f982730a2a31ec3788c6708f64e8462a842f0ff217bc3fd83ff04de136c2cf853f0c0a196c5be88250d36207479887111f0e0a1c14c8f4706ea3ec232dc23327421fe437885ef0ff60ffc13985150b3e14fc302930b0cb615021ffc5ef0b3e1c04317849c841b20e411993a10ff21bc42f787fb04de09cc28a859f041a0ffc6238c5b0dc60e8494b89f528ee20a48a58b6b0d363e8a1ffc23304e6136c41c85e90de24e842cf85ef0ff608341d0929713ea51dc414914b29162d92106c8390f4e08cc13984db0de24e843db85e9188229745fd820d21fe2c9a106c42f0e2a06641e581ef0ed608344a0894301fe0f3c44b88bf07620ffc165933b16c91ede41c823304e6145452f952b16522ffc1e594ef15bd17a638a87a70bd21b8c23d93a3118224bc3db48398ff220e487f8b3a907308cc3fc82732742314c3fd8c970a2a31e43f98c9b0de2319481188cd128a304c3b5c3cb22d90ffe2ce807f07fd196e82992630cb64b6497b86450ed61f32412d26310524cc4a0d481f917a0e9428b819d030e252a2e1c63b26821272137c59f266e4f9c24e4007800e09ba1fac3f50b85093e127924902bd1afe7298f7906be3d9a2e1ca4f16a62f122bbc3671ed90dde31b83768a2f08b41d2919c89a7385c1af8e06849f101c127432f86520c6a127c405049e0062194c7270032) (ReplayFast.packedGroup 6 0x7a42888c8d0f560f1ca978a25066e277c1f68715114631b41a6926b08391446005835302fe13cc5978c050c1a110c2d390f50fd62894645819507723172279cc2f0a2232341e4852d144a0cdc4b684f318d914b62d3822f29f22dbc199949d191617cc873861f1896136c28a869b18da517444e4511985e1fac9848c8b16de0ccc2888a25180a06541e28c5d03ca2d3c9d280ff2a2a31b2288d30916de0ccc3f58c8b1ff6317485f8c0482ff0d4c0d18c7f0bc2002c617817f09ee185447890ab0a22323429683db113e3012296cc7f103a3012288d30916de537c5ed44f383ca53741f693030e22228c07f834d285a10721dcc5f10772187a26ec1e5078a4f2a267d4dd153e4c0a25fd37108671eb4402441789024a443968733086619442d68416858f09dc1d180a1058d0d4e1a98c84883b489c62e435394ca121c20e8353180a12fc59787eb191a1eac1e384cf071a0e545b781ab2a660f6c13b8a2507124ed43ca896a899f0f1c3d583eb114221748cd87d518da1c449518121285a289424c8c5c897f0d1c5ed44ad824249447f34487890e299224cc1e92719121e63f870b18090dd60d5826d0226043ca89891086a7322c1a9817f190a1e04602435380160dd46178c7f180a322c3d38c85078e0d4c5979533144a3d1419b8c5d13be1c4438a94e518d90d4e2f6949d06a64bc439f892f2139114618a83a7071110760058c2e86eb30141ba800b185e322c6428a6518fe30fc4978195203228944ec865686eb3014645800b03d231743d48375185e32145328c7f191a2cbc2f887a1077254cc5128451066e06ac3d0899518da17fc20e90a3071a0e549d48b6e88a3289464284ef132a31b220ec5ed1142228c1a6880d03fa1ef406786df097211e469288da87730f7c0d587a10c12146430e82572a5a08742e784cf0c36163a1bac00b06ea30bc6428a65078a0cdc0cc947a86eb1ea400581e9185e321453283c513b206648da41ad890e1b72005cae7083a0ee400583750ff63004111888903c606b220ec00b03d211440d6c1ad18ba0ee41ba85eb2956107451244518ff631fa20ec4f91e7218521bacc0500161fec1ba87cf103a31fa1bacc8d0fe2002e6428c0506ea289400587ed0ff2240463f400b835a31741ba8a25001610740d68c5d144a0ee422880d709f64a5c0de8171134207a42f586e3236607fa228c7cf0ff9107620e81e918fe3ce41ce4375801652ac1dc400b835a31741ba800b144a12646018b2d095a1fe422844ad9806035c64388b3242512660d68c5d001628943d98499095a1fe45838c00895b13ec15b8c06893306b462e800b144a1ecc24c819516621fe45838b2a8933002c1ba87b3035a31744128a2488a3441463e400b88a21fe41ba800b0de23002005c45106ea002c3fc87b71655002e2288375220a1fe41da800b175111466428c05165e0dd41dc81ad11a2317422883cb079e53e435e8c4b09e6322c5b789310d3631b428a8fb688a3441463f43758f660ee40d68c5d08a21fe43f68c831812322427b8375144a4aac24c43758ff21fb46418c8918ba13dc2f5822d06ea144462685990c22239c1a686e509330ed45d64375845a1fe446887ed18e2322462e8c8309ee2ccc2968c4d19d23af42cc84dd0e824ccc3888edf11ca53548c783750d79114620e87b3077206b462e8451144a035c24c8c81190e2cc464783d7095a0e840d187a1275246045b88c6f066a14dc07f86468933289462e87b30932300460184f7056d126606b9213069a239c0ca948718f9114664583b9045a06b424c8511022e12fc3d98c5d0e02302422893ea8e0317ac3808c848a23028c28847018f521c041eb8735063e0b2c61f892f112a0ecc1a1831787420c5a380cc83189a4f4461f449998ba12646348c6b17fa1e0463744999916234462e8701045a1ecc296870f1802300c5fb85990dc6126475e8ee10e0a1d0476f470f98ba1c042f587a90e1e31f4624859919d25352387c47b0dc630fc06d892f0ace34fc464870f27b2130a380c4df09c231f21dccae70e021fe41dc4825a5e2384a380c7010ff60ee2380cc8b0e0230141dc81ad18ba54cc51280d7032a53fc38e47018e0229923d9c1e503d22c4a380c701035a31742f58b2f180a3a445ed4701883a0ee237cc393240911a637184fb08d10ee660281ad18ba31fc1dc869715ce1c043fb81e90fda1be4882870b14c628e493488e721fe0d349138a248e03299c2498bdc8dcb07a49e146d389be31b21dccae718fe1a5c0d68c5d180a0ee448e87f1144a1be487f87b6877330141dc8a6329e22f62362c177085506b60d68c04841721343ba94a2835b06b410586d30b4e08c48228c8486a71eac1e592f10faa210c4978941128e225c1a991870e0106b6362820b0be21b4c7fd85a7046228941fd861f07ee136c2838019133a323463694e3035a2cba369cae714ca082c3fc83fb07ee07a436283fd191a322c2f68bdb02ee0b3459790ff2482289417b867304ee2dba362c7f30415195ea998b2e837b0e841e8824b037910763f98c8c877b1c543694397a0524d3499d420b891605fc63f41ad8796082a0cdc5df0f52195a0bfcae7016b30143d981ad016a05fc0cd427584ea0eba0cdcc2f03364c24407841c833730bc2f0952f144a32341e386c5190905fe3d980b5035a301462e819b077a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17963fa8c0e8b57112c02e8175149e2efc42783c7069a228c3fa93b517c9165602e8b0b10562c522a5cb0b072228ea231c05d0792079422581750bce243ca6e930327961c4407f810301ae2ffca168bfa8897017422589fd10562802225c4630a9607940ba822f1ff6169c02e85e7272617cc3fa90e70c3e136c28a844b1056415c6078bff28ba210a225cbcf17ca2f245e985950816517438a842f1b0622eca6e87450895152e0ba822f1ff6169c02e93930be61fd4873861f0a2a54bc5858b2716722c94594817d08cf1c54469446380ba118c0f283c909561e0c42192f114a5118e0ba953300ba2074585854b147510c63d3913883cf00649254197875e01ce3e983eb06861e54a23405d80ba01cc59e81e502ea2fa482b88432032065c5178431193216ac633877d08ce31ec62a87270fea079c23145ab83ca415c426893b108e1a54421901902fa179c2f887f519364bec3bc85650f72153c8e786df08123f9463d443180ba01cc59e8197145e07945f49057069a228c19b83ed078a30520cbc05d00e62cf40f28be920ae0d3445188432032065c53881751ff608bca7c8c6716fa119ca6f8c551932149c05187f502be079e64d80ff25f61594102419780ba16ac5f4407380ba26c44d981750bce079c0be8197086228bc60a8cab069a2134451893b20da17940394431832e079c0be817500ba179c29c92a31ff631ec6338c1503d232ac233884318aa12a487387a90be6326a039c0731935065e0f3805d135e05d4538859725f6326c2188a2f001e01ce3fa8c98801f0e442cb817d0bce0cdc85188311266228c03d8073032e0d3435281f7126e27843bd800e895317fc8d64431aa6605d20f3c05d17d105d641b8175095220dc2c985e70d023f4447386a502ea05f487b8409069a07dc06786930ef6415c0f385b703c620ac4bf852d182623c485588e5119206ac3868a0124fa0f6c58089d51726087c5fd81210e0612dc5ff84db08611c36340870d106d05d641b868102ea2efa41bc68118162f84415c7ab078e05f42f38cab108622540f0834d114621743e983eb0ac60d64496468180ba179c64a8be90d023052218d299098610c400741759fa2239c1a688e510ba22542c985e703d21eac1e3920d07620ebc65587d30faa501c05b86c905c209040ba87971a1120761e383c91629203e0f281e916291c360d58fd111ce0d341f1952f07b618c444f81e30e1a294a27ace2927050ca6194840723de00620a0c4f500fa05023dfd10d1955152e1c88179282e0fac2b9854a8d0305f4340472d83d21eac1e3872c8bf317e465547b38e2a2e7211ec7d5047a0ec23c9c5070f251dc62f387bf126a24da382c1ab07b6227a318c3db29ad154e2f387790aa647b22d5c1e50b2e16aa2a6c8ed0a9917e687794de8a0b01dc9cb405d8e0a017204fc73523122f4a02ec05d0a0a027c254c17d0bce151c7e8910b0951027e02e8b0b0a0a01dc04f85e7177e0f142c9940726124e5c5a4833317c9141602e87b7013e2f8459b81e520ae0d34451813fa6121fa45ba94df192101762fc817d013e067c3db85e70f661dc440785931fa2189458088e511ce23c43bd88c9069a1a94855883520ae32ac0fb90f703c616dc0f380cf01aa10244ea8bfb12fe2e4c3f487030c62303c25b8441066e140c282800f027e2ffc02e84c2901f1dc42fc817d0f6e027c2f3819f0fd232446058cab069a228c85194df071a4ea45ba47718f6617e40be85e714523f44473834d195628022fcc5e7013e1edc5f0819f00ee43d43f4880f07c227f45f292110a06239c478834d21561dc45c48bbf28f207a49068cab071a489c06781710e022f3c8ba83150bf21c0c92889728f6f01dca7447b3a1ea027a3a0cbff0efa2fea399cb3b164e065459c40678be2169c655920d02e2033c0ee84b90a0e019a396c27507d91cae196833713e11c3e27c80d725bd1c2e110919c813f027c382c3e30d2f1fac1dd45aba0362e1c82b4487866e19dc5bc44238a0e446204fc3e3013e06a62119396813f151c34b809f035229ac51d91e5149d06a60d485e7166e2c542438612835354a48f38c0a813f0f8c25f81ab07be1e849fe81a929ae265439581f103e6006404f830f06120b6c982870104760e9c92482f30589027e3d083df07c6535c2e784bf03564ff40d486090a8e1c1411d93050de20c5438085ab074e027c12e83b6813f027c16245ab8b564e3a382c3e307be535c0f18113267612ac1a688a311ce3f446488b7506660fd41f844ab8bce415c0fd8179149d06a61f184bf0e6a0064395868707c20f8c2a3818d0c121e84a6b81ab27fa173c0f88705071a0e9c15a82bf0716402431b86b508aa0aec1f194d703e607c40d584ab260a0c640d4891104760b6c07680548957044c08c8055019e12ac1a688a311ce0fc47e88c91066e28a2382c7a1275225341c247018f420f7c96d46f187c23d04920801908311b963e38804886710cc3f346718562195e1f083208957179c0fb920d02f2294a0d4c1a9207d128625084ab0bad191e00e819d2391186e39a8019116d18460b892008b5b07a433887a9076514dea2794888a5b05f48964511a1de415a279c4790e6a0302243cff1109d110e1c88830883b122c6224353890e05fc3fa800b077505fe642835302fe169c306800b185e13cc5978443180a) (ReplayFast.packedGroup 6 0x354633826118aa1664939838d03ba01c45d98f2d18f50e0e20385e1039627f41c18a2f0f5609541ab838f03c2279c44c907f1a9a1e0c50845118396101c2f080d502e2061c1c18cab0a222c041a689b11366319c47384d511de3152282c19f030e06140e285048a7b0b6484f4505aa620a049ae44d58df6083628d820d2a1d081e9c981cb07c6101c11c85e101aa081c58a87e9182a246c40e850f274e0faa103c0d50fd2072c2d183e3080e08e40d182070bc209544678510840f203c1f18407047217840e580d5167a28bc1e2820702e2221c1c683a316fa0cc41f7875b01fe040c06b8c7b204e319a103c3c50bc232ac10388430aca40648988907087631ec8a38c66880f17840e580d50da6101ca9781a30a0a168c382888517d2178444284d5106e0e341c781710a791c162f08b0b167a144412a8171071a0e3c0ee80a115f5101e36981cb01aa14142d1952f0346178458a8bbf182a207448d83eb080e143a369c1cb2a5e17840d780d5001e02d46028b2f110a0f1464687e9272e322c2e88163265e1b4ca3546398a4640ea2a9c553145116d680c84a90ad6202a2a9cc0b01aa072ca978b37078a07a42828c95174e4bc41a188a110860fac5f0838f06ae2dd40fd81f7286e02842f580cf0f2a31848ff80ff11ed14f6a758b7c882b493c9318302841b121413084150a36061438341cb8932072c24c820d14d629c42f08a5304aa0f1c3d58511149e0d5c0f08899112e35344a0951a841b12642da8499192a302c1068be0865318e4325832889b3304c4ec8b3a8933141406a444b8b6e240a219c337121d101e0b8838d071e07740508b5081ab0f8c06a8802870728042888a2e827f101420384d881ab1824007817f01aa168c29f83e3027e324460785e10f420f74219873507062ce441b84d512e205c41c690e514550e0e06a813f1352269c007817f0b460f8c1c183a5128504fe007817f01aa168c3db87ad03461e8497383dd26e24ff439a83a502e20e0c407813f0bc207ec1a688e70c2a13ac594883717fd04fe2d192e707ba068c3d093fd074a0e0c40781710f5a4dc439a93090c1214fc6058be1166e31d45ba83c5027e4e94199838f114228a43df88950b6217ac0f08c610686454426843a58f5a17dc28593e91b190e0e1ee81a30f424ff42d192e7030e14f448886f10502071438043758b322c9206ac0d50706072e0e585e106ea28ec538888514a50e0e06a81cb0bc201dc1f1823706ea28ec5298a4f078a135441b83dd074a0e0a1bac5e1101e043447288e720320d340fd8177161627645df41cb94d62cdc605834717c103561f1880307c6072c11d83750bc203544dd8a6d28f212fc982838d0aa503561f1800f02fe072c1ba85e104763d0408688e7069a112c85c920d195627f406780d501ae05c48bf8b9b17122f3c92985d30e06090a1bac3e3001e05fc0e5823b134632445358a2918162f843788d89066e0e448518499106212fc98288a718c201ec38883150aaa10843a78e93143e3aea0e5c1cb06ea17841f181130b6a29c4529825503560f6c1c683f51fa64d7a2dac5e107c60434473834d0896124c3828be886eb072c1ba8a6d17ca124c607437583960f8c007817f02260f847e983750bee17843988a53149e06ac3d084bf03d226543888a5f09d6185447288f1112a232485594df148609dc99d838b05960d0c81983b324aa16d42d0930114b11cc60e583e3001e05fc08983e11fa60dd42fb85e1021a239447388f1112a23241a690ab22a6112c0f48493169206ac3d084bf04ee4cec4ca871107160b2c5e9834320660ecc92a85b50b424c045e4444b88962efa1bac3e31009072e6058a6b17c20e440bb81cb192a0f1c23141cb94d62f840bb839107c618c42ea83db181632444d189a5001e05fc3d0915d132a1c4463a873107e2228445188c9069a32ac2d785eb18c20dd40e58c4e8e630f8c31885d507b6457439887a103e617140898fd3035632444d189a506660cb45ba8baf04ee49241c590332012495431b85790b421ad403782c504ba244245dc415096d22de2b487d2913b17bc82686b924ae05941c3489b9f02056a447c22f26d91cde97b85150a4e148424e91cd225618cc31a873690e33ad4762835d1cf9213e0f294fb282d20de2f08957195520ae8c48bd48f731ee451247bb8eea3ffa3dccb070169170636e94650b8242246c647838b32184a329c5230ca51dee0cc839106911c360c380d88a1f2354103834d0aca143a1a2c3450fa51a961c884628d271dd48b846818ad244f22ffc35711351796a438b01160e16ac47381710b72102440693db0f7516ae06b8fcf290d165643894868aa70c54380453d830a061c08c41a781ae069c9d64511878e17843d5951d195508363d583c70419118e9fc8208889718c40bb90c6841b05dc1c8820990260fac2b98563219105be0c2816e82eb098429e891880bb145430f400f80ba05d4225800f0792118c19b82091056154c2f28c128413112c0078463066e01740ba85e712f225ec5f282090fea2f9a104c3c92a3252740948337041a0822007c44b00ba05d42ca93930be6003c2d382250fea187c2d5882b13022614607917f20da078c28845ab889601740ba85e7177e2f940f483c7066e2e749e5871501ae2f4c2838bce801f112c02e81750b5620ac529897f001e)) (q (ReplayFast.packedGroup 6 0x10249bd8bff078e01cca7641cb82421c9c28984d681ab02b42f78a19129e25445008a2f01aa26ec11292250cb5035639c80ad01aa1fd451640d5878e1eac0f49499292e0f9c9f088a31282225423e83ed07d61f541d883952539034e06b84fb0bd6428c45188a9069a0352060c0d3018202b40e582070fd608cc9848271090e0acc6328c130bd6035c26e42b3815a17b41598c0f034e2fea138c0ad145a280451589e706660aca119c0ad07c608d413984db046609c46328a5d07062fea138c80f244e210c80c827109b229ba138c2b7093108ce0568a2d14020e0c4dd42078182034c0e5880f040e28bc1958c98840f203c40e820717f609c463142078bd608cc607820714010cae60a8c67066e035c1e285eb279509c62198a18840f0cdc9e641cb901e02b459389db162a2ce42f580d70e660cdc3f593cb103a2cf2069c0ad0fde034a06ac65f22f207da069c0c101a60354069880f015a072c3fa8206846717ac9788ba71142210c1f5922724f607ea103ca2d18ca304c64d9227078a0d342b641cb835e02b40e58a2f182a319c1e282b329321ea4a4b80d70662214445188950e3a202c1f5839b075d072e05684af0eea41340b882cd140253f45df40d58346203c59389db162a2cf42f580d7103a1eac90693cb10860cc444a885d15f60ebc3e983a306861e5496a40d38e7202b41f187f5046a1fbc139851301aa034c5168c650efa31e2069c0ad0466435c069881d293215b206ac80f015a2c9c58a8b3b167a2ca440e847b07cd030606081a3015a17bc11792250b3e439ca04817129f20fbc06a83e30396081c1dd87eb04e61f1439b4207815a325c6078be516f21fac1e2838f109e32620e5cb27162a2ce45858afb0bd617e2060c0d5015a203c10380c114ba29bc52985eb0fd60f1453892f1174e228442183eb03f60d5c52740c1840e03042f58bfb068e2f3a060c3ef01aa072c10380ad01821fac609834717cd03060608c1502370d1c5f440c18332180c40780ad103a5304455877b10a2215c4a48bbf21761eac8cd85690faa046c40c871108f203020e5c0ad192e1fac0e58c98840f03540568b27167628ec58a85eb0fd62cf440e8271069a081a138d0b91615081e1038a3a81ab1ed41f780ad0bde167c29f860507c609c444790e70ffe03543d083dd030a134480490330c6e1272138c80f0bda0fbc0568271087612641958a5d14e2294c3d494970b6a4bf42798a5e865717b4056859f07062fec60a86e306560f7405688511146232c48b914922a603fc5a891250e221cd45ff84e1234643cc3a58bf9085a1a642939362893302b4607838314d910ee40783ef164e28ec58a8b39187e24e44258903161509c63da83e304e10fbe056852b04e608bc3fa87ef07de2cec5378c9b03ca0f243bd8be687df02b429587ef04e608bc39c812504650c8e1c88be8846702b41198b3d14e20e0c60a4233901e02b440e87a704665264a4b83e7114625042b6889507da0fac3ea8b2714760c8c1ca93e1238508ce40e8b1514a625fc4c1823287cf1e9c30085ed2932525c4a0868111b50ace1e2949905650e0ea4c885113b10cae1a6880d03f64fc498b4323901e0ec458a420790a2228c45581dd8a960faa0d9c39102ee428c45188a5069a21040fb81b3019e01ec62a85190f85072e05687f518c62ce453685eb298229b40bb8be4823f26ec0bb89fc8237297c0bb8bd281ab167c873822f29b6434a069c741162902b61038c0b093232543d583c7001e31fc0e593930bee07a42d18553024a26944d180d507c6068c08d850b1b1a1e1439181dd04c203640698b370472221c0ec838d07462dd40568331023e0fbc0818c7481a726944d187230346302c1ed80d3112e228c191832b06622ebc5ba83a304ee40a429e832e864739541c183e681a70f6c1d883af05960d0c06981192a620a04191438397c2268c1f1838f06c22dd413b8f05065e0bcc1db41dd8236072c0d1800f040e31fc9c985f70b46154c0ee8331226a2dd208dc207093232540078c7f03964e4c60589a51346154c06a8171030e06141c18c6109aa313c2038b37087631d43939027023e046a21dd1a5020613a4217885110a60d344668cab0b5e130a203c18703460f6c282865a8707072c0d182071816126464a87ab078e07a42a992271086225442e83af06860e0c1988b75074609dc1c387950fa50e0e1038c0b093232541e387ab03d2154c9138843112a0ebc1a183b110ba40642f581cb03462f8409280d50e720f8c3df838d071e2dd413b9029070e0f6c3ca8b3704721f6421d91a51d261b2434241dd840e302c24c8c95078e003c63f81cb27262f842fb81e90b46154c63080d70bd61d6c1c6838f03ba2dd405394da840f003c2038207180a07a43dc434588123cb2103d393040e072c2d184070bc203542fb834514020e0c2ab84090b562fec1308bf917662ffc796807100fa4e0c5a84383840e03541a28407140226144c081cb0bc205c40c3818516022fec26a8bf911de239c1a681fb03c6129a1a2c1cb040e03543f485f70b46101c2f081e90a22155c2048345078e28bc5838c6704c22ecc62a8c7b1e5a01c403e938316f90d160e585a30bee081c06a87e90a22155c204819f0bc20e0c36987ab2a3a48341ed889f0c2618542b1813706891b4e0f48b070396081c0cf85a30bc2) (ReplayFast.packedGroup 6 0x4bdc9a29337266202f4181413d845604f4226800b031a1e345378a4f0ef248ba226c22b260a048400c83cf248216f409e81ab0b3e498435c865b07f640cc1c2935d082b1e7418392590829110e0078a5488771de464d443987aa478c090925a837b168c97094b0827b08c41d081a307a206f4883813c84fb1e8c13e4417a492467c44d44058f0e4fa21fac60b0b190fbe0d281f10b990fb604881d687cf0e8c2d184f5110d0ee60ad823887630714a1e43af8c5e1ada1cdc5230df61d821cac7ad27290e0e22c86b4865b0e34195c3db0496520c4f294e286534894191c19f07b6196a18bc61d1c1509463d1825111390be675789b485cf0a2c95d42b7840e43f2159c0e90c7109c61f183f484db0f7c2d2425f85ce3eea11ec2ef11f508ce3d08cf4840f101419441f787a60c5a0eec3db04d9072e2f389e0836700cc4d6419780162ada042c5a30e1901360268084827b009ca5641298b5251f208fc5872135046e0388da681ab36bca81812d1775034e3d185890f3a4562056c5ed05f244a458c40678f364eaa007c00f00ce02b40bf83e300e71fd41dd406780ce01cc05680d501a5036e31786b481ab54cc1ed81ab0b3e08943869483208a368c9359241077203fc00c81191302253c4d389b127fa26644c887ab0f2a0ef2069c0ad00ce54cc03993930fd61fd406d811b01aa034c5df8be5078e0cdc5ce87110e2a53945e940d5815a29b45298337078e2e74388871529ca297a069c0ad0fea0e440bb846301aa0f1c19b90a30886228c03d834d17f21464069411b815a1fd464c8a7103662fa206acc99078e303a069c261283a1f0a033c073015a203c9c987eb0fea034c0338c0f162a280460a833712da20742678bfe80cf034c05680730b3e4e4c3fa87eb101e17bc06a81a302360f1408f8129145e26cc4d88337274a0fb49818c7b1142228c45380ff0902141c20b8439112a0d342aa8fe9285a31542c487110a021d3c3a6869b0dbe2df41d1943700ce0d0c2d881e0825302b43f5811f078a203c3d5856d25e24efc487834d112e22841a183370cee1cac1d883eb129e25444fe89e70e060b2c1ab8277286e07dc0fd85890f2a1e8c3ce80cf0b5e23dc85d87d3060603fc2b8894504be3fa418e88cd0ca2288438886d50f62130208fc3c5145632645f287ab0ada4bc49df890f069a22841a1848707d650dc1ab879503ee04a447b411b80e64e4c05687eb01a603540d1859f0fea17bc4b3896513b62cf459c811b066e20742838417173a0fb43968b250e22229c1a18501285a1e4c41980ff0b12477ca1b8afa81ab02b42cf87f5101e0f8c11a926b02360f1408f813d01aa28ba09ec90f066e26ec51089d91fb61daa08dc9db167a2ce4594881d066e1eca069c0ad00e64e4c3fa87eb1ff614840698c0f162a294c60a8199103a472c429901910ae2334450894928262e4c38193b901e22ffc3e182430e2a48d45fc84790ade4fea069c073015a3fec9c987f50fd6203c069811f027a046c538413d878a167c47985211ff61ed42f787ab0ada4bc4487889711420cb41d883eb098a0b2c1c6870301e2105425b830304861f043e2841f048a419c24284830d7209dc00e889d052a3f6208fca6d068e2f92069cffb167a2ce440e87ab023e034c4a490ab03b9047e3da942f27721c44262832d13bd03569d28c7a81a72cf459c919b1651030603b937080e701cc05680c12a6603543f5811f027a034c5fd8c6318ce113462d40d3815a0304a99807301aa1fac08f813d00320f6c0d585ef01a60894912865b1302065c4d840d3815a0304a99807301aa1fac08f813d015a1fac2f7859f0396065c6078a5301a60e445df41cb815a17bc2cf8c9914e20c8c069419781ae17ac906884310ba22540f480ad2a660f6c1e387ab27960ec43ea84870596443a09eca19140228ac5108a23145e17ac0f487ab09c211ec38a919b1282251440c88cd0ace130208fc0ad01aa1fac03980c107b606ac09084ad2906087c0f1811f027a318c6208a5d066e01ec2218bce827b489c4218849112a217441981cb032e303c529813d17f1072e64c8c5514e204f619b84fb0279065e1e387ab0479047e06a80ad01820f6c09094830fd654cc06dca01145e26ec1e389fd023e1a9206ac07301820f6c0d580ad01aa006406d81970f424ff40e58bfb18c63194a4c833711460fc4836838d14ba4ea41ca8b64839706ac05687a107b64ff400c85ef0b3e0f8c2f580d70396304c64b920d01a60d341c688a3275241b41fa41cb81ae17ac0d38c0f18ee1c742718692832f01cc0cb40db81aa01cc05680c12a6628645008a2b144228b40cb85eb03d25264a4b84e108f6036c3d488cb10ca159c84c40d580e6030406a819787c61ffa06ac7a1132901ce05680c100e60f6c0e58019035617bc112948304e6490491287f50a4a170c08c4073818206ac1ed80ad2a661fbc06a81cb00e630546338c7b03d2035c271922722e221343ba893b27021fd464d4073818206ac1ed80ad00e62fec0cb87f518c9065e1e387ab03d25264a4b88a3128222540cb4073818206ac1ed80ad2a661fbc06a81cb0fea035c10381e914a6304c03981f702ee2efa103c5eb244e210c42e8073182631e43d583c7116e12a2039c84d12760d344518849118a210c42e889501ae17ac1ed81ab015a1e9c42a877525ee))) (q (q (ReplayFast.packedGroup 6 0x2efa07dc1e1004a02b407581cb01f607ea0ffc2d1229107ee1da8c9283c3009405680eb039603ec0bb82cd181503ee0f08177076a0fec1e78c130796237c07d8343072640a45bd41e182ee06bc0f285ed08f653bc48182cd001621342f7859f02ae24ec42a877524ae0f0c0f283fb140240a43398b5083972fa401280ad01d632540e583b51935072e0f2847b1206002c4218847203221040ab85ef02ee06640f28a2f239e10ac63d8c5507fa4c1a075c025015a07fc075813c81f706640f289130d4216c47ee40eb801e2f140d7800f01d60d4c07d8bf481d703ac007859f034e1fd40e58c3717ea3a448c385eb10ae308c4a493b90ed630aa0e5c1af0406003c11a8a0d186e2fd474883cb0bd6201c611926b1855069e0078c3881d7003c5e285ed001e3a445fa40ad815a2ebc0d380ad004a2f841da8c951926302c1e580ea81f7079407d41a7815a04f2075c2cd25e22e9c497835f10a902b601280ad0f6a13141da87b5098a07fc2f9800f0886169c0758bc5034e30bc0be81cb0fea187c61b8a0d1ff607820d3c5f3001e069c5068bf518461fd4873888f186e307c6158167a04642a43b540eb801e03ac5e281e5001e1fd40bf905711662fd2075c1e5001e03ac611882517e903ae0fd85f30406003c3818bf50796201c615842301d614fc3e087c5216a059c2ac41fb801e1fd461b41e19846439c28a8c1f08ce30aa0e5c00f045e283207dd2f1127902b601281cb04a20b3c01280fb252e05c400585e703ca07ec42192f1182602b45df40fb8a7e03ec2318bb681f708c42f787fb02ae169c302802503c203ec220929702e227d41d081a30bda14fc0f281fb109a24ec42a87750c564474144921d20290a262a08b41258e019414442cf949e072c53781e5059e002c06b8a52859f02b4537425197d200940e58a7104a2002c0be843b193614ec60a42519772078629f8462839701ec00781ff1872003c0e5845b10aa24bc49c884b03ca003c82b92f117e1072e00780d717e9069e0078ffb1419035e9789496815b1de48599056804b069c01283b10f6a0ed42624025804a01ee0078bc4804b02b40d3813d065600941c680d7035e0d4ca9987f50bce05dc00781ff17ea283461b81e90f5607ec3b38843108e01c403d885d10821a5460f90a1039615cc20487d126ea4b4a06bc5f30c0a06bc00787f50f8a1f0497b86b9209a10240f882f108f254cc5068bf5186e07a406b8c231232127c60f8eaf062e14046bf8dad06ba3662012c00f164209440d78025072617cc3028177001e1f045ac8c3b06a6165c2f38539001e2fd43d581e90c02104c25583591086225446d81e108f20f0c8148277030648ec17b4251801e2fd40f4800f131606bc16781ab0be618143fa87c50f8230dc97b86b9209a09442048051003a00840f8829505e211e42178c2301ae54cc50640d78bd6035c91384fb093500960bb81af001e07fc012818d06a61fd43e38c3717ea39ac0f487ab035e38bc255861d1086211c734885d10821cf48e290a0804b17cc30281af0a7e0094951948d23f21f143e092f7209a127402886350f990c5e007807b183d00960d782cf0b3e06ac2f98605001e1f143e092f70d724134028801d004200940f8829505e20944217936f141a06bc167842f0fea003c61b8c2301ae13ec18b8dca885f4e7c8b142518b3e14fc30282508417003c5fa41a7815a0eec0d3820b17c108ae2fa9256841702b41dd81a7166e082c87f8a288417324c2f683d107fa222492081e30ce60d045ba41a784162c2c1058b3b02ee082c2f681a7001654142cb854d1679069e2f6820b02ae2cf44ed822b0ff62ce40d38b2707fa368a115c15713b6167c2f68b250ff62ce421781a716522c9c1fe926a8417082c5f3820b045617b423e84410ff6368c07d83d1089a16f400590050b2e05e45f4854d29fe40440d38bce88fb08ac44481e307a249040d5821d0bda082c23e800b02f21dc40fd8be90ff60fec42687a729fe4d7449d8277062a1ef435e86df0e7511f6105844d1711082e1058bb708fa43fc516447d845622240f183d12482113400585e70ce60d045bd420b8416112e3d387a91829082e89c800b0bde17b411581af07a2222492081e30d72082c481442f885e14040bb871508fa15cc215883d107e23241a6844b098111f63d391850fa216dc871894088f7165c97d432b801e2c820ffc00f187502b605681ff06560ec61da8bae865702b409e81ff8f6a1314007847b0ff207fc590432984ee41fc1d8950a83ff1fe42d385f3001e08943fa861f09b60ca40bf952f0bce2fd461d8bc5186e28340f4817d260a0cac07f8121074630ac5ac8715066a526c421891503fe1d3c06b869b1846146460f4329844a1fe4007898d13160ca223dc3b5088502b61df80ad027a11ec59b43798b46068c1bc8d8d0f3a1db41c2447b87aa06ac53583a1237248a4111824b0b8a04840de8019001652c42c88c9308f647b45f0447b981a52e45f1434187aa0e7c4fb432987b6067c2de8328827b003c61a40ad877604f451d85a704624a5c4fa8171008652bc231800b2a0a2cec2f38539015a24bc49c88d90ac22b3c2a78b15101e2c943d4834111b6368c2468b2688c74a5c2d3823113ea010c1e783a1132e092c3fd81a30c0a17bc0ab910704e606149ae828100524b1c16b8da308c2) (ReplayFast.packedGroup 6 0xb3e0b88273a96a4e6211acb05220a2a72117c00f044b00bc57542098b262d6a0ffc5df079907ae27f84f9182d06e6111826c836b00bc53541a7805e32420abd469021904ee0f281fe814b003c56a4073801e2b2a031c1ef155101760d38af080b31a1c1c1402f80c601cc031848100b20b44007802f2a662a0202cc2d1001e00bc02e873900b228dc54089cf15e62a8c1c881eb155d00be01780598fd609ca017c059001e01740f680a5005e1f140dc8af2805f003c5528af5072200ba052c73900c61ed43ff405980c61834167805d00c6016455e8157040601c40f285ed14aa2f140cc817712061d9c423839310822d640da859d2016029411a846880bb017410482730fd61f24168800f00b22a8c5798a81155e003c4ad895f0b4e089430f90af078e186400789cf066e1ce456f85310276029c450946d1525017610482730fd61f24168800f00b22bcc56a8aaf001e169c17c8adf0866273c117805c85f3003c4b6876b139e251405188cd20462b2a104c2730fd60b441048ffb001e169c57989cf150208949358adf155e0cdc1e3813b11420cb41f442099ff609cc3f5820905a3018c3068273059f1fac254427380c60eea0abc60d157e0f2c01240d989660c0425a40ab9636003c53d409793ae003c4de40638ff61fcc30684c50ff61fe43f980590c1a018c0ab800b004a1e345788aa309ba1de4050809701463fec54986bd084a2b2c56a869b08163f02031c7f30c1a009457987f30c1a00943fc8af10fe6183401287f907f60ff41fb805900c62b544e7834909f624bc42e80d9015610c400540d9955e257c4e7895b0b4e538c4cb8a8109862a4c3b5913d066a2b7c3ca8f7b0a1a4e72031c7f30c1a00943fd87f907f60ff41fb80591b4609cc757806301b109ce6d187a70b4e0b3c93589cf155e2b2c54084c306a62b7c0f783bd29ed036626e800a8157181429f82f90b3e17bc1398ff3260e118497b92d9060a4d143e640639b4617c42cf80d9209a4b641e0926b01563eb422b876900c5016602c84d7157a135c1a082d107fa1fcc3fc815700160e1426ec43115e1135e26b87eb09b1135e26b83ba89b3183401244d78c1a1fcc01243cb8fd630e21a0c34100b20f2c55e4469941a06640f281af178a11a448181771b46211c5cc900a87970d041e54385871a0e12267c1e516210d0616883f707fa1fcc26784d70c1a00949208aa307260d0454944d7871a1834012895b12be538c51b44cf8c1a1fcc01287f907fa0fdc168838d139e2a045798aa3077e2abc26192f3093a0bec73244c5804a2bba218caa3146e10c457944c395e61f7455744c1a9a23b241b38e7e895b35a475f82a31cf9127675c8dcd026635b21dec1030ae60ef220acd6b1052372a168c05905a22af416883cb8c1a1a5c01243858b4e46da168c7f30ff20fec1fe83f70c1a00945518af115e61e9c3a1849d146e44e4005859f0bde0f2c540924124aa49045788aa30f4e44e4005895f077e40cc0d582f705a20e1420a930487970f2c5574419a482106224ec5a713e911a66118abd08d22832206c73515bd016602c83e30d810d2656a8c3f155d07b60078a3682cf003c1998337137d016602c87eb02ce003c579416780b21f240f68167098611f42d3822523220d2487392a31ff6003c5578adf15aa0d4c5658ba123350d261c68225001e2abc4e783c7066e0fa4450813b0c322b7a0b3c0590fd61f240f6800f09862a042d3800f08fa08247fd822f21ce2b5430f8aaf15e62b2c28a816715bd08260078af3001e2abc21989ce83db003c2618a3700b21f143f58af303722a040078af3155e07b41c88aa283db003c0f59533139d07ae3d583c707c612040078337276a204c4ef88a50ae60d4c42081ab07b642942568aca8373003c1e48aa3072213043bd8ae70b7212748264059801e2bc2017c3c90332003c4b1896126360d241f585630f2e1e642d985b70b7207ac0f688a111462294104901928ba1f5c461884128962b843888713037203fc02c802f1fd650b440a8acd081a2b5a261c7fb00e513061e4839102f61dec2dc8208895f3b9476281391ae912ae09881371a8904d609a8db08953009455e449d82e2082224dcab51386138c559407f959601fc51b449989ee2812246c423144d121e27184f9184d120661b847d801e2bba10bc1a5042d017e02f907120e511e637786230de5119e0a7923688c727340078a0a88bf17148d3445b9866003c574444da51214d20e8c271072629520e0c1d10382163a10fd13f043d10ee6d5838681cb012c02984ba81c3038400180e480d30314091906300d2048a145c28b116910be363920f298910ae22f905288471ba450b44138b2e406a1d8c3c7155d0d4e577871515bd0c5ea028aa907962b02168c1ab0702092c495806b04390b3e2d382cf24d60062167c5a729c649ac32442cd8bda545a144c3d104a349041a0423185de372a0d0c01f077d035e11183a107a2092c0d1821d0b46279406b4025804a068400f8200841b1de4537420185ba0efa0fdc00f185d07860b482008397003c50641a1804a067616e83b681f703a449f819d034209ba075c0850419035e111819f211d02b6a58821c804b009405680d717722e245d78177098a0b345c940d7804a02b407581cb01f62f8406b83b517cd035e06b82cd177d035e0bc800b01ae)) (q (ReplayFast.packedGroup 6 0x221c07d893f030a0574159810b0dbe2ca4272819a8327064c60a822394e2124c5f4419380ba203c0c991051826082e52981fd821a2efa0c9c05d162a050651d8493161504360c9810c80d7002c0a0806b0fda47945f49105177d0506005805d1616135458a409f803a11d2044c8eb0c2501ae005805d00d605f48f295050c4901ae035805d0bc202245e08b0d220a2fac03b83d30f4220ac8ae4089813e07f403585e1079e022403b87a122ba462439a8bbc8113027c044800a813f178403581fd079e050403b87a1013e45720a0c1fd0282002a0fec00b0b26178430988e7101a01740fe95052251041602e8b3a80fb1cd452f406b80d61fc403e40898b260412035c00b011201f40bc81e50fda01ac3338bbe80d701ac5e041fd80ba2c242968b16811301f43f6800b00fa022426a8fd111ce2394406834d112a2f940fb83430b5a2f9a044c00b09aa022452741cb86c6389203ec00b00fa072c8f28bbe839701f40bcc05d162901f6005807d0283441426a8be880fb164c02e8b0b167a47b459d83b5003e2c1202ec01900ba082a03dc5e10bc901c6278925e80bb0064007898b02f2072c038814103d2006403d800f00ba10cc1a9405d82f2072c03881e90032003c583805d02ea308a038c07b02f2168c0a081e90032178400781cb183e13fc22292ab11ce2c1c5ca834d18461bfc0fe8cab0bea033c0b885090aae30ac2048f2d00e201f49c18b5882f305e40f487b9001e006426a8bc4839705e400c81ca841b140c24c414183d2006403d85e1001e05e45068c37073a239c1a6880d041a2f1426a8cab160e30bc0b88c230a7e168c6c985f504c21dd42ab9129083e01743c28019001e26344c5807b0c1a12fc86a87290d1e115c9c18019001e307c5068c3702822d62106c019001e05e45068c37073a239c406834d131a262c0f4807b033e182c2f083db178a13546558b07185e05c4611853f0b4602141308d93183e1dd40a0912916b201741d1827d04ee50d43c282f7122200840f881210689050619a839d11e220d447488bf0a0600642f0800f0b321a6c03e820d028243a42278711184630ac21691f0841b183c27e869b11d505e6a97807a820b304c5df844b0e3502b635e85a9284101ae26a8c12803301ec00c80d7001617840be839f1fa1006603d94ab044622242ea85d303c6067c1e8821d0b7a49041d0824b0bc2183400c87f7037a3acc17b800b1fa2239c1a689fd00d6041420c9475015a0ffc2bd934902e21c3c0fe900903ae033c31b8045008e1aeca45875d168501ae111819f07a209ac92083a104960ffc0b881db0efe267c9a4401980f6088c0cf83d1043a16f492083a1049601ac912801880d7178403d800b1fa2239c1a6806b02e20ffa035c223033e0f4410e83a124820bdc0358eb311121754135824b03b6075c2d49349201240cc31b864b052a1ad43bf804529162d2203dc179001e01ec2628179088501ee03d817982f20ff41fd826c82f305e410681770bc204341cfc8e7069a0ffa1a4cfd320110d161c4857b049617dc28590010ca20c6c16c834882f3135c0bc85e1041a0434473834d177e207c1da8b8882f308340bc85c917cd05e61ea820d021a23a442083d902f205dc24988dd08f61be4580877500162d445fd81ab04ee0e7c2fa8381071215ec92b417988420f64106859b07f208340bc800b177e05c408688e7101a166c48e91290eea12a45e7834502ea403a1a2c5e1179e2ecc0ba85f517a62f241a2855c89af12a44fe44218c1a1ff21fcc273177d01e603c83350f5d0f6610684a913fa124c500426984d2124c60a4269821a239c406834d0b3617845e18179123a09cc40f92132252002c5e88171171a033c3ba85f502ea157437f85091796102445e8bd682f305e45df420d94a609a43f68a6f03d2293c25482690fda0f6410681ab0f421fc44dd8b0727fa178430687a912aa29b452e839d0bea05d4473834d101a32ac0fe91290f7a033c1b286df287210841fe83fb124e1052106c00b02fa0834312426994a6137413484d703d22c1c52e8bb314be13b495583f889af29b47f683f9876a2912134c4d709ba29c45278a6f0f5607a458381ab07a217844aa895314ba17d40ba8a590b3213fc477946304e6066c95588e511ce1dd41af81710dbe291444a834d0aba0ecc6c981fd0842107c165857b019e106418183f9224609a226ec4a91375135e0058a53149e13560be86a2898b124c5fa44a9a1fe183431881e309520434473834d0bc2425c03d44a9801e43fc52a4469821a239c1a6849312063042167c599059d112618483071c7d074614281d08867219c219423d85de08f2103c02f0dc906ee17781ba8157002c05541058c9e081a081c103020910e631a85c088030234893413f827e1002219c08509a910c62a28646847b2d9c11e4425844252a207cc18301f10a5632582948233125c22440198242006408c43f7aa5e2a021e6c3cd03f90fa6590910518750f361a688e7021a29521e4c4f114050c061e4830087971bfc078852308bd0f063938438815b067c0569108877b2a140078b22870b003c5574353960e308a11ac23517710d2681283070db2462c1c44341910a2a020bcc59302f10cb658e800f14f90c160178c348603228448d901910ba16cc2d892ee82f305e413942f9aa5e273a168d1051641) (q (ReplayFast.packedGroup 6 0x210437181571c4101f603b8609005e02141fd83d303ee0a34125915d030601f4a5585a3021203b407880e70bf62494140932102da00a2084c08503ee060c03e85a30016164403b83d322ba0a34a55822d005e0c540ae84db02122cdc5f0891f15d504260338108804f005401381690875045e08b81e6810b0ed4042411b8b46419c93193310c5503f64e7805d1451035608d80fc810b00bc04280d5025205e45764129810a034206ac08519260f4c03b915d01aa021441c806713a21c441648a8281a3019c5784085805e03440bc80d101aa1fc441c806717c2019c2f69309181628a46488b3714d6065485c90ad18c2211c00581751082021462740d187fa03441e8825101a9034609480d110720352068c12907ae01dc8ae87110e6a034457541058a3622ea06ac3fd01aa00bc0b18a9301ab0354082817881ab00bc08280d50326066c0a08aeb07820f440d5821d01fe22240f18739139e2bc41fd82dd155e177c9cc87a928c62394473880d0f7a2bcc4ac8aa312ba2b7c1c9877709da526c38c871719ba5214247419b820a04a20c9c1050ff9035606a8a36820b0354017819300ce066c5148c0b03d2324c0828be08337019c0da41938fe20fec13680d5146e273c03b93710e221cd403d83351d6e0e4c55140d581aa2a4c033802f16e9035601783cf01a904a65758af1155e2a0457e8af281ab064c03380251452068c1fd860903ee0a343d087f119220cd466b807702524574a45831501a9064e1fd824b03462bac4e78af112be2abc2ef819315e6221454085bd11120874a3a81bd1596002c27f810982122a8a0c9c5df07f61e840dc8a8100ee45748c4840c81ab098c3b280d503b601142d4932480f701ec574412982521af20bcc067004905ce4428af282af055c03f416380ce2dd20abc91915a905062cd8aea821b01740124079946e01e4577410b89f2140c569410995e2422c55740b1895a02c46b182a91d1104162f6867282074c7439740fb96ea017454940d1939e2a042648ade816312b414e829b1ae101ee56e8a7f09922732038c4eb0a062722033c071020a019c3f8807b00e2040a033c07100ba019c59d407d87a601dc058915c80cf01ec0f4807100ce01ac29f8c65220a326c1e9807d0b4601dc8ae80b1160e28b203ec07100f6325c0338c6509ee29bc8688be680f7304c038c07d00f6019c068806b0b4601745858b270f5207a458393e113b62c144688b250b3201c4278827328c62394473819b02e21dd41af8895069a1b7c28b855b0766484c833869c81a301f403d810a80fb05e403dc07d00f6019c1d0910303ca01ac06887f118ce2c1c51788d1045a3154167888681a301ac2d1910303ca14fc06880770f420f4c3f380b101f61e045838a2a81f7440c06885e11432462439a8c5a81a332643c08c6680fb01ec881807d0fe2088a03ec07b03ca019c0ab8781179e043452e407b80fa034403387f103460e8403585a303ca26044c28bfb089601ec1e793e114022e4c116893f01f3042407382d70ead034603e806701a102c614687a10c12068c46880b081a30e8403585a317f6303c03d84f7140251ac11689c111cd01f60f2820a80cf01f460980670fe203ea033c06700fa304a033c07d01f230540b181e500ce043403e806b0bea17840688a530eea0f3c1d08379123205c45fc88d51fe223ba07dc0f902c60794033810d00fa01ac2fa8c0f14a60f3c1ce83a127c60de207cc07d177d03460f285e10f4e50cc16681ff125e24e42b290191a9a5154102408583321b1203ec08500fa01ac2d180770c1217d429f83a103461e841e981f7051a45741bc908d123202c639a948880fb021403e816300ce01dc2f08be709261e841e9915d23121472042c07d0206058a03ec1632206019c035817500fa02142d180fb0b321fc462a4085a2061fc41348a7080fb01ac033817500fa168c07d808524ce1dd41ce8d930c22239a03ec06b00ce05d40b191030a8e178411180770162124c0a083c30f4245748c4807c8163019c0b191030446017403585f50c1201dc49281750f5207942a385e10f420f4c8c4915d02e623bc27f859911ca239c95582d304e603eca318895069a05c43ba92130aba034420f83fb0afa19741e9860904964d24119834301f21a441d98651194e1d8c058887482e71cd45e3416380ba2c5402e8b3b021601ac2d1805d02ea0dd407d4103a20a326a042c0fb2252499c49c8d4d0739019e04287f1010a01ac29f80670b46058c50089810205058e03585a30a7e058c51689ab02074544081416380d6168c29f817501f6166450881038c12068c14687a10a6d019e0338c1314a6017440781fc80cf0214085815700ce29bc2498be680cf017403585f50c1201dc492806b02ea0f4c03381031421019e3d080770bea17842cc860f04e6518c47288e702e21dd444a834d101a15746c985ad083e15f41a193fd00cd055e02e880f14da11a45f241418bc2438453681630c1e2962081c48b18a229644c9898f289e166c0cc815727ae311c1399145006a05cc081410b80ba0502042c06b0326168c0428a2f193626c460a915118aa166407dd4630f7609ca042c06b0842064c90f808514022604291822d0742068c07d893f02120572042c06b0842064c90f80850bea01748828b3b12ca276c8a88523045a2c942cc83a10346) (ReplayFast.packedGroup 6 0x352079c0f301a90bce17980d485b30b6406a426785ba099a191c6ff01a90b6e16e82da86070c0c06a40e781ce0352076c0ed01a903c607880d485ef11f417b8323064e2cd400c8b1e864f0174012805d0b76116a191c2f708fa13643f98c3685ef11f455d8019005e2ba2178cf851cae0d9c78342e794b622ba118c2311df23bfc1ac8efa85af01f416e800f16ae0ce402e91968333066420c421f8332087a075c19901d50b4e0cc841681a7066406942cf83320c8a166c199080d0b260cc953084df066413742b3833217a2149c19908010a360cc84a6851306644b442838332109213ec199249109ce0cc913e823f066408f427183321ab2136c199275509ae0cc944c84d30664355426583323e02131c1991b55041e0cc810684c30664358425f83321e7a12cc199122109460cc86508053066401441bf9e6606fc1ac8e5c80a306240c68051219d019e033825106c20c9a128ced506ce3a02033c0671c71092e07c83ba849309c45ac4243847a33fc69b835d1a5108f611e88911a0508f61aa83631a6108d611a8e0f06ba380a11ac35506c63822119cd2321e23322118c2311eb60d547ab423186c60d747a9422d84623ada115c22b045a0d5c11e8e46845b24a46f4422b92160b8c17483571bed0896422822b06ae0892111c223045a3e441af8fb2845b088c1b283571f3d08ae7b58e0705c23d52112c90b1c99088e73b8e6306b239aa106c02f17c1007e03e801f01a9068603e81a101a9082e78a8f2f06b23c82102c20b040a083427184ed18bd0836246820b8dc2082c27584ef1429082e3708a130a06315a102cc73084613e462c41ff9e6a0bbc6f141fd9e9a37b20dec6fd01a906e60dc81bd131507de2cd83911b09079e7e88fcd0825078e0d1838a83970964a1d41bd801e256a0dcc02f0032268a0dac199049247d20cdc00f154506660cc802f1349066600c895f001e26320cacf011e1a0d7c71d419397e22fb42058bee82c7120c36684b282b309647e5410b8602436a06aca9d01aa009454e800f172a1fcc08540d5953a003c06a410b953a003c5ca8019175d035600c8b94819708ec10e401ba3fa068c3d6816307ba006a036cc21001e2b4200dc7ad22ba1e84304801b086e068c996841b0b4647f403c802f03261fa43f680d70bee14fc86a9309074a101430d84070c5624643b9829508ae114c7c180d505e21334065806c81ab035c3d08609003610dc3d691fd00f21fa40d1932d080a106c8ae861b052a3e0c29f85a321aa17dc315845308ae1dcc48c83a5080e4c2401781930fda4a3c064806d80da0ee48db406d8b4617dc03c83af02360db40e281590f8e01b406a820d1869035606a8e871ba23ab412f8ee080db0564007817500da1e94002406d89f6042c568401b872a01e429f85a321aa1e8430481a3086210fca44806d00360f7c380821d09a207148198558803714fc2d190d500f210fc03687a10c123fbc00d81a3291210c48fe87e90bee036c01781930f5a1fb498483a5080a0f749b8811b0c560e2438881c503ea0bc499084a3093e05640ca92870d3601ce0398c1e832b2d64007817514e62a3c2648a8c83271fa43f68480830f17dc3c3862f083e19f20bcc38517e905d600789ce82c7193431d944482af03a409dc485048503fe3d1863f20260e1a03cc5a30a7e068c3d186430c8218cc06b85f700f20e841d1811b01fe10d42c7843d0f8a15643158185210a00a424285f70a7e1f043e380bd0bae032418183b681ff1f142fb80790746046c2ac88ad03921f1c33f8283199e334c64f8cf319b21994173407985061e8c0d1863f070e404c03c40fb9606202206bc18700f31f142ac406b871e2a4a033c1cb1c5d00661fd8067003e01f400c80670fda04ea00cc3fd051201ac00c80670fda2bcc03581ab07a20064033860d0fee43fc1fe821d01f62bbc4e780ff00f2006403e922901ae03fc090800b176a007c54d413b846a2e4a035c06700d601f400f8a9c82530d74740406b80ce1fdc03e80670fda01ac00f860d02760992035c3cf00ce0ff403585a3110e06140d185f71d660ebc03e806b0bee22c41fe801f29162d02033c067025104ee09d8b40825304a4578413b80ba29142fe8b0482531ed407cc07d077d03463379016810b166c2cc8a3480fb01f40428129004901f6042807d0fee019a042c225010a01f43fb812921fe03e40688af081f30fec1e7824b010a43fc03e87f7025208b446881a315e22a8c2618a8112be2abc2258acb0bbe07bc07c893f001604ec36787790bfd04ee03e87f707f61e3400587791f4d04a63f8807c82133d0c7bc828705220a4c7938da1057a3eba068ca3709862a0480e8aae80fb0ed4068807d005e009457540d180ce2bc406890ff0109034603e80d10bbe019c1a08af281a3019c557407d80fa00bc64980d100fb021487f807d005e0424094822517c200bc1e98c0b0f5207a42f683fb036a05dc59b90b90276210c07f8895072d04a6084807d00ce2a8c1fd802f155e28dc0a090ad00161ea42ef83d3248e518ca308aef0eea1b8c310902915aa15f4115410980fa00bc084822518162f842f68a6b0d9642b40bb800b16ea32446558393109a1b9c49d859d187e313c0ba8c60821301f401780671546177c55787a9146e0504856800b15020664923946311d251845498aef0eea))))) (q (q (q (ReplayFast.packedGroup 6 0x3201bc38d0a66000c08d8f190e7e3c6c006c00d051e0c24777400d861e387c18683091e223bbc1f2805e80070e341b18355001a046c3c88661000602bc01b803f01c23d5c29982990e7e4a7c7d0886110b60c3c81c887d1c4623d4007907281c3046c1658302807f0e3400180af001a046c3c8835506c6362c7b680370cc201f414c929f10c240e401f814d102e038400788f51c45053601781331d9204c46cd40e18cc20a6494f8861207200dc03e802f102e003c1f280e11d923e6424a82471f3900fe3308299253e218481c8037024a205c00780e111ea3b2424a8e23029a3e72001c00d00fa0eec1b18355001a046c3c8838d0a660bd41188299000600fc36389eb0cc208f43da86eb0e8e3e743e087c9017a03dc0a98ec8807f19844828909208240ac05c92a11c4631146cd4003801a046c3c8838d05ea08c436385330532198403e848b07761ed4001899a801b0d541b1838d007e14cc17682df1f3e00347ab403f86aa0d8c1c6803f1ed906ce0d9836306aa34ca0d9cd0506b233f2057c2350451019669c835d1a0100fe175823480473c3c011811b007e14cc8eb82eb017e380a01fc11b073a475a011cf951e1e19946c581b91f220a1c7c5803f0922008c1538909103640ac81a88811f8a06cc20782851b2e110402182a31de614cc032939b0e8e02bc09281c3059e0cfc14ec00f0537022c540428780463e447ca8f0f0cca14cc3a382870536380c17a82310d8e3f54001c905121241048158fc50006090214dc495253e40b415342878a663c3c1428287053a0a6c7798f8f1b2e1a3423242a3892200fc15182a788f21d1c7b342a3921240ac7e282871ecd07960f285e1069e066a150c2d906350a7e0a78302852f337c66d835719850a567b08def092e3d72146cf29051a0a9c1508f04851b3c7c14e8f6e845337741ac8de08263070c11d412f839207140b0412b826204ac6a54127825e049a09acdb3027204d20cac195045239441ae8e5a84530d6c2bb42118452084213fc36b08e109e62608e2d1c7107ce14f81f305463c0a137c183048504a676a81291d8d09a63b79012816b00e403e90770a9222e441780e3001e02d46164267a6fe0e9a12fcb59011629ca12dc36d06d60c6a127c24f1c863cbc1b28f20849f093c73a83631cd1093e1b083671f55089e113831e845308a4795835f1e2108a61b3835b1f31084672f8e4106ba39c20f9c2a9053d061e0c38f2f1e2a0d7c7214187830e3e741ad8e7483df1c9c12d41bd859a15620c3c35d06ce39820b9d2d709f20f220abcab5011629e208dc07d0f8e0eea085c10b184e13bc504410b8a0613ac50340eb8336479405a40db81162aea050cd591af5022e1c2819b01160d1c0f6408b87c60eec045822f070a07bc1e280a1001e0f8c4e7834b09010286045822f001e06e40509309058e05cc2ec85db0bba2b9c56a85a300f209a406d40a1845e0e140cd806b02160f140078af3003621cc050406b801e01aa050c00f15cd022e117800f0fd203ac10880a1011605cc2ed8ae6811717dc08d80d700f2168c0de822f070a0f1400783e3037205cc2ee82d722a203c41c983b30a46055c0c394bf0ba2120c1cd82510f8a07cc0458294814308440de80eb0fd208bc10183e3037200bc1d180a1058e4afc359825d05e60bec1148173049e06141f3424fa09e4ef4a5d4173845e0e140078172845309ac08b875529cd03ae00787e915e60f8c1c2819d037a08bc00781b9110a27a42ed85dd139e2b9c56a84ff01d62b2a113c3730639087e54c819a84230f8c0ce420d8a524eba0cdc20d033600645e241f391f20c0a0aec6550d060a5c34f41278fb636cc0938dfc81cb2fcc0078aac811b067407483e10226091407882f305fa02340ee85c50ba6039425d827304b2493483340e9a1fe03a2077c5d303b903a600e802f100501be4908f8905d2380200ec01d075e077200ec01d0fee067200ec06f003a148c08980ef048a0c2404682730626087c12c85c50ba609e419c83010965023607481f3288101be2918245022603bc037802103e60a32037c01d0e42044c16d83db06310076291811301de0914046806f044e0072037c52302ba03a4037401d8a46091408980ef011a007411480e9042201ba114c523022600740ae821184522002077c04b008a056a046c30104ce19bc3b0406f842e093a00ec52302260c8c00e87250ec219c41a2401d81de03a425884a50ea2091433a86f504be0c041398113076e08443ef81130a460914137801d011a01bc8cc824e8423044c29182450c160abc0af82110fbe09bc2eb827f0a860aca1dbd143043d0c8e089852302b601141a687250cae1d8415783018cea099c191426f8c163cf4122802904de014c25a42d7805e01b45598ad915422a2c18090de834f120400c81a681ab0b5c06a42dd85ba49fa1dad13301a90ece32980d480fb01f406a43af8796035206cc0d901a90e9616e916485a70b4c06a43a185ba514a1cfc2dd107500c601880d4873b0b749a8439785ba500a1cac2dd20850e4e91880d486f30b7482e437585ba47521a9c2dd2441044616e8110827f04fc06a426584ca03521a6c2dd24150d1616e92cc86870b74937434185ba488a19cc2dd205d0cd616e8b3e85fb0bf406a42ff85fe035212ec25d01a90c9e16e909085f70bec06a42f585ea) (ReplayFast.packedGroup 6 0x29520a4c02f07f642f41c6819b005e28dc5758abd10e6079c1e18a8103560fbc98c411187f619b43358637005e049c0a483a70d5e0ad440188050f920f74088414987f6049c336866b0c561f241dd412783f62b9a088c55d1aaa404c1f940db81b60bda032c0651a55042e0b0815b022608da07cc02f12fa03e203dcc9108c601ec0078c2909922c7a066c2391c6101c6038800f0215020e1b1835902a501be037836506ae3db2037ce5b06b23942026c06f06ca242c723403d807a38241ab8e0e807b0d941af8e0280733e2472c835f1ed500ce70c805f033600e4026890b05c6134c7088e17007a0d9442280331a9e0db46f2829101063854064c2bb0729013602f80391c32066c6f989211b6e0d7c1b28de9108a00cc064839506da0132064c2bb055a013201cc19b05c20bbc01c40c5833600bc053817e80733d940628e4d072e00e442283591eaa05a44ba804f1c321b5c0c881c7219e080201cce191ebe00cc01c8d8e818b38647af836506be3d647aa80331b1e00e41ca8f6306da42dc1738f36807300e414282bb055a3d8c0418f36817f0e8c017823b04ad02ee06280bb025502e60649006816b0c748288318814f479461a400b8016274a00cc04b01160062036cca115ed00c624d803100ba121c036409395c6274c2718ad8811f15ec2c4846f222901f60188c1d00a713fc60c404b8016283a022c1e3074d006600589dc802f002c507800f13a5002e005817500322832005c02f0f9e00944e540098016014c29f91950b96150c2a285830b7e00bc0cd8e1920ce01f417d811b148e12e42309009032200241568ff904760a5a004c0170a8a14fc00580531c3206442a19009232a0bec2e585bf023612e42308181148e0ed403e819b005e19ec12285830aea00240ec82390f1e080c05382f71006186c6a04009802e002c70c82f300120bec08d81810b9614fc8ca85bf148e419c142807d005e122c11d8ceb19a233b43a286550d06049a00bc5450a7e002c02980170322150c804819b1992347c1af87c51a4d005e005853f232a386417d85cb0b7e0ed403e802f1009002e0058017016a01140258353022200cc0cd80b9029202fc6568365197d012e122800b016a01142bf8575057a11b4179808f0012046c0c5802f00fa005c2e785cb0a8a160c0a88093005203340258247059208e2025c02f0236012a047c5cf0b961514047814b019a00a20a8c07d0476012a05ac5750afe11cc00b800b088200dc17980090b02046c03e819b0a8615141dd90090f6a025405380b50d8e04620a4c0b9199a0d946a140bf8dbe0bbc05c8cc906ca349a05accad197e0d7c65a40a7999a350c1af8d2e812b34f4665835f1a59012e6588ced19ce125c05a400b8afe15d4005814908e5002e005857f0aea0af423681512a720bea005c2450a7e15142bf85750376059c0258fe1073e0b741ba866f08e602540538029031e02fc00481c3001606720e1c21505c608ca0b3c1bb02ce146428d82450b96150c2bf85bf0aea12ec0888343008a11cc13086f701f303e440240b58a7e32c46738cf1198602dc05a41bb8b9616fc17d811b097506be55c89cb066e32420b3c5cb0afe16fc2ba84b3096a11bc236834d05fd054e7878cfd000505360a68ac309fe271a0a6c4f909e2271209ad23f15d501c609a807109de2b6a09ac071139504c6020804903ad04b6441821704f9026604c8293020d009e010802682570b94181412785c610ba055ca2508fe02aa092c2d9051102be2018ebd1c3a04b46b74057824e015c092812b1aa500160938005025602bc6a94127824e04d2092c0af0fb6015a02fc201024a017c1c6839f03360d043e5833502620892092c12500be04c61a9801312de0e341bc9029079e0672092c6df00be0e7c0cd83410cf20cd411540e1957a035602e8c3480bf017c4864083847e21bc470886d10461a0c02d8659088e18a434f862d0105017e1fd890d07fa0e7c02f822d1da102e665b885f1a6902be3ed84aa80bf1f2c100404d85c607fc0fe8df106fa352201bc1a1033900ce15c95428063282402e89c2801b003c1c88a36800f07441244003800e067400183fd1cfd001e0018f1d005e0e346c5811b1e32197400680af05ea14cc11880070e721d1c39f874504163c6c78b804d1e2600c46bd8033006e21fc43d9035208202e470f81471126132c245844c806f1d1478b804d1e2635ec01982a50e7e3c6c03e838d1cfe054c11d81af006e0c5470f80b9025a4b2a01bc07d0582059c06a8a88806301f40188036800f0e3400680af05ea08c42998d8b00063c7408d8f190cba01f40178007071e0a946bd805f067e049401b405f8d8e21ec43e904111c602e4376841d1c3d001e1c682f5046214cc78e811b1e3219740038eef02363c6402f89051036410444080b90676387c1f283111e21001e08d8f190d8e017c48290792082001c120405f82363c6403e86c11fa9003608d80cf001a0c0a01fc65d092a4b2401dcca3120900de0988e7e801b000c08d8f1900fa3c74017838d1b1614cc01b800d1e3600ec78b803f00be206c440833f024a04cc73f81311af5017e3618f1d0cba362c37681bb0916125478989f3041500fe1c68533001e022c1c88e7f08fa1d7c1058137150228dc11089ce8077046c78c86c30cba01f401d870911f900361c685330006)) (q (ReplayFast.packedGroup 6 0x1052025c161001e009402580530679016e01982fb005e068400488030ebe0af401f823702c20aec9f7904f28ae016c007802500be2fbc02581930b55016e017823702c2066c4e78415067a00340b98ab2807f068415e82bb00120ac49c185a3097a0f0c01c803d85362af201cc19b001e009401c817d0079002606087e50fc21d4c019825d05760ac401682fb02360af40d0802f100a03443e287c900120e240dc857d0b16098c0d1846f24ae04ec8ca4009804606e406086870c1200cc0d0802f0ea620143e480d100121f943f0807704ba0ac4179838304c600fc2eb80c3016900fe0638318805b06841dd80330f821f14016804f29220ac4011807502360bcc0d081b9007e1b5c0c6816500b61d4c359934f070e10e41444061882a002a02dc02f00b500fe016804f29220ac40118075034200bc01f81a300b742f41c3403f80661f043e2802d009e5244158802300ea046c17981a10ea61fa43598171037200bc0d18381269e0e1c1e182890872519401c8aeb024e00ee56a914100e500e60078025021a143c590402d83420eec3e281a1005a0aec1d381a30076018406b87e90072003c012810d014e00f6590874917e100e60d08abd034200b415d83a7034600ec3f4806101ae00cc83382fb28ae1d7c1c682f3057a2b5401c803d001600fc5558a870662290201fc02f15d613e42ca8e05075237ba01ec08b005e05841108a7d150a29d4a5d8254807300b41c682bb20ce00cc17d81a1074e068c01d945700c2035c3f48ad501161ed43af802b02360bcc15e81b9033600bc01e8039007e0f0c02d800b01560adc2f18a7d150a095453a405b826604dc6d4403f805e2bac4398126807b00ec3af803d016e125414a403d807600f4413882f2082206c01f403b85761af4004803a807f1ce43af875308f2125c24a8f5d256a3efa01ec24d0d3203740718497092a025401d875f1efe04cc6bf403b85764ae4056402d806a00b40cd80330236092c3e2822305e6248c36382fb007a02dc3da82bd0342008c01788030e721d7c3a9805b05621a3483386bb00d6110401f811900763ea202dc19b00b601ac006934f2705016e05b819b0236088c01f803b043604247a18a911f6900b6016917b005a06840868abc805b00cc12587c5005a0684017804d00b501be02f8a7715822be40cb405f833607a402f8b1b1fa23fc482b405f833647943a4405b833600bc61a8abd1642124c062855914a901363f48c3507d22af201dc6c70cba0d7c375803b1cd900fe05b8f951f1a00fc7c9403584961f140dc87c100461e6c136402d85f6046c17982bd033600f41118923016e1b1c16a887510ee21e48209035104240e440d8035009a35747378e53005a04cc4f780df1cce122c24a842b1cd101360cd811b04460bcc49186c705f600f405b82bd00de016c1ac8d5b054a00b4099804c80b7086c016813301be122c24a8497073210ac739403583360bcc49182fb007a02dc08d8223057a27b401a805f00de0d941ab8d9b1f360a9409981b120ce0204158805b1e7d017e0cd82fb007a00d408d822305e6248c36380b7057a017c10d8f791f5204cc06f848b092a10ac1cc405f806a02dc15e819b06be3d9c7c58d9720ce04cc142804d81ba003c82f40338342008c0cd80c927ba0e84193837500be1f1c009803312de088c01e82ef00de1afa019c05f03362114019804c807b00f4155406583660192011c1a1004501fe11b80028047020c0d1807f0046003c081866d0cd619bc0cd802f00ce022411c84e701f21d7c12783bb0fd225f40128b2101d6479460d40f9801e03e4088c0c5164102263378103033619ac03f8d8b004618dc086870107be01dc8ae83150691020e03f8023001e040c335866f005e03840a4407f8046040c335866f0c6e066c017807f011208dc80980038252020c74783550366000a044c111021901fe0b88023001e19b433586370c6a06e403f827107761f243f4862b004a043410491c1164101fe011802f1006201400d80a702fd008e0818637005e2af40458a81011204d4011808902e200bc5758abd020619b4335866f0c6e18d40dc819b04e21abc1dd807315261f243f4862b024e450456a945703c214cc19283310726002a011c089157a022c54081030cd619bc31b86350372066c006801102961d7c13886af07764a1454987b500fe36746d08d7d20260d74011414b805e04d64018111a02645ea044c103005e022409a8803217a044209ac02f15d6040c336866b0cd219bc31b86350372066c3af8271049e0eec03984e50f9213c456f8fe515a9022655e808b150200bc57581030cda19ac33786370c6a06e40cd869901121d7c138824f077601cc27f84e50fd2002c1418ade8113022c540802f15d6200c06d80f9097e54bc0938711139e164c2ed8337026a0222088c0770cd619bc31b819b1b1605240d593a9022105260cd802f046e019a088c1ab22ea0f7c80484511fa5040e335866f0c6e18d40dc83fb0222040c05381490ebe09c41dd87e9157a029c04583a3033600bc0398aeb15262a040a5952f0015052e19884ff05e2071475e4149871a0fec08880a7020600bc06d814901162bac540859303960be20a4cabd014f066c017800f01c2029c590410382220fec1c68637033600bc1d386af056a0524007817d0bce03845908c350206) (ReplayFast.packedGroup 6 0xd40ca8139030d00d60508d591b360d9c6ad402d8012004c0028003000e068401181b9033600bc1d3823b056a09e40088663005a1d7c3a987590d520eec12887c1006a06741ed82a0806b06e401a81230e3e06b42c5830b01a60e2a01ac227033a0b62016c1a1005e0052014c18d00c201bc29f90cf02ca1152004c02f0342002400ac035100500260d081a90eb21d4c3af8013000a000c00381a10046066c01788010f82005400483a7046e0afc359816104f2033c0b8829d00e62af461a8b210b3207e2004c0230342000c00280130ebe1d4c3ac802f10021f0400a8029039204bc0e2804902be0a740dc8009004d00a62ac829d004f2af40538c2e804301345fa4015837200541d382bf0d520944017802102b641f40b04021833a0bd407786dc802b06e415b4013800a068401181b9005e19143cd88010f8200b2004c185022d00160d085508007000c002876d20d100160d083bb0342001c0048003005e001400993ef004e016c9d44013800a001c01981a1033a002401f87c10f921f1c00181b9005e004c1a88039008600a400a80210475010e05e8074807f182c01f4015807206e400a802901ae015c8ab92be807309ec16080911d5e015a00ac0150042063402b402184ee026a00ac1b9032200a41f680568027001400380330342067400480030046066c80990090026015c2ac8021002a05b421480670f821f243e380070342008c0dc802f255208e42eb8059008600e412840438d521a1c25f88028073058c36d80f70605001600487c10f921f1c00180070342008c01780650ebe1fa4002816906a2015c01c86bb222a027c34681d7267a0f6c11c40398342001c00187c70f921f043af87e9000a05a402b816b02da00cc01181b904e2009c0ed805125520dfc1bd85d70db60cba002c033033a00bc804863f0ede0ddc013805b222600e402880431fee4aa411c8627021a18ac00581e10606433443585d7041e0012021c04308ca1042028cff903b6117495481c0807301bc02b402780c216a402b40098f921f1c0018007034206e4029819d006601943af80390c7e1dbc1bb8351004e014430581ab0c4e01bc03f846b001203b402a4009833a06e4004826a80ff182c2c780b308ba0994181815b00aa06d2037c0610f1501460a4806100a100e602980650fd21d4c0038033034206743e087c90006008c80990090026008400a816d00fe00e42738559001e022c35d842907262a04305806f0bad01fe001900902da001c80981a103ba0522037c63d0d16045424440658342008c0178803105a12fa029c7c10f921f1c0018007034206e4017819d0066474403280530292182c95f806f04ca09f403ac0b9060501be0b6863080b3182c3af8803217a01648ba4065800e4b02029c16911164afa01cc7c70006001c0d08023005e200c3af802706ee1aec88a868d00f24cf41e181b9056e00e455e4027833a068c27380a304d2009c181815b0616430a013c1a309ce05a40ce81b90013043c1324003800e068401181b90336092c3e387c50f921f041218065004e04ac4f580bd00121d4c3f4800300fe014c98686dd0ba606e40cd89eb04c600bc0ee80752162051418f810f078600a40b780391502022c554806f157101fe0cd812b13d6362c0dc8fc328ca014e1448263070e1dcc34682508007092c00487530f82066c00387c5048601943e480270f8e04ac05e8d8b004606e435480031f865194029400384961f1401380070f8e01fc3e087c90005014e128802d85121dca001c12b0336000c078819b0486019405e8467257d00260d0802f1006235c01181a1000e092c3e287c90f8201fc01387c7025600240cd824300ca02f44f58d8b037201d4139802d0d6a1a341608eaf02860a7c096402d84961f040cd80070f8a090c03287c9004e1f1c09580bd037227ac0d0807504e600bc4018d8b203e063403090cf08aa1f8c1f74009833601946c5802d0012014c03a40098d7a00b40308008805b1adc35e8061005901fe0cd824b0f8a001c01387c7037d009e0d0819d000e092c3e287c10f920684011807f0ee6066c6c581b905b2094434680ff004e4d3c0d1800900a101fe0dc812480eb066c017807e80c316a42d0818c80a301440a4405b82d6004c0d1805080af066c017823b00cd014e0dc819b13d6047a01fc19b005e08e46798ccf06c63382019c26f033500b60cd863f243a404c12140138356068c0a44009834a067c3c54007857a00240119067006600b401f875f011e0beca2b8007292200547f1804f0026092c0c190090f921fa40d1864506ee109c2d4911308de12242c285d703ea4314107810d00ad00fea4880151299001e0049491002a00b44a681a1000e00cc17d82bd005e1d7c085400780125244027906700660bec17981a1005e08ec08d819b074e001c7178ea91b963b4476680b70a3e329a004c02f03420024019825d05760ac401682fb057a066c401875f007e0434029805b00be0184840823a80c30584030405f801a2af202dd38303ae1c2c25e821300af015c0054053837205a436b82cd032100fe01781a10012200c3af803304ba0aec01682fb057a06e401f81690dae06440d185a303be09ac11c403f805e068400488030ebe00cc40087c90f8a4fbc15d82fb02360af40cd803f046e058402d941b0a12012c4e78abd001a))) (q (q (ReplayFast.packedGroup 6 0x66c0178035045d002e0078af3070a08bc009800105f6007c3e387c10f921f14001819b078e0a74a97801700160f6c0078015003a0a34012c277152500760e2837306da084200ac6d11526185c0e7811c8017182c0dc800b01e60b3a005c00f05f62b542ca838d006604c402180f6800f182c2a281f1042e051c0054001805e00940078aeb0062009400a87c700260c0c00f87c50f6a000c0cd802f005a200c0068001000e003c008819b001a093405285dd0c26239447388e911e2223442090ab06d20fac51b83c3001e00440cd800d011606dc2b5801d077a2ac40f783ab075a5214571401d801e0ec2003c08b001e00740038a3102022a12008c59b146d00262ee86150c26136c26f85910b3602144088a5e80031ce40cd800d0606003c017823b002e00ec02780110dae05a401e828500120fc475b8ebf1b923a9476088a9055a0ae405b8d4d1d2635a494694870002057201ec3a701521052004c331031a1ce40078009207a10542ca8eaf020a2b52004c303055a0ae4004803f0266371c6e98dd7007a371201fcd751ae2359c6b2803d8cba3f5436386831036531201dce2b1b6a38bc09983a70572355a016c01f0f8a000c01788030116003c0dc8a81005a06f4573402d801e2bcc0bc94010116003c540819b00d600b400b822101d2083401d402d833601ac1c6808b001e2a040cf8329005900c6012808b001e007c0cd802f0fd208bc01880db006b068c00d80190b262a04a9780fd03960e349d4806a80631f1c0098303004a08bc3f4808b001e007c3e087c90f8a066c017800d03da0504540848107be072c07e8031024e33bc1998a9302264cea012c01f005e00d401480250fd230d402e803980360442012c029003e30ec5fa8025021a0b4201ac029003e00bc01a80e514a201740f28b10806b007c0cd802f004e124c61a4031a4ca14fc0d59175011a0fd4a2c941a804f007c52a40158f8e004c181801f0336009c00a84c70053007c55e4015833600540bd81ec802b003c51b87c50f9205c41c2801f002a1fa4045800f033600bc5738aeb15e62a04a0d83c7123200749fa807309fe005a00ac00f005e05040cd83910f8a1f240b8808b003e0054a0d848115d62a040e5808d01f9009e3e281710ab2007c01380290fd21f140b88559003e000c017800f006200d400c8aeb006f003c7e888f12156087c54940358052007c3f480170116003c1fb403183460e8c83f8127005a0b1c00b402d8116003c017817915d62bcc54080730b26176c1e384ff240e1e548b040298f8a05c42ac801f033600bc401802d01b600a4045801915d62a042c9952f01fa072c984806a805b05f40bf4029803e1f142ac8026804706e401786f11005006600f81268027007c0ce400b899a1d82004cec11baa04cc6b940078fee2aa40ce808b075e077453a4005800a07a4267400580c629da001c00300120dac00380130ea61d7c00480050006068412587e906da096c129803d033a0bd4125800f004a009c19581e514aa04bc2ac400780261d4c014800700ee4572003c0290016006400987590ea61d7c00480050006001c0d08023021a182c0c181ab005a0ddc1d388c703a609fa016c36d0356067400b802f057e0e8c11d8219095e00b412d93ff05ea0cf422f807d012605341e380e4805b3b5c74c8e831db235b432e828a805300241b580028017068400c80130eb21d4c3af80090006001c01183bb06de0db41b587c90fd20c6c00b819d03060bd419080bb0016181c2848029057e07544634029805e08e419e849d0052003c0f580248053053418b832c801700bc11c90750096002c0ab833d09d213b4563401980261d643a9875f0012000c00381a1005e1acc1d381a30b520eec1b6837106d61f243e087e90306444c00c823906360c8405d907500d201b467140198d660dc41d381a30b52444c08686b3074e068c30583710b52163c22e86a70c4e0dac1b680190bae1e2418d819d001600bc17a8321041e127419e8093076200c200cc60b06e2068c2e5862704b621ac36d8869096d004e0048003034200bc401807700260dac8ae4015833605dc0bd8ae68027001c0d08207005e20143e4880300ee002401b81832572000c011882d00861a1c35a84410fc200140dc87350026174c0b681f526120dbc02c802908aa036400a823b040a38c476e8e871dc24d94772401580fe044c2bc82d2802700bc0d088030e6a001c10388050f9201dc004803703064ae40018023105a010c15f86870d6a1c44002932112320054095830f010e06840178805006e081c0038003004620b400280090e22200c3f087350f9201dc0c192b900864c8434386b512320054095830f26120dbc88d802908b211540094015805e20140c1880300ee1f2495c85d703c203c425084a3017e004e017823900f603e40388ae7019a532c76e4009834200bc00a81a1035200e43ac87530ebe00b40048013000a000c00381a1004600bc40087c90f8200640178239033609e40e48871015e02ec0228035007e01e40078026806b06e401a8250808b0e9407a403585b2171c01a403f8d52097c03c8331004d00e63ac87530ebe002400980050006001c0d08023005e06a4400810d0f921f0400580390d521a3434483db008900e630581b904a2067401ac1b903360b64181847728ca089c05e92371d56) (ReplayFast.packedGroup 4 0x22002c01f005e003c06a801f005e0014007832b027a07940134005803e00143f4801b001e0442002c00f002100060038001000a007c00680110fd200e2008c01f005e0084401400d803e00bc06a400b805e0382004c02f003e0382002c01f000e2af2000c0070002033c00f8029060a01742f080050799001e000800f001600440038af3003e004c017823b0116003c17d87c50372000c00483c3078e29d49208199203e010413380568013003c557822f001e1f1451b87ab03360e4408081f707d653442d98274800f000400980ed0372002c073826301e2004400782fb003e1f1c3e087c90f8a000c0cd802f001a200c14e8007028a053c052802307d622a46a6800915d5008e1e1944304b1001e07880ed01ce06e4003818904ca008c1d38066804709f49a3401180260bec00f81b9000600bc00880e701da098c01181b9046e05140a783df04b24d1c1d382810e01008e009801101da066c045800f05f61f14011945904ae2a02011c1b900ce09e41b58107150100460cd8013001a1fa4045800f05f6007c3e28003005e08ec016806704f20e9c1b682c50082008c196809714fe00440e5402d802600bc00f823b033600343f4808b001e0bec3e28049204251644388257146e06bc04b815914fd002e005801d801e007c3f480db0116)) (q (ReplayFast.packedGroup 3 0x3e004800500260004179801f000600bc00780150475003e00481ab00260004179801f0372000c11083a705260b12006c00900260004179801f00060a1430b811d039e0e9a004c1ab0026000417a82f3003e1f1c3e487b50372000c017821d04320c3c2e9873b034e1d84004952b03320c1c090802b001a0a1405883a7008e0274297400d801a3b9c7448ee91d3a07348329086801b00348978e8b1cf23a3407d9086801b216483c800d20923a82006c8631036216483c908710123a7a004c1ab043a49042af400780260004179801f0f82000c0178007037206ac1ef9175061e032c2248701074e02649bf4007803a) (q (ReplayFast.packedGroup 2 0x4c0008007035600348f9820f001e0c2409f800301ae088400b800b045e00dc00c4003801a00041848011050a00243e3801f00260bcc0028007035647cc1078003033600bc0658803074e017c3b081f302aa367c9408d7c80230014012800c801f0c1c7e9400d800a004c00082f30006003400782c31525) (ReplayFast.packedGroup 0 0x496001400f8abd0002001414d400187b600441428009003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32059 : (runProg 6 (evenMask 217) (s32059,get4 s32059 0) p32059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32059 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R Z3313 u124 124) 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4856 u60 60) u93 93) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5738 u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6980 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z162,Z3551,Z162,Z162⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u109 Z1918 109),Z5855,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),(R Z7297 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z304,Z3799,Z304,Z304⟩,⟨(R u94 Z1141 94),Z5214,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2068,Z6312,Z2068,Z2068⟩,⟨Z2777,(R Z7423 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z484,(R (R (R Z4542 u60 60) u93 93) u124 124),Z484,Z484⟩,⟨(R u91 Z1407 91),(R Z5433 u90 90),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2233 107),Z6788,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7668 u88 88),Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R (R Z4886 u60 60) u124 124),Z808,Z808⟩,⟨Z1775,Z5763,Z1775,Z1775⟩,⟨(R u49 Z2490 49),(R Z7112 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z184,Z3614,Z184,Z184⟩,⟨Z1004,(R (R Z5119 u78 78) u90 90),Z1004,Z1004⟩,⟨Z1973,Z5972,Z1973,Z1973⟩,⟨(R Z2652 u60 60),(R Z7317 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u87 Z346 87),Z3845,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5274 u60 60) u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2090,(R Z6454 u88 88),Z2090,Z2090⟩,⟨(R u87 Z2817 87),Z7447,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4688,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u91 Z1445 91),Z5486,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2270 107),Z6846,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7730,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4948,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1837,(R (R Z5793 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z7194,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3671,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),(R Z5156 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2017,Z6118,Z2017,Z2017⟩,⟨Z2681,(R (R Z7339 u16 16) u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z379 u16 16),Z3882,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1227,(R (R Z5324 u60 60) u124 124),Z1227,Z1227⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6678,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,Z7526,Z2847,Z2847⟩⟩,⟨⟨Z596,(R Z4753 u78 78),Z596,Z596⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),(R (R Z5606 u90 90) u93 93),(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u109 Z2315 109),Z6915,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u94 Z3188 94) 128),Z7825,(R u128 (R u94 Z3188 94) 128),(R u128 (R u94 Z3188 94) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z925,Z5040,Z925,Z925⟩,⟨Z1876,(R (R Z5829 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2529 49),Z7242,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z271,Z3739,Z271,Z271⟩,⟨Z1098,(R Z5176 u78 78),Z1098,Z1098⟩,⟨Z2052,(R Z6256 u16 16),Z2052,Z2052⟩,⟨Z2746,(R Z7384 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R Z405 u88 88),(R Z4181 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1321,Z5391,Z1321,Z1321⟩,⟨(R u43 Z2211 43),Z6762,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R Z2889 u88 88),Z7619,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z617,(R Z4788 u93 93),Z617,Z617⟩,⟨(R u87 Z1618 87),(R (R (R Z5644 u60 60) u90 90) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2333 45),Z6944,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z748 u16 16),Z4863,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5742 u93 93),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6990,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z167,Z3559,Z167,Z167⟩,⟨Z991,(R Z5078 u78 78),Z991,Z991⟩,⟨Z1939,Z5859,Z1939,Z1939⟩,⟨(R u113 Z2603 113),(R Z7302 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3813,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R (R Z5236 u90 90) u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,(R Z6356 u88 88),Z2078,Z2078⟩,⟨Z2783,(R Z7429 u88 88),Z2783,Z2783⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4568,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1411 91),(R (R (R Z5440 u60 60) u90 90) u124 124),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2238 107),Z6800,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2993 u124 124),(R Z7683 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z812,(R (R Z4895 u60 60) u124 124),Z812,Z812⟩,⟨Z1781,Z5770,Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z7175 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z188,Z3618,Z188,Z188⟩,⟨Z1008,(R (R Z5138 u78 78) u93 93),Z1008,Z1008⟩,⟨Z1982,Z6006,Z1982,Z1982⟩,⟨Z2661,(R Z7322 u16 16),Z2661,Z2661⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨Z1214,(R (R Z5295 u60 60) u124 124),Z1214,Z1214⟩,⟨Z2094,Z6494,Z2094,Z2094⟩,⟨Z2827,Z7463,Z2827,Z2827⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4712 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,Z5494,Z1477,Z1477⟩,⟨(R u107 Z2277 107),Z6870,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3115 45),Z7752,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4982 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,Z5803,Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z7216,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1041 u88 88),(R Z5161 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2022,(R Z6186 u88 88),Z2022,Z2022⟩,⟨(R u49 Z2694 49),(R Z7351 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,Z3886,Z384,Z384⟩,⟨(R Z1276 u27 27),(R (R (R Z5349 u60 60) u90 90) u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2175,Z6718,Z2175,Z2175⟩,⟨Z2859,(R Z7567 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z605,(R Z4761 u78 78),Z605,Z605⟩,⟨Z1582,(R (R (R Z5622 u60 60) u90 90) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2320 109),(R (R Z6920 u16 16) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u94 Z3200 94) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3501,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z933 u90 90),Z5046,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1882,Z5838,Z1882,Z1882⟩,⟨(R u113 Z2549 113),Z7251,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z277,Z3760,Z277,Z277⟩,⟨Z1105,(R Z5183 u78 78),Z1105,Z1105⟩,⟨Z2056,(R Z6269 u16 16),Z2056,Z2056⟩,⟨Z2754,(R Z7389 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),(R Z4319 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1328 u30 30),Z5399,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2217 43),(R (R Z6767 u16 16) u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2921 113),(R Z7635 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 Z628 45),Z4797,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z5651 u60 60) u90 90) u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6960,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z753,(R (R Z4873 u60 60) u124 124),Z753,Z753⟩,⟨Z1755,(R Z5748 u93 93),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z7018,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z175,Z3582,Z175,Z175⟩,⟨Z995,(R Z5084 u78 78),Z995,Z995⟩,⟨Z1955,(R (R Z5863 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2614 113),(R Z7307 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z333,Z3823,Z333,Z333⟩,⟨(R u87 Z1191 87),(R Z5258 u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,Z6418,Z2082,Z2082⟩,⟨Z2787,Z7436,Z2787,Z2787⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4610 u60 60) u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1425,(R Z5460 u93 93),Z1425,Z1425⟩,⟨Z2242,(R Z6819 u88 88),Z2242,Z2242⟩,⟨(R Z2997 u90 90),Z7693,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z822,(R Z4904 u78 78),Z822,Z822⟩,⟨(R u43 Z1802 43),Z5778,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2505 49),(R Z7182 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3633,Z192,Z192⟩,⟨Z1019,(R (R Z5147 u78 78) u93 93),Z1019,Z1019⟩,⟨Z1989,(R Z6038 u16 16),Z1989,Z1989⟩,⟨Z2670,(R Z7328 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z363,Z3874,Z363,Z363⟩,⟨Z1218,Z5301,Z1218,Z1218⟩,⟨Z2098,Z6526,Z2098,Z2098⟩,⟨(R u87 Z2831 87),Z7479,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z579,(R (R Z4726 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1490 u30 30),(R (R Z5503 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2300 45),(R Z6889 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),Z7763,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z898,(R Z5002 u93 93),Z898,Z898⟩,⟨Z1863,(R (R Z5811 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R Z7227 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z249,Z3688,Z249,Z249⟩,⟨(R Z1064 u23 23),(R Z5167 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2043,(R Z6238 u16 16),Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R Z7358 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z392,(R (R Z4040 u60 60) u124 124),Z392,Z392⟩,⟨(R u91 Z1296 91),(R (R (R Z5370 u60 60) u93 93) u124 124),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2199,(R Z6732 u16 16),Z2199,Z2199⟩,⟨(R u128 Z2868 128),(R Z7576 u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z609,(R Z4766 u78 78),Z609,Z609⟩,⟨(R u91 Z1604 91),(R Z5631 u90 90),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2325 109),(R Z6926 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5055 u60 60) u124 124),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1886,Z5842,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z7270,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1114,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1114,Z1114⟩,⟨Z2060,(R Z6286 u16 16),Z2060,Z2060⟩,⟨Z2759,Z7401,Z2759,Z2759⟩⟩,⟨⟨Z459,Z4340,Z459,Z459⟩,⟨(R u91 Z1390 91),Z5406,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2223 43),(R Z6774 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7645 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4810 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5711 u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z6966,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 Z3299 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z773,(R (R Z4880 u60 60) u124 124),Z773,Z773⟩,⟨Z1770,Z5754,Z1770,Z1770⟩,⟨(R u128 Z2475 128),(R Z7055 u16 16),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z179,Z3595,Z179,Z179⟩,⟨Z1000,(R Z5094 u78 78),Z1000,Z1000⟩,⟨Z1964,(R (R Z5870 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2628,(R Z7312 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z340 87),Z3829,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5267 u93 93),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2086,Z6434,Z2086,Z2086⟩,⟨Z2804,Z7440,Z2804,Z2804⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4662 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1435 u27 27) u60 60),(R (R Z5478 u60 60) u124 124),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2247 43),Z6833,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),Z7710,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),Z4931,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z5786 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2509 113),(R Z7186 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1029,(R Z5152 u78 78),Z1029,Z1029⟩,⟨Z1993,Z6073,Z1993,Z1993⟩,⟨Z2677,(R (R Z7335 u16 16) u88 88),Z2677,Z2677⟩⟩,⟨⟨Z372,Z3878,Z372,Z372⟩,⟨(R Z1222 u23 23),(R (R Z5307 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6564,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,(R Z7502 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z590 u16 16),Z4747,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u94 (R (R Z1567 u90 90) u93 93) 94),(R (R Z5507 u60 60) u124 124),(R u94 (R (R Z1567 u90 90) u93 93) 94),(R u94 (R (R Z1567 u90 90) u93 93) 94)⟩,⟨(R u45 Z2311 45),(R Z6905 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7805,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3488,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,(R (R Z5026 u60 60) u124 124),Z907,Z907⟩,⟨Z1869,Z5819,Z1869,Z1869⟩,⟨(R u49 Z2525 49),(R Z7234 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3713,Z263,Z263⟩,⟨(R u87 Z1072 87),(R Z5171 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2048,(R (R Z6248 u16 16) u88 88),Z2048,Z2048⟩,⟨(R u113 Z2725 113),(R Z7374 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z401,(R (R (R Z4177 u60 60) u78 78) u124 124),Z401,Z401⟩,⟨Z1311,(R (R Z5379 u60 60) u124 124),Z1311,Z1311⟩,⟨Z2204,Z6749,Z2204,Z2204⟩,⟨(R u128 Z2877 128),Z7593,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z613,Z4776,Z613,Z613⟩,⟨Z1608,(R Z5639 u90 90),Z1608,Z1608⟩,⟨Z2329,Z6933,Z2329,Z2329⟩,Z3237⟩⟩,⟨⟨⟨Z158,Z3525,Z158,Z158⟩,⟨(R u87 Z968 87),(R Z5066 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1890,(R (R Z5850 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R Z7293 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3774,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1131,Z5198,Z1131,Z1131⟩,⟨Z2064,(R Z6304 u88 88),Z2064,Z2064⟩,⟨Z2772,Z7412,Z2772,Z2772⟩⟩,⟨⟨Z472,(R (R (R Z4457 u60 60) u90 90) u124 124),Z472,Z472⟩,⟨(R u91 Z1397 91),(R (R Z5412 u60 60) u124 124),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2228 107),(R Z6781 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2965,(R Z7650 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z693 u16 16),(R Z4831 u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 Z1663 94),(R (R (R Z5722 u60 60) u93 93) u124 124),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2363 109),(R Z6972 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u128 Z3306 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R Z3315 u124 124) 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z724,Z4859,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5739 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6982,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z164,Z3553,Z164,Z164⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z5071 u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u109 Z1924 109),Z5856,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2579 49),(R Z7299 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z309,Z3800,Z309,Z309⟩,⟨(R Z1144 u88 88),Z5218,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2069,Z6342,Z2069,Z2069⟩,⟨Z2780,(R Z7424 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z485,(R (R (R Z4543 u60 60) u93 93) u124 124),Z485,Z485⟩,⟨(R u91 Z1408 91),(R Z5435 u90 90),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2234 107),Z6791,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2972 u60 60),(R Z7669 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z809,Z4888,Z809,Z809⟩,⟨Z1778,(R (R Z5765 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2491 49),Z7126,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z185,Z3615,Z185,Z185⟩,⟨Z1005,(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),Z1005,Z1005⟩,⟨Z1976,Z5976,Z1976,Z1976⟩,⟨(R Z2653 u60 60),(R Z7318 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z348,Z3847,Z348,Z348⟩,⟨(R u87 Z1200 87),Z5276,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2091,(R Z6466 u88 88),Z2091,Z2091⟩,⟨(R u87 Z2820 87),Z7448,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z4698 u60 60) u124 124),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 Z1447 91),Z5490,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2272 107),Z6857,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7743,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3451,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4949 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1849,Z5796,Z1849,Z1849⟩,⟨(R u113 Z2514 113),Z7196,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1037 u88 88),(R Z5157 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2018,(R Z6170 u16 16),Z2018,Z2018⟩,⟨(R u49 Z2682 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1254,(R Z5344 u90 90),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6694,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z7529,Z2850,Z2850⟩⟩,⟨⟨Z602,(R Z4758 u78 78),Z602,Z602⟩,⟨Z1572,(R (R Z5607 u90 90) u93 93),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z6917 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z930 u90 90),Z5043,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1877,(R (R Z5832 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u49 Z2530 49),Z7244,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z272,Z3756,Z272,Z272⟩,⟨Z1099,(R Z5177 u78 78),Z1099,Z1099⟩,⟨Z2053,(R Z6264 u16 16),Z2053,Z2053⟩,⟨Z2748,(R Z7385 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z414 1),(R Z4183 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z5392,Z1322,Z1322⟩,⟨(R u43 Z2213 43),(R Z6764 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,Z7623,Z2893,Z2893⟩⟩,⟨⟨Z618,Z4791,Z618,Z618⟩,⟨Z1625,(R Z5646 u90 90),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6946,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z749 u16 16),Z4864,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R (R (R Z5744 u60 60) u93 93) u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6995,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z172,Z3560,Z172,Z172⟩,⟨Z992,(R Z5080 u78 78),Z992,Z992⟩,⟨Z1943,(R (R Z5860 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z7303 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z330,Z3816,Z330,Z330⟩,⟨(R u87 Z1188 87),(R (R (R Z5244 u60 60) u90 90) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,(R Z6402 u88 88),Z2079,Z2079⟩,⟨Z2784,(R Z7430 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4578 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1412 91),(R Z5441 u90 90),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2239 107),Z6801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7690,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3375,Z35,Z35⟩,⟨Z813,(R (R Z4898 u60 60) u124 124),Z813,Z813⟩,⟨Z1782,(R (R Z5771 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u49 Z2496 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3619,Z189,Z189⟩,⟨Z1009,(R (R Z5142 u78 78) u93 93),Z1009,Z1009⟩,⟨Z1984,Z6008,Z1984,Z1984⟩,⟨Z2664,(R Z7325 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z357,Z3866,Z357,Z357⟩,⟨Z1215,Z5298,Z1215,Z1215⟩,⟨Z2095,Z6496,Z2095,Z2095⟩,⟨(R u87 Z2828 87),Z7466,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z4722 u60 60) u124 124),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1478,(R (R Z5496 u60 60) u124 124),Z1478,Z1478⟩,⟨(R Z2294 u124 124),Z6871,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u45 Z3121 45),Z7757,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3456,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4984 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,(R (R Z5804 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2518 113),Z7217,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1042,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨Z2032,Z6206,Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R Z7354 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,(R (R Z3962 u60 60) u124 124),Z386,Z386⟩,⟨(R Z1278 u27 27),(R Z5363 u93 93),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,(R Z6719 u88 88),Z2177,Z2177⟩,⟨(R Z2861 u64 64),(R Z7568 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z606,(R Z4763 u78 78),Z606,Z606⟩,⟨Z1588,(R Z5624 u90 90),Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z6922 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z934 u90 90),(R (R Z5048 u60 60) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1883,Z5839,Z1883,Z1883⟩,⟨(R u113 Z2550 113),Z7253,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z283,Z3761,Z283,Z283⟩,⟨Z1107,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1107,Z1107⟩,⟨Z2057,(R Z6274 u16 16),Z2057,Z2057⟩,⟨Z2756,(R Z7392 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z4337,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u91 Z1387 91),(R (R Z5400 u60 60) u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2218 43),(R Z6769 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2924 113),(R Z7639 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4800 u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5652 u90 90),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z6961,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z758,Z4876,Z758,Z758⟩,⟨Z1756,(R (R (R Z5750 u60 60) u93 93) u124 124),Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),Z7023,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3585,Z176,Z176⟩,⟨Z996,(R (R (R Z5085 u60 60) u78 78) u124 124),Z996,Z996⟩,⟨Z1956,(R (R Z5866 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3825,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),(R Z5262 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2789,Z7437,Z2789,Z2789⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4611 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1427,(R (R (R Z5461 u60 60) u93 93) u124 124),Z1427,Z1427⟩,⟨(R u43 Z2243 43),(R Z6823 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2998 u90 90) u124 124),Z7694,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z823,(R (R Z4908 u78 78) u90 90),Z823,Z823⟩,⟨(R u107 Z1815 107),Z5779,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2506 113),(R Z7183 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3635,Z193,Z193⟩,⟨Z1023,(R Z5149 u78 78),Z1023,Z1023⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨Z2673,(R Z7330 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z365,Z3875,Z365,Z365⟩,⟨Z1219,Z5302,Z1219,Z1219⟩,⟨Z2099,Z6528,Z2099,Z2099⟩,⟨(R u87 Z2832 87),Z7484,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4728 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1491 u30 30),Z5504,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2301 45),Z6895,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3153 u93 93),Z7764,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z904,(R (R (R Z5009 u60 60) u93 93) u124 124),Z904,Z904⟩,⟨Z1864,(R (R Z5814 u60 60) u124 124),Z1864,Z1864⟩,⟨Z2522,(R Z7228 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z258,Z3707,Z258,Z258⟩,⟨(R Z1065 u23 23),(R Z5168 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2044,(R Z6240 u16 16),Z2044,Z2044⟩,⟨(R u113 Z2718 113),(R Z7359 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z394,(R (R Z4110 u60 60) u124 124),Z394,Z394⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5371 u93 93),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2201,(R Z6736 u88 88),Z2201,Z2201⟩,⟨(R u128 Z2871 128),Z7578,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z610,(R Z4767 u78 78),Z610,Z610⟩,⟨(R u91 Z1605 91),(R (R (R Z5635 u60 60) u90 90) u124 124),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2326 109),(R Z6927 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z146,Z3519,Z146,Z146⟩,⟨(R Z959 u23 23),(R Z5057 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1887,Z5843,Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z7276,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z292,Z3765,Z292,Z292⟩,⟨(R u94 Z1126 94),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2061,(R Z6288 u16 16),Z2061,Z2061⟩,⟨Z2760,Z7405,Z2760,Z2760⟩⟩,⟨⟨Z460,(R (R Z4360 u60 60) u124 124),Z460,Z460⟩,⟨(R u91 Z1391 91),Z5408,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2224 43),(R Z6775 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7646 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4811,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1652 94),(R Z5712 u93 93),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2358 109),Z6967,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z774,Z4882,Z774,Z774⟩,⟨Z1771,Z5755,Z1771,Z1771⟩,⟨(R u128 Z2478 128),(R (R Z7056 u16 16) u88 88),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z181,Z3596,Z181,Z181⟩,⟨Z1001,(R Z5095 u78 78),Z1001,Z1001⟩,⟨Z1965,(R (R Z5872 u60 60) u124 124),Z1965,Z1965⟩,⟨Z2647,(R Z7313 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u87 Z342 87),Z3830,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5271,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2087,Z6438,Z2087,Z2087⟩,⟨(R Z2809 u23 23),Z7441,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4664 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1437 u27 27) u60 60),Z5481,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2249 43),Z6837,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),Z7716,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),(R (R Z4934 u60 60) u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5787 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2510 113),(R Z7190 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3652,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R Z5153 u78 78),Z1030,Z1030⟩,⟨Z1994,Z6077,Z1994,Z1994⟩,⟨(R Z2678 u124 124),(R (R Z7336 u16 16) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z375 u16 16),Z3879,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1223 u23 23),(R (R Z5310 u60 60) u124 124),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6638,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,(R Z7507 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4748 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),Z5508,(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2312 45),Z6906,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7810,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z908,Z5030,Z908,Z908⟩,⟨Z1870,(R (R Z5820 u60 60) u124 124),Z1870,Z1870⟩,⟨(R u49 Z2526 49),(R Z7236 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z267,Z3733,Z267,Z267⟩,⟨(R Z1093 u93 93),(R Z5173 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2049,(R Z6250 u16 16),Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R Z7375 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1315,Z5381,Z1315,Z1315⟩,⟨Z2205,Z6753,Z2205,Z2205⟩,⟨Z2878,Z7595,Z2878,Z2878⟩⟩,⟨⟨Z614,(R (R Z4781 u60 60) u124 124),Z614,Z614⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R (R Z5640 u60 60) u90 90) u124 124),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2330 45),(R Z6934 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨Z159,Z3545,Z159,Z159⟩,⟨(R u91 Z970 91),(R Z5067 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u45 Z1892 45),(R (R Z5851 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z7294 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3793,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1138 94),(R (R Z5205 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2065,Z6306,Z2065,Z2065⟩,⟨Z2774,Z7413,Z2774,Z2774⟩⟩,⟨⟨Z475,(R (R (R Z4459 u60 60) u90 90) u124 124),Z475,Z475⟩,⟨(R u91 Z1399 91),(R (R Z5415 u60 60) u124 124),(R u91 Z1399 91),(R u91 Z1399 91)⟩,⟨(R u107 Z2229 107),Z6782,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2966,(R Z7661 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4834 u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u128 (R u94 Z1664 94) 128),(R (R (R Z5729 u60 60) u93 93) u124 124),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R Z2381 u78 78),(R Z6975 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3310 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R Z3316 u124 124) 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z746 u16 16),Z4860,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5740 u60 60) u93 93) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6986,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z165,Z3555,Z165,Z165⟩,⟨Z989,(R Z5072 u78 78),Z989,Z989⟩,⟨(R u109 Z1925 109),(R (R Z5857 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2588 49),(R Z7300 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z318,Z3810,Z318,Z318⟩,⟨(R u87 Z1185 87),(R (R Z5219 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,Z6344,Z2076,Z2076⟩,⟨Z2781,(R Z7426 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z489,(R (R (R Z4544 u60 60) u93 93) u124 124),Z489,Z489⟩,⟨(R u91 Z1409 91),(R Z5438 u90 90),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2235 107),(R Z6794 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2978,(R Z7676 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z810,(R (R Z4891 u60 60) u124 124),Z810,Z810⟩,⟨Z1779,Z5768,Z1779,Z1779⟩,⟨(R u49 Z2492 49),(R Z7173 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z186,Z3616,Z186,Z186⟩,⟨Z1006,(R (R Z5125 u78 78) u90 90),Z1006,Z1006⟩,⟨Z1979,Z5978,Z1979,Z1979⟩,⟨(R Z2654 u60 60),(R (R Z7320 u16 16) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1212,(R (R Z5282 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2092,(R Z6469 u88 88),Z2092,Z2092⟩,⟨(R u87 Z2822 87),Z7449,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4700 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,(R (R Z5491 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2273 107),Z6863,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3105,Z7744,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3452,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4963 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1850,Z5798,Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z7200,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1038 u88 88),(R Z5158 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2020,(R Z6172 u16 16),Z2020,Z2020⟩,⟨(R u49 Z2687 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z381,Z3884,Z381,Z381⟩,⟨Z1260,(R Z5346 u90 90),Z1260,Z1260⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6713,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z7552,Z2853,Z2853⟩⟩,⟨⟨Z603,(R Z4759 u78 78),Z603,Z603⟩,⟨Z1575,(R (R (R Z5614 u60 60) u90 90) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R Z6918 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z931 u90 90),(R (R Z5044 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1879,(R (R Z5835 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2531 49),Z7246,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z273,Z3758,Z273,Z273⟩,⟨Z1101,(R Z5179 u78 78),Z1101,Z1101⟩,⟨Z2054,(R Z6265 u16 16),Z2054,Z2054⟩,⟨Z2749,(R Z7386 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4242 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R (R Z5394 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u43 Z2214 43),(R Z6765 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),Z7628,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z622 45),Z4795,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1630,(R (R (R Z5647 u60 60) u90 90) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2335 45),Z6955,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z750,(R (R Z4865 u60 60) u124 124),Z750,Z750⟩,⟨Z1743,(R Z5746 u93 93),Z1743,Z1743⟩,⟨Z2435,Z6997,Z2435,Z2435⟩⟩,⟨⟨Z173,Z3564,Z173,Z173⟩,⟨Z993,(R Z5081 u78 78),Z993,Z993⟩,⟨Z1950,(R (R Z5861 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2605 113),(R Z7304 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z331,Z3817,Z331,Z331⟩,⟨(R u87 Z1189 87),(R Z5245 u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,Z6406,Z2080,Z2080⟩,⟨Z2785,(R Z7432 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4580 u60 60) u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1413,(R Z5442 u90 90),Z1413,Z1413⟩,⟨(R u107 Z2240 107),Z6812,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2995 u90 90) u124 124),Z7691,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z820,(R (R Z4901 u60 60) u124 124),Z820,Z820⟩,⟨Z1784,Z5774,Z1784,Z1784⟩,⟨(R u49 Z2497 49),(R Z7177 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z190,Z3620,Z190,Z190⟩,⟨Z1017,(R (R Z5143 u78 78) u93 93),Z1017,Z1017⟩,⟨Z1987,Z6034,Z1987,Z1987⟩,⟨Z2666,(R Z7326 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z359,Z3868,Z359,Z359⟩,⟨Z1216,Z5299,Z1216,Z1216⟩,⟨Z2096,Z6506,Z2096,Z2096⟩,⟨(R u87 Z2829 87),Z7474,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z4724 u60 60) u124 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1479,Z5498,Z1479,Z1479⟩,⟨(R u45 Z2297 45),Z6872,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 Z3134 109),Z7759,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z4986 u90 90),Z883,Z883⟩,⟨Z1859,Z5806,Z1859,Z1859⟩,⟨(R u113 Z2519 113),Z7223,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z244,Z3684,Z244,Z244⟩,⟨Z1062,(R Z5163 u78 78),Z1062,Z1062⟩,⟨Z2038,Z6218,Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R Z7355 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z388,(R Z3998 u90 90),Z388,Z388⟩,⟨Z1279,(R Z5365 u93 93),Z1279,Z1279⟩,⟨Z2178,Z6725,Z2178,Z2178⟩,⟨(R Z2864 u64 64),(R Z7571 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z607,(R Z4764 u78 78),Z607,Z607⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5626 u90 90),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R Z6924 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,(R (R Z5051 u60 60) u124 124),Z936,Z936⟩,⟨Z1884,(R (R Z5840 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z7254,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z285,Z3762,Z285,Z285⟩,⟨Z1108,(R Z5185 u78 78),Z1108,Z1108⟩,⟨Z2058,(R Z6278 u16 16),Z2058,Z2058⟩,⟨Z2757,(R Z7399 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z449 65),Z4338,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u91 Z1388 91),Z5403,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2221 43),(R Z6771 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2928 113),(R Z7641 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4803,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5708 u93 93),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z6964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z761,Z4878,Z761,Z761⟩,⟨Z1768,(R (R (R Z5751 u60 60) u93 93) u124 124),Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),Z7027,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z177,Z3589,Z177,Z177⟩,⟨Z998,(R Z5086 u78 78),Z998,Z998⟩,⟨Z1959,(R (R Z5867 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2617 113),(R Z7309 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z335,Z3826,Z335,Z335⟩,⟨(R u87 Z1193 87),(R (R (R Z5265 u60 60) u93 93) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2084,Z6426,Z2084,Z2084⟩,⟨Z2795,Z7438,Z2795,Z2795⟩⟩,⟨⟨Z512,(R (R Z4612 u60 60) u124 124),Z512,Z512⟩,⟨Z1430,(R (R Z5470 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R Z6824 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,Z7695,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z824 u78 78),(R Z4912 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1818 107),(R (R Z5780 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2507 113),(R Z7184 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1024,(R Z5150 u78 78),Z1024,Z1024⟩,⟨Z1991,Z6058,Z1991,Z1991⟩,⟨(R Z2675 u124 124),(R (R Z7332 u16 16) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z366,Z3876,Z366,Z366⟩,⟨Z1220,Z5303,Z1220,Z1220⟩,⟨Z2100,Z6554,Z2100,Z2100⟩,⟨(R u87 Z2833 87),(R Z7489 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4732,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u94 Z1560 94),Z5505,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2309 45),(R Z6901 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,Z7766,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z87,Z3465,Z87,Z87⟩,⟨Z905,(R (R Z5018 u60 60) u124 124),Z905,Z905⟩,⟨Z1866,(R (R Z5815 u60 60) u124 124),Z1866,Z1866⟩,⟨(R u49 Z2523 49),(R Z7230 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3708,Z261,Z261⟩,⟨Z1067,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1067,Z1067⟩,⟨Z2046,(R Z6242 u16 16),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R Z7360 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z397,(R (R Z4112 u60 60) u124 124),Z397,Z397⟩,⟨Z1309,(R Z5372 u93 93),Z1309,Z1309⟩,⟨Z2202,Z6742,Z2202,Z2202⟩,⟨Z2872,Z7584,Z2872,Z2872⟩⟩,⟨⟨Z611,Z4769,Z611,Z611⟩,⟨(R u87 Z1606 87),(R Z5636 u90 90),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z6928 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z148,Z3521,Z148,Z148⟩,⟨(R Z960 u27 27),(R (R Z5062 u78 78) u93 93),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1888,(R (R Z5844 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z7281,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3767,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1129 94),(R Z5192 u78 78),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2062,Z6296,Z2062,Z2062⟩,⟨Z2763,Z7406,Z2763,Z2763⟩⟩,⟨⟨Z466,(R Z4442 u90 90),Z466,Z466⟩,⟨(R u91 Z1394 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u107 Z2226 107),(R Z6777 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R Z7647 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4812,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u94 Z1654 94),(R (R (R Z5714 u60 60) u93 93) u124 124),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2360 109),Z6969,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3304 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3337,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z775,Z4884,Z775,Z775⟩,⟨Z1772,Z5756,Z1772,Z1772⟩,⟨(R u128 Z2481 128),(R Z7062 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z182,Z3606,Z182,Z182⟩,⟨Z1002,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨Z1967,Z5953,Z1967,Z1967⟩,⟨(R Z2650 u60 60),(R Z7315 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z343 87),Z3831,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5272,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2088,Z6442,Z2088,Z2088⟩,⟨(R Z2810 u23 23),Z7442,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4682 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1439 u60 60),Z5484,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2251 43),Z6842,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7721,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4939 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1830 107),Z5789,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2511 113),Z7191,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3653,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1031,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1031,Z1031⟩,⟨Z1995,Z6085,Z1995,Z1995⟩,⟨(R Z2679 u124 124),(R (R Z7337 u16 16) u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z3880,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1224 u23 23),(R (R Z5311 u60 60) u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6646,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,Z7512,Z2843,Z2843⟩⟩,⟨⟨Z593,(R Z4751 u78 78),Z593,Z593⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R Z5601 u90 90) u93 93),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u109 Z2313 109),Z6907,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7813,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z921,(R (R Z5033 u60 60) u124 124),Z921,Z921⟩,⟨Z1873,(R (R Z5825 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u49 Z2527 49),Z7238,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z268,Z3735,Z268,Z268⟩,⟨Z1095,(R Z5174 u78 78),Z1095,Z1095⟩,⟨Z2050,(R Z6253 u16 16),Z2050,Z2050⟩,⟨Z2731,(R Z7377 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1316,Z5384,Z1316,Z1316⟩,⟨Z2206,Z6754,Z2206,Z2206⟩,⟨(R u128 Z2880 128),Z7612,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨Z615,Z4783,Z615,Z615⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5641 u90 90),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2331 45),Z6935,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨Z160,Z3546,Z160,Z160⟩,⟨(R u91 Z971 91),(R Z5068 u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u45 Z1899 45),Z5853,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2574,(R (R Z7295 u16 16) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R Z299 u78 78),Z3794,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1139 94),Z5207,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2066,Z6308,Z2066,Z2066⟩,⟨Z2775,Z7419,Z2775,Z2775⟩⟩,⟨⟨Z478,(R (R (R Z4460 u60 60) u90 90) u124 124),Z478,Z478⟩,⟨(R u91 Z1400 91),(R (R Z5416 u60 60) u124 124),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2230 107),Z6783,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2968 u60 60),(R Z7665 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z4835 u60 60) u90 90) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5732 u93 93),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6976 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z747 u16 16),Z4861,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5741 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6988,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z166,Z3557,Z166,Z166⟩,⟨Z990,(R (R Z5077 u78 78) u93 93),Z990,Z990⟩,⟨(R u109 Z1930 109),Z5858,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R Z7301 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z3811,Z328,Z328⟩,⟨(R u87 Z1186 87),Z5220,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨Z2782,(R Z7428 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z500,Z4566,Z500,Z500⟩,⟨(R u91 Z1410 91),(R Z5439 u90 90),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2237 107),Z6796,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,(R Z7678 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z4894,Z811,Z811⟩,⟨Z1780,Z5769,Z1780,Z1780⟩,⟨(R u49 Z2493 49),(R Z7174 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z187,Z3617,Z187,Z187⟩,⟨Z1007,(R (R Z5126 u78 78) u90 90),Z1007,Z1007⟩,⟨Z1981,(R Z5984 u88 88),Z1981,Z1981⟩,⟨Z2660,(R Z7321 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z354,Z3854,Z354,Z354⟩,⟨Z1213,(R (R Z5289 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2093,(R Z6486 u88 88),Z2093,Z2093⟩,⟨(R u87 Z2823 87),Z7451,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4710 u60 60) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5492,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2275 107),Z6869,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3108 45),Z7746,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3454,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4964,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R Z5799 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2516 113),(R Z7215 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1040 u88 88),(R Z5160 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2021,Z6182,Z2021,Z2021⟩,⟨(R u49 Z2688 49),(R Z7343 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z383,Z3885,Z383,Z383⟩,⟨(R Z1275 u27 27),(R Z5348 u90 90),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2155,(R Z6715 u16 16),Z2155,Z2155⟩,⟨Z2856,Z7557,Z2856,Z2856⟩⟩,⟨⟨Z604,(R Z4760 u78 78),Z604,Z604⟩,⟨Z1576,(R Z5618 u90 90),Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R Z6919 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z932,Z5045,Z932,Z932⟩,⟨Z1880,(R (R Z5836 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2532 49),Z7250,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z276,Z3759,Z276,Z276⟩,⟨Z1102,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1102,Z1102⟩,⟨Z2055,(R Z6266 u16 16),Z2055,Z2055⟩,⟨Z2750,(R Z7388 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4244 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1327,Z5395,Z1327,Z1327⟩,⟨(R u43 Z2216 43),(R Z6766 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2908 49),(R Z7633 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4796 u60 60) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z5650 u60 60) u90 90) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2336 45),(R Z6959 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,Z4867,Z752,Z752⟩,⟨Z1754,(R (R (R Z5747 u60 60) u93 93) u124 124),Z1754,Z1754⟩,⟨(R Z2456 u64 64),Z6999,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z174,Z3581,Z174,Z174⟩,⟨Z994,(R Z5083 u78 78),Z994,Z994⟩,⟨Z1953,Z5862,Z1953,Z1953⟩,⟨(R u113 Z2613 113),(R Z7305 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3821,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),(R Z5246 u90 90),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,Z6410,Z2081,Z2081⟩,⟨Z2786,Z7434,Z2786,Z2786⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4609 u60 60) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1424,(R Z5458 u93 93),Z1424,Z1424⟩,⟨(R u107 Z2241 107),Z6814,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7692,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3380,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,(R (R Z4902 u60 60) u124 124),Z821,Z821⟩,⟨(R u43 Z1789 43),(R (R Z5776 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2499 49),(R Z7178 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3632,Z191,Z191⟩,⟨Z1018,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),Z1018,Z1018⟩,⟨Z1988,(R Z6037 u16 16),Z1988,Z1988⟩,⟨Z2667,(R Z7327 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,⟨Z1217,(R (R Z5300 u60 60) u124 124),Z1217,Z1217⟩,⟨Z2097,Z6518,Z2097,Z2097⟩,⟨Z2830,Z7477,Z2830,Z2830⟩⟩,⟨⟨Z565,(R (R Z4725 u60 60) u124 124),Z565,Z565⟩,⟨(R Z1489 u30 30),(R (R Z5500 u60 60) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2299 45),(R Z6885 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),Z7761,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z894,(R (R (R Z4988 u60 60) u90 90) u124 124),Z894,Z894⟩,⟨Z1862,(R (R Z5808 u60 60) u124 124),Z1862,Z1862⟩,⟨(R u113 Z2520 113),Z7225,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z247,Z3686,Z247,Z247⟩,⟨(R Z1063 u23 23),(R Z5166 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2041,(R Z6236 u16 16),Z2041,Z2041⟩,⟨(R u113 Z2713 113),(R Z7357 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z390,(R (R Z4038 u60 60) u124 124),Z390,Z390⟩,⟨(R Z1280 u27 27),(R Z5369 u93 93),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2180,Z6727,Z2180,Z2180⟩,⟨(R Z2865 u64 64),(R Z7574 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z608,(R (R (R Z4765 u60 60) u78 78) u124 124),Z608,Z608⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R (R Z5629 u60 60) u90 90) u124 124),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2324 109),(R Z6925 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩⟩,⟨⟨⟨Z139,Z3506,Z139,Z139⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z5054 u60 60) u124 124),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1885,Z5841,Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z7255,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z286,Z3763,Z286,Z286⟩,⟨Z1111,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1111,Z1111⟩,⟨Z2059,(R Z6280 u16 16),Z2059,Z2059⟩,⟨Z2758,Z7400,Z2758,Z2758⟩⟩,⟨⟨Z455,Z4339,Z455,Z455⟩,⟨(R u91 Z1389 91),(R (R Z5405 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2222 43),(R Z6773 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2934 113),(R Z7644 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4805,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5709 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6965,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z772,Z4879,Z772,Z772⟩,⟨Z1769,Z5753,Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),Z7032,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3591,Z178,Z178⟩,⟨Z999,(R (R Z5089 u78 78) u90 90),Z999,Z999⟩,⟨Z1962,(R (R Z5869 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2626,(R Z7310 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z336 87),Z3827,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1194 87),(R Z5266 u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2085,Z6430,Z2085,Z2085⟩,⟨Z2801,Z7439,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4640 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1434 u27 27),Z5473,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2246 43),Z6829,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),Z7708,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R (R (R Z4918 u60 60) u78 78) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5783 u60 60) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2508 113),(R Z7185 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R Z5151 u78 78),Z1025,Z1025⟩,⟨Z1992,Z6062,Z1992,Z1992⟩,⟨(R Z2676 u124 124),(R (R Z7333 u16 16) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z369,Z3877,Z369,Z369⟩,⟨Z1221,(R (R Z5304 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2101,Z6562,Z2101,Z2101⟩,⟨Z2834,Z7497,Z2834,Z2834⟩⟩,⟨⟨(R Z588 u16 16),(R Z4738 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R (R Z5506 u60 60) u124 124),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2310 45),Z6904,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3179 u64 64),Z7803,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3467,Z88,Z88⟩,⟨Z906,Z5024,Z906,Z906⟩,⟨Z1867,Z5818,Z1867,Z1867⟩,⟨(R u49 Z2524 49),(R Z7232 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3710,Z262,Z262⟩,⟨(R u87 Z1071 87),(R Z5170 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2047,(R (R Z6246 u16 16) u88 88),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R Z7373 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4138 u78 78) u90 90),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1310,Z5377,Z1310,Z1310⟩,⟨Z2203,(R Z6748 u16 16),Z2203,Z2203⟩,⟨(R u128 Z2874 128),Z7586,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z612,Z4774,Z612,Z612⟩,⟨(R u87 Z1607 87),(R Z5637 u90 90),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2328 109),(R Z6930 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z152,Z3524,Z152,Z152⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z5063 u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1889,(R (R Z5847 u60 60) u124 124),Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z7288,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3773,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1130 94),(R Z5197 u93 93),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2063,Z6298,Z2063,Z2063⟩,⟨Z2768,(R Z7411 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z471,(R Z4450 u90 90),Z471,Z471⟩,⟨(R u91 Z1395 91),Z5410,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2227 107),Z6779,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2953,(R Z7648 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4829 u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z5719 u93 93),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2361 109),(R Z6971 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u128 Z3305 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z776,Z4885,Z776,Z776⟩,⟨Z1774,(R (R Z5758 u60 60) u124 124),Z1774,Z1774⟩,⟨Z2483,Z7071,Z2483,Z2483⟩⟩,⟨⟨Z183,Z3613,Z183,Z183⟩,⟨Z1003,(R Z5100 u78 78),Z1003,Z1003⟩,⟨Z1970,(R Z5968 u16 16),Z1970,Z1970⟩,⟨Z2651,(R Z7316 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z345 87),Z3843,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5273,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2089,(R Z6450 u88 88),Z2089,Z2089⟩,⟨Z2816,Z7445,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4684 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u91 Z1444 91),(R (R Z5485 u60 60) u124 124),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2269 107),Z6843,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),Z7728,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3433,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4944,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,Z5792,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z7192,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1035,(R Z5155 u78 78),Z1035,Z1035⟩,⟨Z1996,Z6094,Z1996,Z1996⟩,⟨(R Z2680 u124 124),(R (R Z7338 u16 16) u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z378 u16 16),Z3881,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1225 u23 23),Z5319,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6657,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2844,Z7520,Z2844,Z2844⟩⟩,⟨⟨Z594,(R Z4752 u78 78),Z594,Z594⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R (R (R (R Z5605 u60 60) u90 90) u93 93) u124 124),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u109 Z2314 109),Z6913,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7820,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z922,(R (R Z5039 u60 60) u124 124),Z922,Z922⟩,⟨Z1875,Z5828,Z1875,Z1875⟩,⟨(R u49 Z2528 49),Z7240,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z3738,Z270,Z270⟩,⟨Z1096,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1096,Z1096⟩,⟨Z2051,(R Z6254 u16 16),Z2051,Z2051⟩,⟨Z2734,(R Z7383 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1317,Z5390,Z1317,Z1317⟩,⟨(R u43 Z2210 43),Z6758,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z2883 128),Z7614,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z616,Z4784,Z616,Z616⟩,⟨(R u91 Z1617 91),(R Z5642 u90 90),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2332 45),Z6942,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨Z161,Z3547,Z161,Z161⟩,⟨Z972,(R Z5069 u78 78),Z972,Z972⟩,⟨(R u45 Z1904 45),(R (R Z5854 u60 60) u124 124),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2575,(R Z7296 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z300,Z3795,Z300,Z300⟩,⟨Z1140,(R Z5209 u90 90),Z1140,Z1140⟩,⟨Z2067,Z6310,Z2067,Z2067⟩,⟨Z2776,Z7421,Z2776,Z2776⟩⟩,⟨⟨Z483,(R (R (R Z4541 u60 60) u93 93) u124 124),Z483,Z483⟩,⟨(R u91 Z1401 91),(R (R Z5432 u90 90) u93 93),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2232 107),Z6787,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u60 60),(R Z7667 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4837 u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1678,(R (R (R Z5735 u60 60) u93 93) u124 124),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6978 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32059 ok32059)
