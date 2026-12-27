import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10940039198) (lf 57349) (lf 57349)) (node (lf 129204361732267) (lf 86869471985694) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344237589254090412032012) (lf 950367284923760682) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9372026984762366017710)) (node (node (lf 110511187370117) (lf 86871082516496) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987412517) (lf 112156629106728) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1099000917779185732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523833403)) (node (node (lf 44533509398541) (lf 138549069316126) (lf 44533509398541) (lf 44533509398541)) (node (lf 35738222026805) (lf 1080976074177347656) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369933) (lf 1153012775078117412) (lf 8389369933) (lf 8389369933)) (lf 3293461)) (node (node (lf 10551960982613777399830) (lf 12214796342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1004396185324437524) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 936852081955274800) (lf 16040911015) (lf 16040911015)) (lf 3375437))) (node (node (node (lf 1335435) (lf 13423108168) (lf 1335435) (lf 1335435)) (node (lf 61026184060971) (lf 7822230222052832739358) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040730831) (lf 104459175182384) (lf 16040730831) (lf 16040730831)) (lf 7852679219)) (node (node (lf 1663115) (lf 139647641436176) (lf 1663115) (lf 1663115)) (node (lf 16443220149) (lf 918833291573428276) (lf 16443220149) (lf 16443220149)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635)) (lf 16980549853)) (node (node (lf 7748434236364146507923) (lf 17046683688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 950350789967396872) (lf 35738356244535) (lf 35738356244535)) (node (lf 942181) (lf 1153025969217847332) (lf 942181) (lf 942181)) (lf 3227943)) (node (node (lf 319523) (lf 116561118134336) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 950350791846445092) (lf 1630279) (lf 1630279)) (node (lf 131957033582792) (lf 1153025970157371442) (lf 131957033582792) (lf 131957033582792)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 16913031292) (lf 10000343173) (lf 10000343173)) (node (lf 131404458746023) (lf 1144001175226892318) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396644407632368042000) (lf 950363986925699122) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 139104664576213)) (node (node (lf 112711552835717) (lf 10201333784) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292339) (lf 112161729740876) (lf 12819292339) (lf 12819292339)) (node (lf 8120901705) (lf 7010609499510527197192) (lf 8120901705) (lf 8120901705)) (lf 140204578824383)) (node (node (lf 7822230218758660702340) (lf 100067235512366) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638307647519) (lf 1071979315988381704) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990851) (lf 6936777503711955402790) (lf 1990851) (lf 1990851)) (lf 3227955)) (node (node (lf 1026915284114751620) (lf 13690994764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877768) (lf 1071979317867429924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16980467885) (lf 9003083068043453907004) (lf 16980467885) (lf 16980467885)) (lf 3285391))) (node (node (node (lf 1368199) (lf 95668451344430) (lf 1368199) (lf 1368199)) (node (lf 92484965266054652776169490) (lf 819750793317302312) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1745107) (lf 1044957721713770556) (lf 1745107) (lf 1745107)) (lf 17114783987)) (node (node (lf 11745353867) (lf 83570937561112) (lf 11745353867) (lf 11745353867)) (node (lf 12953493657) (lf 819754092120686644) (lf 12953493657) (lf 12953493657)) (node (lf 1810587) (lf 6936723450620822208532) (lf 1810587) (lf 1810587)) (lf 141304157569216)) (node (node (lf 12282159239) (lf 112162266251316) (lf 12282159239) (lf 12282159239)) (node (lf 1144019871287656606) (lf 950363984375562252) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876133) (lf 846770192460939306) (lf 1876133) (lf 1876133)) (lf 3277117)) (node (node (lf 22542605918217) (lf 1966176) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 1004417077253636134) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 69826438291503) (lf 3416479)))) (node (node (node (node (lf 155655) (lf 1409187) (lf 155655) (lf 155655)) (node (lf 1053937981793255562) (lf 94568604172318) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912724033677) (lf 1044951123436044330) (lf 114912724033677) (lf 114912724033677)) (lf 9372022478413690945710)) (node (node (lf 900803497552822404) (lf 98965710602256) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 64325524299797) (lf 16106913832) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 140752455336016) (lf 680007) (lf 680007)) (lf 17114816755)) (node (node (lf 5436219409) (lf 12080021544) (lf 5436219409) (lf 5436219409)) (node (lf 1423172670715281460) (lf 927853679867445324) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 138553297895628) (lf 936838887815643172) (lf 138553297895628) (lf 138553297895628)) (lf 3440927)) (node (node (lf 999903581552459926) (lf 13422362682) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 97926681079912863791333380) (lf 950362885400789012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 140750239547440) (lf 1908841) (lf 1908841)) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 13825761358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770743847) (lf 9297969747952281223198) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712209) (lf 122608700391472) (lf 1712209) (lf 1712209)) (lf 16846348531)) (node (node (lf 1206973497100812292) (lf 86871619387416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915996881045) (lf 98967590207540) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826967) (lf 1153011673687425032) (lf 1826967) (lf 1826967)) (lf 2089087)) (node (node (lf 10182981059645083369476) (lf 1409082) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356211759) (lf 116007603929096) (lf 35738356211759) (lf 35738356211759)) (node (lf 106994141370981130044981282) (lf 1153055656032239652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162411)) (node (node (lf 1368227) (lf 138551351017536) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 122606552743972) (lf 13490512007) (lf 13490512007)) (node (lf 1958123) (lf 7674701321951836094524) (lf 1958123) (lf 1958123)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 89620801339422) (lf 11074117765) (lf 11074117765)) (node (lf 35737416622121) (lf 918821193455861790) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 1044951123972915250) (lf 132505178595473) (lf 132505178595473)) (lf 139104664330421)) (node (node (lf 918828891648401546) (lf 139648178307096) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292327) (lf 139649520484472) (lf 12819292327) (lf 12819292327)) (node (lf 14564270233) (lf 1153024867827154952) (lf 14564270233) (lf 14564270233)) (lf 9445881521099197104318)) (node (node (lf 2080579607) (lf 112161863598126) (lf 2080579607) (lf 2080579607)) (node (lf 106115691372719) (lf 140752454746120) (lf 106115691372719) (lf 106115691372719)) (node (lf 7852597349) (lf 7010609516003201613862) (lf 7852597349) (lf 7852597349)) (lf 3359031)) (node (node (lf 88858040197222780681601030) (lf 139651667968076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514274869385) (lf 950352991003951142) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517069) (lf 1153049060707205182) (lf 16980517069) (lf 16980517069)) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 927840490224205876) (lf 22541666230281) (lf 22541666230281)) (node (lf 100617462112403) (lf 900818886352863272) (lf 100617462112403) (lf 100617462112403)) (node (lf 1744981) (lf 140751649865788) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 13892968607) (lf 95668115193886) (lf 13892968607) (lf 13892968607)) (node (lf 12886392984) (lf 954862083492184116) (lf 12886392984) (lf 12886392984)) (node (lf 2056403) (lf 9002812830075578630164) (lf 2056403) (lf 2056403)) (lf 3318163)) (node (node (lf 10268893333) (lf 16107601972) (lf 10268893333) (lf 10268893333)) (node (lf 1581121) (lf 1004417075508805644) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7010609518202224869418) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 57727112241161) (lf 1966200) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 1071979318001647654) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13503584176538449985582) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (node (lf 11611234445) (lf 783713203023888414) (lf 11611234445) (lf 11611234445)) (node (lf 8117504253868195217548) (lf 1098994318964588586) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419363561)) (node (node (lf 2885787659) (lf 109960827043856) (lf 2885787659) (lf 2885787659)) (node (lf 12148170917) (lf 810743601981456430) (lf 12148170917) (lf 12148170917)) (node (lf 974871) (lf 140753059438696) (lf 974871) (lf 974871)) (lf 1711436586065756220)) (node (node (lf 114908697043081) (lf 13422362664) (lf 114908697043081) (lf 114908697043081)) (node (lf 139101174472885) (lf 116556286394452) (lf 139101174472885) (lf 139101174472885)) (node (lf 1040479) (lf 7010564478907416199204) (lf 1040479) (lf 1040479)) (lf 3178789)) (node (node (lf 4362330129) (lf 786490) (lf 4362330129) (lf 4362330129)) (node (lf 125908377215173) (lf 1004410478975811604) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757367775272) (lf 140751447654448) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 1335392) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567662002218) (lf 1080963976730689566) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 53331750412361) (lf 127558314950704) (lf 53331750412361) (lf 53331750412361)) (lf 2007157)) (node (node (lf 1207006482449645572) (lf 98966247473176) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1499191) (lf 113261241024570) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 8560036922513145774088) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14093884496544365527102)) (node (node (lf 117110136283283) (lf 13825835086) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956079) (lf 1004406080123928584) (lf 69823350956079) (lf 69823350956079)) (node (lf 1876163) (lf 1153014974235623462) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 10773132748219717271556) (lf 116561655005256) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1646665) (lf 950363985986175012) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 1153025970828460092) (lf 16846282987) (lf 16846282987)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 98967590559796) (lf 13221798021) (lf 13221798021)) (node (lf 11215908654132681310224) (lf 954849990474891294) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132505178546321) (lf 140752455090226) (lf 132505178546321) (lf 132505178546321)) (lf 1103514964915290292)) (node (node (lf 11745239179) (lf 94568201322520) (lf 11745239179) (lf 11745239179)) (node (lf 16577388711) (lf 95665565155374) (lf 16577388711) (lf 16577388711)) (node (lf 680011) (lf 1153019370537369612) (lf 680011) (lf 680011)) (lf 141304359002305)) (node (node (lf 10268893331) (lf 16107552814) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117039) (lf 1004393985764278284) (lf 140200686117039) (lf 140200686117039)) (node (lf 7852564517) (lf 8560145025396877279270) (lf 7852564517) (lf 7852564517)) (lf 3522871)) (node (node (lf 127005875364007) (lf 13825409102) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 1004400584578973734) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980418733) (lf 1153055658985029712) (lf 16980418733) (lf 16980418733)) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 100066497855542) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8929043885775664726162) (lf 100062001020968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 1044951124778221630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693419988264583256)) (node (node (lf 927837191354318982) (lf 105563719991326) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 34638710399003) (lf 100062001053750) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056347) (lf 1153024868632461332) (lf 2056347) (lf 2056347)) (lf 3293449)) (node (node (lf 14563877001) (lf 12214288438) (lf 14563877001) (lf 14563877001)) (node (lf 4362575921) (lf 1071979316256817164) (lf 4362575921) (lf 4362575921)) (node (lf 7047274535) (lf 8560145027595900534826) (lf 7047274535) (lf 7047274535)) (lf 3522881)) (node (node (lf 57727649128457) (lf 17046683768) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 140752454991910) (lf 13893214411) (lf 13893214411)) (lf 132507192058063) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 1335354) (lf 1204359) (lf 1204359)) (node (lf 846771849111306380) (lf 9371729702649489375262) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322848423588720623686) (lf 116010422517808) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 16175145169)) (node (node (lf 10403029131) (lf 9664462864) (lf 10403029131) (lf 10403029131)) (node (lf 134702322573477) (lf 95669055324206) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 140753864646772) (lf 1777863) (lf 1777863)) (lf 16980599029)) (node (node (lf 10403094675) (lf 786472) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550132) (lf 950340894362599432) (lf 138551351550132) (lf 138551351550132)) (node (lf 1826975) (lf 7674692301558441803812) (lf 1826975) (lf 1826975)) (lf 3309861)) (node (node (lf 6509764625) (lf 17046683706) (lf 6509764625) (lf 6509764625)) (node (lf 8412670172896167502018) (lf 1071972719723921428) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080992019110461640) (lf 8560136024794692288562) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490133))) (node (node (node (lf 2483200005) (lf 1966275) (lf 2483200005) (lf 2483200005)) (node (lf 131403384971431) (lf 864777994169171998) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388905489) (lf 17180549168) (lf 44535388905489) (lf 44535388905489)) (lf 66528306045013)) (node (node (lf 112711552835723) (lf 109961363914776) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437260579116744491030) (lf 109962706288712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385241) (lf 855758700152225800) (lf 5973385241) (lf 5973385241)) (lf 141304358985919)) (node (node (lf 117110136283269) (lf 1409144) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705591) (lf 1004417075240370184) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892547) (lf 936839987327270950) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 99517413499013) (lf 138551887888456) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 1004417077119418404) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980517099) (lf 8560226102284798001212) (lf 16980517099) (lf 16980517099)) (lf 3228009))) (node (node (node (lf 1122439) (lf 11544060000) (lf 1122439) (lf 1122439)) (node (lf 11215908654132681310224) (lf 1134993975838244894) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1080978823360086160) (lf 1004410481660166204) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8523817079)) (node (node (lf 13892722823) (lf 9297942723055982067736) (lf 13892722823) (lf 13892722823)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 6936714443421567451156) (lf 1827037) (lf 1827037)) (lf 1157564759124345024)) (node (node (lf 10671546515) (lf 100067638165556) (lf 10671546515) (lf 10671546515)) (node (lf 140200551833759) (lf 122604942131212) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241477) (lf 9002947947960004640806) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 1035923583015338118) (lf 16107864148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668971721) (lf 950367284655325222) (lf 128107668971721) (lf 128107668971721)) (lf 1135039063198040236) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 138549404860474) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538661834789) (lf 139646432919592) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 1099000917376532542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523849851)) (node (node (lf 26939175837705) (lf 116558836432926) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 1144014369366736950) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 6936723459416915230756) (lf 6510321741) (lf 6510321741)) (lf 3260685)) (node (node (lf 10671579283) (lf 113261912113206) (lf 10671579283) (lf 10671579283)) (node (lf 17248559293) (lf 140752454778892) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 855781789896425520) (lf 16577798375) (lf 16577798375)) (lf 3342661)) (node (node (lf 10994736881380318601250) (lf 86865311236126) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1679437) (lf 950362886877184042) (lf 1679437) (lf 1679437)) (lf 140203773485231) (lf 13087408144))))) (node (node (node (node (node (lf 90117) (lf 13087522846) (lf 90117) (lf 90117)) (node (lf 1053937981860438178) (lf 1134993975837786142) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12249052440094493458444) (lf 1004410480452206634) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 8855513644349823500462)) (node (node (lf 110511187435657) (lf 9664004112) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412501) (lf 113256140750888) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 140752455237700) (lf 729159) (lf 729159)) (lf 17114833147)) (node (node (lf 3288473609) (lf 139648580960286) (lf 3288473609) (lf 3288473609)) (node (lf 68723839311931) (lf 927851480844189768) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832804045) (lf 1153014974101405732) (lf 14832804045) (lf 14832804045)) (lf 3424537)) (node (node (lf 10671579287) (lf 138550679928886) (lf 10671579287) (lf 10671579287)) (node (lf 1663171) (lf 116008409235476) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1044938474622779440) (lf 16577781927) (lf 16577781927)) (lf 3391821))) (node (node (node (lf 1597579) (lf 13423370312) (lf 1597579) (lf 1597579)) (node (lf 34637904994343) (lf 810734800788160542) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893198023) (lf 116011227922480) (lf 13893198023) (lf 13893198023)) (lf 16577896691)) (node (node (lf 11476885643) (lf 1080976070419251216) (lf 11476885643) (lf 11476885643)) (node (lf 12148056213) (lf 954862088592457780) (lf 12148056213) (lf 12148056213)) (node (lf 1728663) (lf 738665108900970504) (lf 1728663) (lf 1728663)) (lf 16980549821)) (node (node (lf 1220629) (lf 11678351406) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 1004393985495842824) (lf 35738356244527) (lf 35738356244527)) (node (lf 827459) (lf 8560226089090658467876) (lf 827459) (lf 827459)) (lf 3260711)) (node (node (lf 352291) (lf 12885688384) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 1004393987374891044) (lf 5302198343) (lf 5302198343)) (node (lf 131957033566408) (lf 9002947954557074407474) (lf 131957033566408) (lf 131957033566408)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 9371810767442782191646) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 1004407182454145074) (lf 114912858317001) (lf 114912858317001)) (lf 139104664576181)) (node (node (lf 774698310208405636) (lf 16107372568) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388647) (lf 131955221168206) (lf 12282388647) (lf 12282388647)) (node (lf 8120901657) (lf 7231970428395444469768) (lf 8120901657) (lf 8120901657)) (lf 140204310388927)) (node (node (lf 954862087049461892) (lf 11677417518) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216672815) (lf 1098994316682887176) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990819) (lf 7010564480006927826982) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 1026919682161262724) (lf 16107798604) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99135754527527676485861384) (lf 1098994318561935396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772262573) (lf 1153052359107919932) (lf 15772262573) (lf 15772262573)) (lf 3342703))) (node (node (node (lf 11208417415) (lf 819754099167117364) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 95661404307496) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728707) (lf 1071972722408276028) (lf 1728707) (lf 1728707)) (lf 16577880247)) (node (node (lf 13892837515) (lf 1144046256949018648) (lf 13892837515) (lf 13892837515)) (node (lf 12886393012) (lf 819754094670823476) (lf 12886393012) (lf 12886393012)) (node (lf 2056415) (lf 1153014973027663892) (lf 2056415) (lf 2056415)) (lf 3252619)) (node (node (lf 1253401) (lf 113261777895476) (lf 1253401) (lf 1253401)) (node (lf 1144019871287591070) (lf 1004407179904008204) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16443547845) (lf 140748897255466) (lf 16443547845) (lf 16443547845)) (lf 3309885)) (node (node (lf 57727112241189) (lf 983136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 1044951123167608870) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 69826438094895) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597612) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 6715398556030482104350) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432077) (lf 1044957720505810986) (lf 14027432077) (lf 14027432077)) (lf 16175194345)) (node (node (lf 900803498022609030) (lf 100065222246416) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 64324987297813) (lf 138546787385384) (lf 64324987297813) (lf 64324987297813)) (node (lf 778311) (lf 1071984268823871592) (lf 778311) (lf 778311)) (lf 17114816747)) (node (node (lf 9731940489) (lf 12214255656) (lf 9731940489) (lf 9731940489)) (node (lf 1423205656064114740) (lf 1080977173957427276) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1826911) (lf 1044925280483147812) (lf 1826911) (lf 1826911)) (lf 3473695)) (node (node (lf 2080579601) (lf 13690830906) (lf 2080579601) (lf 2080579601)) (node (lf 97926681115941660810297348) (lf 950363984912433172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 1044942872669356080) (lf 66527500509225) (lf 66527500509225)) (lf 3457359))) (node (node (node (lf 1089541) (lf 13826023502) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 819741997492781086) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 116012436029488) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 9887797105876965343236) (lf 10200875032) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702859460757) (lf 1144013272942362676) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023623) (lf 747672308155727880) (lf 2023623) (lf 2023623)) (lf 69826975227967)) (node (node (lf 10182981059645284720644) (lf 12886310976) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35738356211743) (lf 122604673695752) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 6567806593440074252326) (lf 1892581) (lf 1892581)) (lf 3195179)) (node (node (lf 1400995) (lf 139650862661696) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 950357388916310052) (lf 15503843527) (lf 15503843527)) (node (lf 2056427) (lf 8560145037491505184828) (lf 2056427) (lf 2056427)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 1134996726899245086) (lf 13221601413) (lf 13221601413)) (node (lf 26941189333009) (lf 9298077834343338311710) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178579145) (lf 1071972721737187378) (lf 132505178579145) (lf 132505178579145)) (lf 1135041812513980628)) (node (node (lf 918828891447050372) (lf 94568201011224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819292311) (lf 819750793585803310) (lf 12819292311) (lf 12819292311)) (node (lf 761931) (lf 1153025967338799112) (lf 761931) (lf 761931)) (lf 9445881518900173848766)) (node (node (lf 1677910023) (lf 113261375242286) (lf 1677910023) (lf 1677910023)) (node (lf 106115691372703) (lf 950340894631034892) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 7674692302657953431590) (lf 7047258181) (lf 7047258181)) (lf 3408183)) (node (node (lf 88859811120685952419553314) (lf 116562057658446) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147913) (lf 1004396186532397094) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517037) (lf 1153052359242137662) (lf 16980517037) (lf 16980517037)) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 98966986227764) (lf 40134926016521) (lf 40134926016521)) (node (lf 133602945163411) (lf 954862082686615592) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 140752455172156) (lf 64327135043605) (lf 64327135043605)) (lf 1144050111280365750)) (node (node (lf 927828394321723526) (lf 98966650126366) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12886376600) (lf 98964100350004) (lf 12886376600) (lf 12886376600)) (node (lf 1728667) (lf 1153019371074240532) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 10268893321) (lf 12080578612) (lf 10268893321) (lf 10268893321)) (node (lf 35738356260913) (lf 1044951121422778380) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449944167) (lf 7674692304856976687146) (lf 7449944167) (lf 7449944167)) (lf 3408193)) (node (node (lf 26940786647049) (lf 16913399932) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1098994318696153126) (lf 1663051) (lf 1663051)) (lf 140203907735787) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (node (lf 12684992677) (lf 1080959578684112926) (lf 12684992677) (lf 12684992677)) (node (lf 1695823) (lf 1099000916034355242) (lf 1695823) (lf 1695823)) (lf 132507192074449)) (node (node (lf 2885902347) (lf 112159850332176) (lf 2885902347) (lf 2885902347)) (node (lf 12148170901) (lf 819750801236213806) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038938879508502) (lf 1099009165123027054) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 14020088513050675216444)) (node (node (lf 114358941221000) (lf 13690830888) (lf 114358941221000) (lf 114358941221000)) (node (lf 139101174472877) (lf 16107110496) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 9002812838871671652388) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 6509813777) (lf 1966138) (lf 6509813777) (lf 6509813777)) (node (lf 117111478853765) (lf 950373880517230612) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196222757233557544) (lf 140753058463792) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 786499) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567662002214) (lf 819742001653530654) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535523123217) (lf 130856849883184) (lf 44535523123217) (lf 44535523123217)) (lf 66528306159701)) (node (node (lf 1207006482650996740) (lf 100065759117336) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 34638307680295) (lf 116559775957050) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 9002758780282980319240) (lf 6510288981) (lf 6510288981)) (lf 14093884494345342271550)) (node (node (lf 99516071190661) (lf 14228488276) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823350956063) (lf 950363984107126792) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 801731996492890150) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 10773348927599102173218) (lf 13422559304) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535120453701) (lf 1004407181514620964) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 7674728343549600366652) (lf 16040943819) (lf 16040943819)) (lf 3228003))) (node (node (node (lf 7231862348606289805445) (lf 100067102187574) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474381430824) (lf 9298113863140357341214) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1080978823360118984) (lf 950363987596787772) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 9298262528114529304756)) (node (node (lf 13892722827) (lf 94568201519128) (lf 13892722827) (lf 13892722827)) (node (lf 105015642841239) (lf 1135002771930955822) (lf 105015642841239) (lf 105015642841239)) (node (lf 679963) (lf 7674692288364302270476) (lf 679963) (lf 679963)) (lf 141304358904001)) (node (node (lf 10671562903) (lf 11677925422) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117023) (lf 950352989259120652) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 8781505954281794551846) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 127005338427527) (lf 138552290541646) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906181) (lf 950362886608748582) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369609389) (lf 1153055660595642472) (lf 15369609389) (lf 15369609389)) (lf 3473785))) (node (node (node (lf 79791760605869319544422404) (lf 112161125400634) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1089970077883973778) (lf 1144014369366392872) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704738771141) (lf 1044957721847988286) (lf 134704738771141) (lf 134704738771141)) (lf 1693419988264484952)) (node (node (lf 927837191354269830) (lf 109961766567966) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 33539064487979) (lf 1144014369366425654) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 1153025968144105492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178765)) (node (node (lf 972861642219094152) (lf 105565330604086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1441187619047702576) (lf 1098994316951322636) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927751) (lf 1153025969620500522) (lf 7449927751) (lf 7449927751)) (lf 3547567)) (node (node (lf 10920940892388331929608) (lf 139654889193596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13758980235) (lf 116009885630506) (lf 13758980235) (lf 13758980235)) (lf 140203907735759) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 1597498) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 6715425577628246376478) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095882) (lf 122607492284464) (lf 12322920488879407095882) (lf 12322920488879407095882)) (lf 17248952529)) (node (node (lf 11476770955) (lf 16107307024) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 819754099771097140) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 140753864745076) (lf 2023641) (lf 2023641)) (lf 16980598973)) (node (node (lf 12013707411) (lf 1966120) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550124) (lf 1004384089891045384) (lf 138551351550124) (lf 138551351550124)) (node (lf 12986944728738600517712) (lf 8560136017098110894116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326245)) (node (node (lf 6510092313) (lf 109964048269376) (lf 6510092313) (lf 6510092313)) (node (lf 8412634141899923931268) (lf 1098994317488193556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131957033582820) (lf 9002857882564526833714) (lf 131957033582820) (lf 131957033582820)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 1335416) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 918821190502924318) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395921) (lf 17181696048) (lf 53331750395921) (lf 53331750395921)) (lf 66528305913909)) (node (node (lf 95117487743109) (lf 112160387203096) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512784544503578662) (lf 131954818515016) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288969) (lf 936823494652854280) (lf 6510288969) (lf 6510288969)) (lf 141304358953151)) (node (node (lf 810731505810817156) (lf 16912842876) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638576082975) (lf 1044951121154342920) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892515) (lf 1044926379994775590) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 125906229502117) (lf 139651399532616) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1044951123033391140) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175161549) (lf 8781587031169715273788) (lf 16175161549) (lf 16175161549)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 11544060024) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381381648) (lf 131951999516702) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1080978823225868432) (lf 950373883201585212) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121147447)) (node (node (lf 11745353873) (lf 819738698957897752) (lf 11745353873) (lf 11745353873)) (node (lf 12953510069) (lf 131953073061934) (lf 12953510069) (lf 12953510069)) (node (lf 1810643) (lf 8560027921910960783380) (lf 1810643) (lf 1810643)) (lf 141304291885248)) (node (node (lf 12282159251) (lf 12080070708) (lf 12282159251) (lf 12282159251)) (node (lf 140200551768223) (lf 950357387305697292) (lf 140200551768223) (lf 140200551768223)) (node (lf 15638241445) (lf 1153035864956862502) (lf 15638241445) (lf 15638241445)) (lf 3522875)) (node (node (lf 1035927981061849222) (lf 14228062292) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035209) (lf 1004410480183771174) (lf 128107132035209) (lf 128107132035209)) (lf 1080992568731861164) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 112161125761100) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661834773) (lf 131954280759336) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 140751649882174) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389615675)) (node (node (lf 44531361882121) (lf 10603986974) (lf 44531361882121) (lf 44531361882121)) (node (lf 94905178124558541550665754) (lf 1144019866924613690) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 7674593222366639472676) (lf 8389402717) (lf 8389402717)) (lf 3293453)) (node (node (lf 10671579275) (lf 116560447045686) (lf 10671579275) (lf 10671579275)) (node (lf 140750441922748) (lf 950349691261059092) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638257863) (lf 140749434142768) (lf 15638257863) (lf 15638257863)) (lf 3408201)) (node (node (lf 10994736874783047434250) (lf 864777994169024542) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388921925) (lf 1004406082405629994) (lf 44535388921925) (lf 44535388921925)) (lf 140203773452463) (lf 94568939913232))))) (node (node (node (node (node (lf 155653) (lf 1335336) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 1144001175226744862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980237) (lf 950373881993625642) (lf 13758980237) (lf 13758980237)) (lf 9372026984762365821102)) (node (node (lf 684626317392527492) (lf 11543904272) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538661720085) (lf 131955220398120) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 1044951125986181200) (lf 974937) (lf 974937)) (lf 16980599027)) (node (node (lf 5435957257) (lf 1409064) (lf 5435957257) (lf 5435957257)) (node (lf 68723570860085) (lf 1080977173688991816) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353237) (lf 846766893926055972) (lf 16980353237) (lf 16980353237)) (lf 3359007)) (node (node (lf 12819095707) (lf 139650191573046) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 122605479002132) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1098981670956531760) (lf 15503777959) (lf 15503777959)) (lf 3457357))) (node (node (node (lf 1335443) (lf 13691543628) (lf 1335443) (lf 1335443)) (node (lf 61026184060967) (lf 1080962877219045406) (lf 61026184060967) (lf 61026184060967)) (node (lf 16040714443) (lf 122608297689136) (lf 16040714443) (lf 16040714443)) (lf 16846332147)) (node (node (lf 13624500363) (lf 1080977169930895376) (lf 13624500363) (lf 13624500363)) (node (lf 16443154597) (lf 98967590010932) (lf 16443154597) (lf 16443154597)) (node (lf 1827015) (lf 6936714436824497684488) (lf 1827015) (lf 1827015)) (lf 16980353213)) (node (node (lf 46732801155093) (lf 12081004596) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244511) (lf 950352988990685192) (lf 35738356244511) (lf 35738356244511)) (node (lf 876647) (lf 1153035864822644772) (lf 876647) (lf 876647)) (lf 3309863)) (node (node (lf 417827) (lf 16107700288) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 950352990869733412) (lf 13893181639) (lf 13893181639)) (node (lf 1925227) (lf 1153035865762168882) (lf 1925227) (lf 1925227)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (node (lf 16040583343) (lf 1080973872335487006) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595529) (lf 1004410480989077554) (lf 132505178595529) (lf 132505178595529)) (lf 139104664461525)) (node (node (lf 918813498284261508) (lf 10201530392) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388631) (lf 11543707744) (lf 12282388631) (lf 12282388631)) (node (lf 14564368585) (lf 7674692286165279014920) (lf 14564368585) (lf 14564368585)) (lf 9445881521099734106334)) (node (node (lf 954862087250813060) (lf 105564793733166) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216672799) (lf 1099000913752653832) (lf 69823216672799) (lf 69823216672799)) (node (lf 8929278100447367282850) (lf 7674647266661679644710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309875)) (node (node (lf 8412526040113556504708) (lf 13691191372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 140751649669156) (lf 114912455614661) (lf 114912455614661)) (node (lf 16980517093) (lf 1153055657642852412) (lf 16980517093) (lf 16980517093)) (lf 3482023))) (node (node (node (lf 13356032135) (lf 98966985719860) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 131953072652328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990867) (lf 1071979319478042684) (lf 1990867) (lf 1990867)) (lf 17114783975)) (node (node (lf 11745353863) (lf 10603528222) (lf 11745353863) (lf 11745353863)) (node (lf 105565331554456) (lf 9371765743541136310324) (lf 105565331554456) (lf 105565331554456)) (node (lf 1826971) (lf 140747420860436) (lf 1826971) (lf 1826971)) (lf 3285391)) (node (node (lf 1677893641) (lf 116560312827956) (lf 1677893641) (lf 1677893641)) (node (lf 9371810785588483047582) (lf 950367282910494732) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443547813) (lf 7010564482205951082538) (lf 16443547813) (lf 16443547813)) (lf 3326269)) (node (node (lf 26940786663433) (lf 16912449632) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 1044957720237375526) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13503584176538450182190) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 11678277678) (lf 1106053) (lf 1106053)) (node (lf 11611234469) (lf 783713200473751582) (lf 11611234469) (lf 11611234469)) (node (lf 13758931085) (lf 1071972721200316458) (lf 13758931085) (lf 13758931085)) (lf 17248952559)) (node (node (lf 900803498022609028) (lf 9664151568) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11363716799950764670996) (lf 16107110440) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 974919) (lf 1099005866588143720) (lf 974919) (lf 974919)) (lf 2072701)) (node (node (lf 14026940557) (lf 475176) (lf 14026940557) (lf 14026940557)) (node (lf 1423205656265465908) (lf 131955086327884) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 794719) (lf 140748494602276) (lf 794719) (lf 794719)) (lf 3490079)) (node (node (lf 4362330137) (lf 13825065018) (lf 4362330137) (lf 4362330137)) (node (lf 97926681115943859833552900) (lf 1004407180440879124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004680) (lf 140750642249776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3539279))) (node (node (node (lf 872488965) (lf 14228676692) (lf 872488965) (lf 872488965)) (node (lf 61027123585067) (lf 7084369466302363254814) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412365) (lf 122609505796144) (lf 53331750412365) (lf 53331750412365)) (lf 16846315699)) (node (node (lf 9887797105876965343236) (lf 11543969816) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702322458773) (lf 100067101835318) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 6936723444023752441864) (lf 1630359) (lf 1630359)) (lf 14093884496544902529118)) (node (node (lf 99516071190675) (lf 13423181896) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956087) (lf 1004400582565707784) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 7010528451209908797478) (lf 1925349) (lf 1925349)) (lf 3244331)) (node (node (lf 1466531) (lf 112163608428616) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 950362886474530852) (lf 15503777927) (lf 15503777927)) (node (lf 1925323) (lf 8781505966376422457404) (lf 1925323) (lf 1925323)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 105564055535656) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622097) (lf 927828392710619166) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724066449) (lf 1098994319501459506) (lf 114912724066449) (lf 114912724066449)) (lf 1135041812513980596)) (node (node (lf 918828891648401540) (lf 900814493675225112) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16577454263) (lf 9371765740242601426990) (lf 16577454263) (lf 16577454263)) (node (lf 1007709) (lf 846753699786522636) (lf 1007709) (lf 1007709)) (lf 9408965512754617893054)) (node (node (lf 3691192343) (lf 116559910174766) (lf 3691192343) (lf 3691192343)) (node (lf 140200686117047) (lf 1004384090159480844) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 9002857875967457067046) (lf 7047258149) (lf 7047258149)) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 13825212494) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 122606686961702) (lf 119311039013061) (lf 119311039013061)) (node (lf 16174915757) (lf 1153055657777070142) (lf 16174915757) (lf 16174915757)) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 107214464286772) (lf 40134926082057) (lf 40134926082057)) (node (lf 819754100241744018) (lf 98962489376808) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 102762974726248130400632900) (lf 1004410481794383934) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13872496543863466164312)) (node (node (lf 927837190414745734) (lf 100066161770526) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 34638710399027) (lf 1135006070466150452) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 8560136008302017871892) (lf 2056395) (lf 2056395)) (lf 3211529)) (node (node (lf 10268876937) (lf 138550545711156) (lf 10268876937) (lf 10268876937)) (node (lf 4362592317) (lf 1044957718492545036) (lf 4362592317) (lf 4362592317)) (node (lf 7986815079) (lf 8560136020396645777450) (lf 7986815079) (lf 7986815079)) (lf 3440961)) (node (node (lf 57727649128485) (lf 17047617662) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302231115) (lf 140748629106726) (lf 5302231115) (lf 5302231115)) (lf 132507192090831) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 11611185293) (lf 783713204634501150) (lf 11611185293) (lf 11611185293)) (node (lf 61028197556295) (lf 140751649718314) (lf 61028197556295) (lf 61028197556295)) (lf 141303419363537)) (node (node (lf 5033517067) (lf 113259361976336) (lf 5033517067) (lf 5033517067)) (node (lf 16443154611) (lf 95669054816302) (lf 16443154611) (lf 16443154611)) (node (lf 1777875) (lf 140753461993582) (lf 1777875) (lf 1777875)) (lf 1711436586065559612)) (node (node (lf 3422724115) (lf 13825065000) (lf 3422724115) (lf 3422724115)) (node (lf 139100905971885) (lf 116009886015530) (lf 139100905971885) (lf 139100905971885)) (node (lf 1827023) (lf 1153019372147982372) (lf 1827023) (lf 1827023)) (lf 3227941)) (node (node (lf 6510092319) (lf 983098) (lf 6510092319) (lf 6510092319)) (node (lf 125908377247941) (lf 1044951121959649300) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404873) (lf 140753863868464) (lf 132506789404873) (lf 132506789404873)) (lf 3424597))) (node (node (node (lf 2483134469) (lf 1597536) (lf 2483134469) (lf 2483134469)) (node (lf 105015105904807) (lf 9297978755151535980574) (lf 105015105904807) (lf 105015105904807)) (node (lf 53331750412305) (lf 134154579509296) (lf 53331750412305) (lf 53331750412305)) (lf 68727597867093)) (node (node (lf 95117487743115) (lf 10201022488) (lf 95117487743115) (lf 95117487743115)) (node (lf 34638307680279) (lf 139649520484410) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385289) (lf 1153012773199069192) (lf 5973385289) (lf 5973385289)) (lf 141304358985975)) (node (node (lf 117108257235077) (lf 1409120) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148527) (lf 1004407179635572744) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925351) (lf 846767993437683750) (lf 1925351) (lf 1925351)) (lf 3457327)) (node (node (lf 10773348921001831055364) (lf 16107765832) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874309) (lf 950367284521107492) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 8560172059089269456956) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 1105927) (lf 11544059962) (lf 1105927) (lf 1105927)) (node (lf 1369121227842846736) (lf 131951999320094) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 941365585509941392) (lf 1004407183125233724) (lf 941365585509941392) (lf 941365585509941392)) (lf 1135041811574325428)) (node (node (lf 10671497351) (lf 783709901938868248) (lf 10671497351) (lf 10671497351)) (node (lf 135802505322675) (lf 1144009971319914542) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007691) (lf 1153024868095590412) (lf 1007691) (lf 1007691)) (lf 141304224686273)) (node (node (lf 10268893319) (lf 138550143057966) (lf 10268893319) (lf 10268893319)) (node (lf 105015642808479) (lf 1004396184787566604) (lf 105015642808479) (lf 105015642808479)) (node (lf 1908965) (lf 1153025969352065062) (lf 1908965) (lf 1908965)) (lf 3391803)) (node (node (lf 819750800901554310) (lf 139651802185806) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 1004406082137194534) (lf 119310502109321) (lf 119310502109321)) (lf 16980222125) (lf 3506553))) (node (node (node (lf 79791760605869320014209030) (lf 113260637044794) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1089971177395601554) (lf 105557411708968) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330671253) (lf 1071979319612260414) (lf 121510330671253) (lf 121510330671253)) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 112160789856286) (lf 1187857) (lf 1187857)) (node (lf 33539064487963) (lf 9371810780636921724982) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 1153055654958497812) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (node (lf 12953575613) (lf 1099000914021089292) (lf 12953575613) (lf 12953575613)) (node (lf 7449927719) (lf 1153055656434892842) (lf 7449927719) (lf 7449927719)) (lf 3227973)) (node (node (lf 1400875) (lf 783713199668396062) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 122606955397162) (lf 15772278987) (lf 15772278987)) (lf 140203907735727) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (node (lf 26941189349415) (lf 7527082316872943042590) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879407095878) (lf 116011093688368) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 141303419314385)) (node (node (lf 13624254603) (lf 9664659472) (lf 13624254603) (lf 13624254603)) (node (lf 12685058213) (lf 98967589699636) (lf 12685058213) (lf 12685058213)) (node (lf 1777815) (lf 630578717843881992) (lf 1777815) (lf 1777815)) (lf 17249050869)) (node (node (lf 12013723795) (lf 983080) (lf 12013723795) (lf 12013723795)) (node (lf 138551150149804) (lf 950349690455752712) (lf 138551150149804) (lf 138551150149804)) (node (lf 843877) (lf 9002857874867945439268) (lf 843877) (lf 843877)) (lf 3162407)) (node (node (lf 6510092305) (lf 112163071557696) (lf 6510092305) (lf 6510092305)) (node (lf 8412670170696942895236) (lf 140751649538068) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110461640) (lf 1153024870645727282) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 1597560) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 927828389891883038) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 950362887414054962) (lf 53331750363153) (lf 53331750363153)) (lf 68727329169461)) (node (node (lf 112709673787525) (lf 113259898847256) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578646) (lf 109962706485320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120967257) (lf 1044909887320358920) (lf 8120967257) (lf 8120967257)) (lf 141304358887615)) (node (node (lf 954846693886673028) (lf 17047060606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705583) (lf 1044957718224109576) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990891) (lf 1098969576328527910) (lf 1990891) (lf 1990891)) (lf 3309873)) (node (node (lf 810742502000967812) (lf 113263388508236) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877828) (lf 1044957720103157796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175161517) (lf 1153035866433257532) (lf 16175161517) (lf 16175161517)) (lf 3342697))) (node (node (node (lf 11208302727) (lf 810743601377476654) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1135039058096914462) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1004417078730031164) (lf 1728595) (lf 1728595)) (lf 8523800691)) (node (node (lf 13892837521) (lf 954846690329395224) (lf 13892837521) (lf 13892837521)) (node (lf 12282405017) (lf 1135002771931267118) (lf 12282405017) (lf 12282405017)) (node (lf 1810635) (lf 9002749779680795328532) (lf 1810635) (lf 1810635)) (lf 1157564759124345024)) (node (node (lf 10671546503) (lf 105565196386356) (lf 10671546503) (lf 10671546503)) (node (lf 864796144030826654) (lf 950362884863918092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2007269) (lf 1153049059096592422) (lf 2007269) (lf 2007269)) (lf 3178813)) (node (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668906121) (lf 936839987528859686) (lf 128107668906121) (lf 128107668906121)) (lf 1135035764260307116) (lf 3375485))) (node (node (node (lf 84122371432581) (lf 113260637388878) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299827) (lf 1144019866924613672) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 140752455188542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833459)) (node (node (lf 3288473613) (lf 16107421726) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550600218) (lf 116554675683386) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 8560036937906308562980) (lf 6241820749) (lf 6241820749)) (lf 3227925)) (node (node (lf 86871821664394) (lf 12214599734) (lf 86871821664394) (lf 86871821664394)) (node (lf 565315) (lf 950350790772703252) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 855787287454646320) (lf 15638257831) (lf 15638257831)) (lf 3424585)) (node (node (lf 10994736881380117200906) (lf 86867861372958) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 44535388872717) (lf 950363986388828202) (lf 44535388872717) (lf 44535388872717)) (lf 140203773255855) (lf 10939990040))))) (node (node (node (node (node (lf 90119) (lf 1597480) (lf 90119) (lf 90119)) (node (lf 1053936882281627786) (lf 954857689606422558) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432133) (lf 1004417077522071594) (lf 14027432133) (lf 14027432133)) (lf 9372026984762097385646)) (node (node (lf 900799099506311300) (lf 95667175669776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325524299813) (lf 131955623100456) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 1098994321514725456) (lf 729111) (lf 729111)) (lf 16980599019)) (node (node (lf 44533509398537) (lf 11677319208) (lf 44533509398537) (lf 44533509398537)) (node (lf 68723839311925) (lf 131954817892424) (lf 68723839311925) (lf 68723839311925)) (node (lf 16980353229) (lf 855774093315014692) (lf 16980353229) (lf 16980353229)) (lf 3408159)) (node (node (lf 12819095703) (lf 12885426234) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 950357387842568212) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 140750105313328) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055))) (node (node (node (lf 1597587) (lf 13691805772) (lf 1597587) (lf 1597587)) (node (lf 61027123601455) (lf 810734802398773278) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297862) (lf 116011630624816) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515)) (node (node (lf 1155085) (lf 131951059795984) (lf 1155085) (lf 1155085)) (node (lf 16443154581) (lf 131953476337716) (lf 16443154581) (lf 16443154581)) (node (lf 2023647) (lf 8560027915313891016712) (lf 2023647) (lf 2023647)) (lf 9445872513900345000124)) (node (node (lf 10182836929063844724740) (lf 12215222326) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823350956091) (lf 1004396184519131144) (lf 69823350956091) (lf 69823350956091)) (node (lf 942187) (lf 1153049058962374692) (lf 942187) (lf 942187)) (lf 3457321)) (node (node (lf 1351843) (lf 12885884992) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 116009482977316) (lf 15503794375) (lf 15503794375)) (node (lf 7449960491) (lf 1153055656971763762) (lf 7449960491) (lf 7449960491)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 94568940027934) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260774) (lf 1080976071358775326) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858284177) (lf 950373882530496562) (lf 114912858284177) (lf 114912858284177)) (lf 139104664461493)) (node (node (lf 7527046280383705464964) (lf 138548666662936) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577388723) (lf 16107536504) (lf 16577388723) (lf 16577388723)) (node (lf 14564368537) (lf 8560136001704948105224) (lf 14564368537) (lf 14564368537)) (lf 9445881521099733975230)) (node (node (lf 1237015) (lf 109962840309806) (lf 1237015) (lf 1237015)) (node (lf 69823216607263) (lf 140751649439752) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876069) (lf 1153019372282200102) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 30239724216359) (lf 138552156323916) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147973) (lf 140752454975524) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175112365) (lf 8560226103384309628990) (lf 16175112365) (lf 16175112365)) (lf 3309941))) (node (node (node (lf 1122313) (lf 918833290969448500) (lf 1122313) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 1144009971319816232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728659) (lf 1098994320172548156) (lf 1728659) (lf 1728659)) (lf 17114783927)) (node (node (lf 13892837511) (lf 11544018974) (lf 13892837511) (lf 13892837511)) (node (lf 12215287960) (lf 7822338320538517733428) (lf 12215287960) (lf 12215287960)) (node (lf 1728715) (lf 6936777493816350752788) (lf 1728715) (lf 1728715)) (lf 3293443)) (node (node (lf 10330573011789929414664) (lf 12080382004) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1144019320927797406) (lf 1004410478438940684) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369543845) (lf 1153019372550635562) (lf 15369543845) (lf 15369543845)) (lf 3350935)) (node (node (lf 57727649128487) (lf 17046683744) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 1071972720931880998) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13503516619794991923246) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 13087653934) (lf 1138821) (lf 1138821)) (node (lf 12684992683) (lf 7084333437505344225310) (lf 12684992683) (lf 12684992683)) (node (lf 14832738445) (lf 1071979318270083114) (lf 14832738445) (lf 14832738445)) (lf 16175194321)) (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 12685058227) (lf 139654083887144) (lf 12685058227) (lf 12685058227)) (node (lf 581655) (lf 1099005867393450088) (lf 581655) (lf 581655)) (lf 1711436586065756252)) (node (node (lf 14026940553) (lf 12885426216) (lf 14026940553) (lf 14026940553)) (node (lf 106115557138605) (lf 131955220545614) (lf 106115557138605) (lf 106115557138605)) (node (lf 778319) (lf 6936777502612443775012) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 6509813785) (lf 14227767354) (lf 6509813785) (lf 6509813785)) (node (lf 117111747322053) (lf 950367283447365652) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 1044949469739221040) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293521))) (node (node (node (lf 2483101701) (lf 786467) (lf 2483101701) (lf 2483101701)) (node (lf 61027123585063) (lf 819742000042917918) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523155985) (lf 127557509644336) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056519836713138)) (node (node (lf 1207006482650996746) (lf 95667712540696) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9002857884217955877012) (lf 109962706092090) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (lf 14093884496544902398014)) (node (node (lf 117108257235091) (lf 13691617356) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356146207) (lf 950362884595482632) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990885) (lf 8560054953404329705510) (lf 1990885) (lf 1990885)) (lf 3260715)) (node (node (lf 1351717) (lf 113263120072776) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1004406082002976804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925291) (lf 9002866895261339729980) (lf 1925291) (lf 1925291)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 10939727912) (lf 13221666949) (lf 13221666949)) (node (lf 35737416572945) (lf 9298086841542593069086) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579089) (lf 140751649783858) (lf 132505178579089) (lf 132505178579089)) (lf 1135041812513849524)) (node (node (lf 10671497355) (lf 954857689203769368) (lf 10671497355) (lf 10671497355)) (node (lf 12282290327) (lf 864786790262194222) (lf 12282290327) (lf 12282290327)) (node (lf 761883) (lf 936825693676109836) (lf 761883) (lf 761883)) (lf 141304359002353)) (node (node (lf 3691241495) (lf 11677728814) (lf 3691241495) (lf 3691241495)) (node (lf 106115691307167) (lf 950350790235832332) (lf 106115691307167) (lf 106115691307167)) (node (lf 7852564549) (lf 1153024869840420902) (lf 7852564549) (lf 7852564549)) (lf 3506487)) (node (node (lf 88859811120682653817520134) (lf 16107814990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 950357389050527782) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980418765) (lf 1153049061109858372) (lf 16980418765) (lf 16980418765)) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 1144013272338382900) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1089971177462849698) (lf 100059450884136) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 102762089264516544363790356) (lf 1004417078864248894) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1693419988264583272)) (node (node (lf 927837191354318986) (lf 10603675678) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 34638710399019) (lf 864791188308705334) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 9002857866071852417044) (lf 1663131) (lf 1663131)) (lf 3227913)) (node (node (lf 14563877013) (lf 139650057355316) (lf 14563877013) (lf 14563877013)) (node (lf 4362592305) (lf 1071972719187050508) (lf 4362592305) (lf 4362592305)) (node (lf 7047274567) (lf 1153024870108856362) (lf 7047274567) (lf 7047274567)) (lf 3506497)) (node (node (lf 57727112224777) (lf 16912449656) (lf 57727112224777) (lf 57727112224777)) (node (lf 5167996939) (lf 140751649685542) (lf 5167996939) (lf 5167996939)) (lf 140203907735783) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 13087719478) (lf 1138823) (lf 1138823)) (node (lf 12684992653) (lf 9297942726354516951070) (lf 12684992653) (lf 12684992653)) (node (lf 100949364644900102929465414) (lf 140752455024682) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17248952553)) (node (node (lf 1155211) (lf 116557896908816) (lf 1155211) (lf 1155211)) (node (lf 134702859460787) (lf 95669055127598) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 140753462091886) (lf 1827033) (lf 1827033)) (lf 1711436585662906428)) (node (node (lf 10134659219) (lf 14227767336) (lf 10134659219) (lf 10134659219)) (node (lf 105565801316524) (lf 1004379691844468744) (lf 105565801316524) (lf 105565801316524)) (node (lf 2089183) (lf 7010609514903689986084) (lf 2089183) (lf 2089183)) (lf 3260709)) (node (node (lf 4362280977) (lf 16912449594) (lf 4362280977) (lf 4362280977)) (node (lf 117111747289221) (lf 1044957719029415956) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388489) (lf 7010609522600271380530) (lf 132506789388489) (lf 132506789388489)) (lf 3473749))) (node (node (node (lf 4630618117) (lf 1966243) (lf 4630618117) (lf 4630618117)) (node (lf 11745452199) (lf 9371765731446508404766) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 134155384815664) (lf 53331750395977) (lf 53331750395977)) (lf 68727597867061)) (node (node (lf 112709673787531) (lf 105563317338136) (lf 112709673787531) (lf 112709673787531)) (node (lf 34638307581975) (lf 954873083708735560) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 846751500763267080) (lf 8120901717) (lf 8120901717)) (lf 141304358985967)) (node (node (lf 117110136316053) (lf 1966252) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576148511) (lf 950367282642059272) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990887) (lf 855775192826642470) (lf 1990887) (lf 1990887)) (lf 3178801)) (node (node (lf 10773348927598900822020) (lf 13422755912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120437257) (lf 950373881590972452) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 1153029269363392572) (lf 15772246187) (lf 15772246187)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 112163273670732) (lf 2617319431) (lf 2617319431)) (node (lf 1369129474381430800) (lf 86869472444446) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1080978823360118928) (lf 950367286131720252) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023543)) (node (node (lf 11745239175) (lf 7084333434206809341976) (lf 11745239175) (lf 11745239175)) (node (lf 105015642742935) (lf 864786792409727022) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 6567779561946705330196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304291885296)) (node (node (lf 12282175639) (lf 139649654702126) (lf 12282175639) (lf 12282175639)) (node (lf 140200551833775) (lf 116007872364556) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443580645) (lf 8560226090190170095654) (lf 16443580645) (lf 16443580645)) (lf 3440955)) (node (node (lf 1035927981531652258) (lf 14227865684) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595131529) (lf 1004407181648838694) (lf 128106595131529) (lf 128106595131529)) (lf 1135039063198040268) (lf 3539321))) (node (node (node (lf 79791760605869320014209028) (lf 10939727930) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1482805) (lf 6442926120) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1098994320306765886) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 1140957193) (lf 113260301500446) (lf 1140957193) (lf 1140957193)) (node (lf 67624059232307) (lf 131953609932854) (lf 67624059232307) (lf 67624059232307)) (node (lf 6510321749) (lf 747687701318516772) (lf 6510321749) (lf 6510321749)) (lf 3244301)) (node (node (lf 3959676955) (lf 112162400469046) (lf 3959676955) (lf 3959676955)) (node (lf 17248559295) (lf 140751649472524) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 846774590507466800) (lf 16040927463) (lf 16040927463)) (lf 3293509)) (node (node (lf 10994520702000933650442) (lf 819741997224230942) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8634004080183119200394) (lf 950357389318963242) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507191861423) (lf 10939924496)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 34637904994347) (lf 7600869293167915466782) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920488879339946054) (lf 122608163455024) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1153054011731804368)) (node (node (lf 1400971) (lf 138548129792016) (lf 1400971) (lf 1400971)) (node (lf 12685058197) (lf 900818893063913524) (lf 12685058197) (lf 12685058197)) (node (lf 1728711) (lf 6936606350433440595976) (lf 1728711) (lf 1728711)) (lf 17249050813)) (node (node (lf 12013756563) (lf 16912449576) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 1004392885984198664) (lf 1564735) (lf 1564735)) (node (lf 876645) (lf 1153024869706203172) (lf 876645) (lf 876645)) (lf 3211559)) (node (node (lf 303139) (lf 113262583201856) (lf 303139) (lf 303139)) (node (lf 8412670172895966150788) (lf 140752454844436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108541542600) (lf 8560145031993947045938) (lf 128108541542600) (lf 128108541542600)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 16912769148) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 86869472133150) (lf 12819226791) (lf 12819226791)) (node (lf 12396644407632502259728) (lf 855781791305809970) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 112434676543674628493180980)) (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503480342) (lf 131955086950476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288921) (lf 140746615554056) (lf 6510288921) (lf 6510288921)) (lf 140204578889919)) (node (node (lf 954862087250813074) (lf 98967723868206) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216705567) (lf 1071972718918615048) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 140748628820006) (lf 1925283) (lf 1925283)) (lf 3162419)) (node (node (lf 1026919682631049378) (lf 116561923440716) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135164195684672269221896) (lf 1071972720797663268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980467917) (lf 1153049060572987452) (lf 16980467917) (lf 16980467917)) (lf 3162479))) (node (node (node (lf 13355786375) (lf 878300895061114926) (lf 13355786375) (lf 13355786375)) (node (lf 32439284441139) (lf 1134993975838441502) (lf 32439284441139) (lf 32439284441139)) (node (lf 696403) (lf 1044951124644003900) (lf 696403) (lf 696403)) (lf 8523800631)) (node (node (lf 13892968593) (lf 954846691940007960) (lf 13892968593) (lf 13892968593)) (node (lf 12953510041) (lf 1135002771931463726) (lf 12953510041) (lf 12953510041)) (node (lf 2056413) (lf 1153011674492731412) (lf 2056413) (lf 2056413)) (lf 141304291786944)) (node (node (lf 12282224791) (lf 109963242962996) (lf 12282224791) (lf 12282224791)) (node (lf 1144019871287656622) (lf 1004406080392364044) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876165) (lf 801734195516145706) (lf 1876165) (lf 1876165)) (lf 3244349)) (node (node (lf 26940786663461) (lf 139652204838996) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769540) (lf 950373881725190182) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1957999) (lf 3391869))) (node (node (node (lf 110510650499205) (lf 83572547584016) (lf 110510650499205) (lf 110510650499205)) (node (lf 29140480991253) (lf 954875276826345512) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1044951125180874820) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523833451)) (node (node (lf 5435957261) (lf 10604183582) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 1144052852273938490) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 9002758795676143108132) (lf 8389369941) (lf 8389369941)) (lf 3277077)) (node (node (lf 1302559) (lf 16107618358) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 950352989795991572) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 882808885621522480) (lf 16040911047) (lf 16040911047)) (lf 3457353)) (node (node (lf 96218878664843) (lf 131951998861342) (lf 96218878664843) (lf 96218878664843)) (node (lf 12249052440094493458500) (lf 1004407181917274154) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 9372026984762366017742) (lf 13087473688))))))
set_option maxRecDepth 524288 in
private def p26710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x622363c5170d8d1b2e28b86ca9d4b0d347524e6b8cc239aa77cc15102e50f0e21c83c29def0e9c2584ef59d1e19c2779c5370b353bc627d86790cb23b6a777c14d057d11e6230864508f138fe3328e3e9ddb191432085ea9dd716e47464ee98af2167a773c46b186916762ad859c9dcb033c771c0d500513b8604183e09dbf11440418173095a0f9a76dc4bd1db53b7632d86709db73aac3494ed98f9a19b24ffc9ff06e539ee0d38e7a9c7738ec1b94ed78982162c33946878d0e1a142a2477d8fa21df276ac4511d953b4e0a9808302e53af6341835b1d793b4633987cb0fd31fac28887e90d5d1d063e487409d9f1a0428883390cbe1aba766c5170be61b14364866701be0d72741c65b0ce50f0e2c5806b070e0f0a718c4c71d052aee28c83591c6111be22f846e8dcf162c55d43c187460f02005c00b0f461b9a741c6491d0511f6230850508f939c61d28e709d9713240418113012e032c02580471d930f84763c4ad02e51e663d787988f0f1fac3c34e578356395a762c3431d6d3af628b8ebc9d870afc3a487689d83121c24282be9cc711847314e3588c238d275fc58b098201ac1d1843307813af636785f50d9111e61c884789d7714e40144eb98492071c69b4e8388c214147414eb7838e0afa39ac7c50e693ad62308e829d5719c43efceab0fbd3a8675086709d6704e409880289d6304bc0144eaf8bea1b82756c2c3055d3aae3f087cc9d5319ec31b8ea7860a1a4a752c6671d13145c3688e889d47117c31a84709c83138426c8e409d4316443e64e9f80fa01e40144e9d8c7619c274dc6591c853a6615e8e9785f61d2c3aac7e10ea93a5622f838708d93a4e33c8e4e8e931fac3a445f98bf23a32748c6711c0b38143a44e8f9ca61f2a746c6610cca151223ec4c708f91dc63b987709d171fc43c5c7c50f153a2634186c69d0f192428286a69d0b18dc338486d8cb621b2741c13708f93a062be859c9cff02640144e7d891a0f0273dc55b037d39e602c85190696396471b817900511c3e3b9870e9cef13c43534e75850e3452739c2bd0e9b1f443a647038fa21c0a71dce3b0fd139c62f984269cdf145c1a986c709e20622736c68b0d121512735c4650d1218ba733c4611ccd39a61d084b09ccf140c23e4e6588c211f2731c38f08f1398623084788f5b1ebc3d64e5f823609b2046c51706b617d4365408b811600340464e0d8aee155470645fb8bf217ec2a24e5d8cf60c0c3494e5b84be365a2f5c5eb0bde151272cc519069639060af81888ea31dcc3a847939c821e4a72bc5af040939563d28e538fd61fa2728c5110cbe0cb43574e4f8a22197c1a286ae9c9b074416c4e4b874a0f9a724c7e10fbd1e563ca86930fa21f8a3bdc7930fc21dea723c25f05f539163e887949c87144433c8e390d5e1f7c720c7e10fd938fe2bb86c48e1b1ebc3864e3d8f5a1ebc3ea4e3b8fd61da271cc6790d2538de0bd8188836b00f40da4e358a060e3c23d4e338b0a160c2584e318cce1b1a704c1a90b0a3822711c1a905c60b4425885851c45389e0d58e269c5f011c0654e2d8e7e1c42715c5570b3538a62ac8de50b3d389e2d7809b0422081a390c7210e251d7e351855d0bb9033605184f28193032400780cc8e2b1d7c38a4e258ac619323b0c7c10ec118062bb86009c4701940ec4e218e521c423bbc7a30eed387e38e8710881f14d42cd4405880a103c2794e1d8af2151270dc3a9005138661be846b071537662d38dd89c2f046c139c1ad04e538560cf8551050e06ca709c36b04a5384626284b09c1f15542cd4e0d8c161672705c5450b7a166a704c06503b516ce02785b28f731f243dc4e0783460bbc1b58df09c0b1fac3e54e0381fa094237ec6fd0ebf1f243af4df586d20b9212ccdf504b10e7e1bf840d073d0e361be854f08d60e323e3c6fd0f921bda39fc7d90e7d18fe31f81290dd21f1a700c7410f921cb26ffc57d0b3537f607e80a89bf70dfc1cf47b580c2076237ac6f50e431f6c39c4705834e1c1238ec7d90e391bae0d380510ace070a371c6e30e4114a629486eb0f6937e61b882529bef16ac2d684f29beb1c743ec87369be702440fb47438e3e1cae3ed872a84c3045413046e58dca1d0a6f8c091061207dc394875c9bdf1ca4379470186fe01442b3839a8dd31ba438047298fb21ca2004c1a50012015413282b103b51bee3d186fa9bdb1bdc3bac7c90ee937ae0d380510ace07026f4c7c90e2933b631382728f671b8c3d985288e0b09b413780110a5e0712078c7eb0e0903be077801701e1336e6768cdb0512346a676c287051633b26f3c0570ae207322f8c5450be2176a52dc09f0b5e0822522c5810b5218224ffc7cf0fa21db22d1c5a314891dfe3e987c50efd168e4ff858b14b516862d1852b0b41329e0f381df194d37961e983c70961378e2da86029bc330a461384b096c32d845b184b08c53145c1b28bb287d312c427986290a8a1a2c33543e387d212641f145b386fe11dc2b1839e8b6316cc2d884f28b271e9c2c8c7e10f2514762c9851d0b2110061f684008d7f145c25886bf09e5181e2da82088c0b181c29a86048bcf15ac2d385e69bbf090c0ee45bf8b7e37762e785449bb717042e8854490db097c15e486b90da21ac2a2409d898619c204cc099013a13ca6ecc1a3045a0bbc0fc4dd7833e06d26eac0470189) (q (ReplayFast.packedGroup 6 0x3f5e023804b08f53f560ac8ee49fa71a0c7758df09fa3178c6e54fcf9d1a1b2a7e6c0d101ae00a27bec0491ef93f2e33d86928bf31b1c2fc86c89f9311142f9861e9f8f163c3d0871a9f8b1a040a24fc3813e181a7e0c49d095a0f927dfc44d07c5287e0c788ea943b28742168a1e9f7b064c43f4fbb829e3d8a0acc17902b206227dcc65f057928fe12f8a3e8ef31de41c44fb788a2044a766c1791d993ed60bb83050cf63eb27d9c337029e3e7c0bb874f0e1a06026eec5a91bb93ec606d8a5a8f77163c03886f10f753ebe21084569e070fb420d415d82ba3c0a7d6c25f066e3a5c7cf4fa38d063e8a7d5c65b0cb226127d4c49b093a39ba79ccf390ce53e9e52d82189f4b138426f83531e360d4c3634fa38d4e0dd47444f9f829e3e7a7d0c3f709e5107620e81809f3f0cdc4364f9d89f63aaa7cdc65b1ed5374634586cc9a4b37446d282811a493e6611e8e569f2f37a437b4eab8c6e3aaa7cac6371f270c147784f918a6e19420e2c56503893e3e7c68a0b94162b2e1a3833d1455282e505833f15953e367c58339068a28327c5c341066a0d0c52048dd897a23727c4c04f1bf53e1e3598e8f0ce53e163a687ef1d9d237625b84c311b93e0e2bd857909612c4627b847091bf237c25f8b109f0309142134f6d834606d238ac715061939d67b68f811cea36727c0c27d0502347a7b6cd291eda37127bfc65f028b051428d4f7d8ac208540e24f7b8a32145c1b34f79896e18ec27e8f209eef12dc27e863b0cb63c827bac6371deb19e477a86ae9ee719c471ece3d0a352be632c865b15f13dc61088e569edf2f1c635827918a13db613c8da68ea31d443fa4f6b896e18d427f8f20813b02747b4ce8f1d9d3aae7558ea89ecf3b3c19c814d04be3d9632f8e729ec7196c767833904be39ce73987ee9ec31cac39c4f5f874a11141f34f5d8bea1b2a3f4c5f50d9105163f487a4827f0514008813e9eb718d43384f17813e00a222cc42108b1107678b841c9eb31a0419e86ae9eaf0e0c2794f558be6109a7a9c63d1d4d3d4632c86709e9f15747a6c5a90a893a9e33d8ea69e97090c3014f499bda0e227a3c34d1cda1b1a7a2c00d03b51de63bc871a9e87399473081351e83157c1cd4f3f8f0e106279ec3af09613cee33d84d69e731e743ea4f378a6e19323adc2fb0eb61f9a312c6250c993cd61d284269bc708f46f14eeb8b8a3baa799c49b095e05ca798c56307393cbe1d18de681cb038407280288ee701843b94f2d8b163a0a77fc65f1dfd3cae2b38dfa8f571e2c3d54f29874a03aa793c5a90bb53c961c286311cc13c8e1ac81889e433a842384f1f80960e6a3bdc77b0fe13c7620b8e8b0d593c6e25781889e33199c1ac86cc9e2f1e2c3854f15892219c2789c4d50d5917b61fa85ed084d1dee3c5841a84d31dec236415b82b609a2788ce8d0d893c3e34085b18cb21aba212c5b1084a0fda786c3f308213c2e1d184189e1315742ec47d9812e032a0b0c1610fb1164e2c9846c9e0f1a6c2794f058e9221b276dc4f70c763b6a781c15900513c0632c8eff8cf21aba134c26902413bf62b1839a8cab0e8c20e464f8caa14bc32747219bae1c8412d4edf87da106276dc51b0b2611c2766c15902410bde17b84d69d8b38b41324e798cce1b1a738c5590735381e0288567038937ce34186c49be33bb43624de787da105a6efc04f0735329e38c86fb016517c62f8861e8fd70104022847a8fc305843edc05f09611f660ad80288be316a42f847d189f63b6a3e7c0dd1d991f260af8e78801306a400447c5834637c23e1c4c91dbd0f0e25a83c28f83197c76247bf843e381a314c5190c511ef62228e70836b154c0da426183ca329a0d2c1a504c11ebe0f48de68393068c6f941a1834207223b9c1a91bbd09960d2826484c706941314267834a099a0e6c1a10399072e0d081ca83f7068c0fd41f7834607da0fec1a303f907e60d181f887130df41c4438b86fa0e2a0d9c19f036506de0cf81b68833143c20c447188be11c2236c45f08d9146e286851a8d5f144435741818a260602358c5110d611ab628886ac883f143c20f441d8a1e107220bc50f082d106e287841a8363067c0d8475b8ee61d6a3cec7af0f391bbe3e486ee8e271f6c38947858f8a1e12393c7c50e4d124e3e884928f471f443e747478fa21d1a3cdc7e10f351e0e3f0878289af1fac26b47538fd61d4a3b3c7670f851e863b387bc8ef31d9c3bc478f8f461e3a378c7a30de11bfe3e086fe8f3f1f643df44d78f3e135a3cdc7a109ad124e3cd84928f3b1e7424941cf8342073a08ec2950c4e047416282709cc713142818e629df7054c0c446b38a221aca04ec65b013911e628284789c7f145c71f4ed389923b4a71bc5191c6d397e0d68e5e871b00ec1c647b583521ed252dc1ab14b533b60d68cec8c0f06ac30341c5834e07120e1c1a703850e661bf8398873b0dfc1ce462f88ca18ba090c467024106fe0d381be8383069c0e041bd834e06f20edc1a903b507760d481dc83b306a40ec41d78352075a0eac1a903a91206230848088f7118423d447f88c211fa1fbc38307ed0e6e1bf839a875f0e041d7420983560822101c1ab0405081e0d58206840b06ac10244278a2a109a366c5170d991b1628b86c48d93145c3644275835a09d2138c1ad04e109b60d6826c84df06b413741898a32) (ReplayFast.packedGroup 6 0x2a0420187810f0e135c34085e90bca15cc20c4bdb964e302c1ed8c0704aa2a0621d8a808a8f151c2d38c028057001413b804b081a157c1cd83b1172e00aa002c277036200140d9402b9702157c025840d073600ac2d387110e5207ec04780c5168b03d412a402b98162d140154b978a9a15ac7e381b2972315ac2c74b818a2a146410d8221044a2f2c030809701e52d161e78c07020e095258dc0f50189151e28a85191806316411081fb1bb2023c0038c6d20622f6c030829b847e03ca015cb2707ae302a002c5510a9a154c290851f0a8e09dc0158003000a00bc01c8b81044207ec3968741163631645c88c81053631141798266963710341cd8b1b0b66323c6af8b4496372c6c1eb8b968e6f067c39d87371bd21ca40da81b10366000c01c85470a3e15441088b81044207ea5c0cc031702304c20684771f112d7e53a902d041609dc5af821916ce37e439d8de9169b06c45a681b296eb0da436f4b678436089480a8b50969b15445ba854d16da154c5b3802f00722c5c81c8b4c9bc3145c36b4c2d8a2e14641b14a759bc240b413b85150a322d6460f8c25207a2fd453a87110e361c7439487a1207e30b4619809701e6018402a8bcd045640c2616c5150a2e146481b85a90c0a1824618860f0ad215342c78c2d07762cac08580eea07f40fc1228c32a07f086c2d381fb000e08fc8188bcca07b3784612823b184a145c28c836320770b6c7bd4e15866e2b526f0cde104222d626f0d02d04ee145428b8b59183e2fd41778a750e221c743948dd918663784302860d1875378610d81f903ee149400381cd04862f3253ac19f094a129c2548497036a06c470a8de1007230dc20685b3170927e653a89f9066629e281cc4771ff540de2bb85150a2e16a430585fea06b1b8c0e650338a2e1b6c5e350318aea07327c7c5170a323e3a816d023205940be2e18544a05b082c28b8bc720571b6c814c5cb0dbd409e16e901e8b6b145428b85b50b021822541c5150a2e16d42bb860895031454541842f1501409603886ef0e75407602c80ea8417407c80e820b204a0dc4170890e84172fd41058b58a04b407414e8b5f04162fea80ed01d053a08545af501fa04a407c48c50258a32239280ec90d05e640741b8890f2047146448c88e5031e408617088aaa03f063c455501d8522306a80dc5810f69406601a81b0a02b145428c9014a02f086c28a8519043e303c80ac09f00c203ca809c8e7057722b40c7893485730aec24882b8840b027c11b8204815700dc1c48ded015540460178dd6a01b15ac806500f81223d82806c54d1f8e402a7a5c5a90b02183c2108f4aa01700d46eb500987a21c027b0c5a7044209547b081faa00f095437a80aca00b024410e81faa007178c3584feb874610c420c42d7895e1b14363858104820b5c0ee4b05807e042c7f54b01960a2c042188b0a960b10b421b8b04a00316a42eb4fff821e116a7fdc3d70ab201141ce4ff9897610c428d4ff789763a2627d851a9c7b1fc43f9878b0f5a105c241851a9acb131c03e813502e5357e022855907ae0e6a695c5af0ac208342ed4cd1841a06fa51fc9e3147e23fa655c58b1209328e13a82ae8a0f14142838dfa908f06ac0d481ad108e359469582231abd328665181ed03ce07c46504ca3994607bc0f18caa994733446514ac78aca0a9432846e7920a1b9c5634e2f808202226eec1e303ce34126cfc60b1c1d35c62b081c09a0f078c0f38d069adb064c4734d119a220be41768d6c9a2336ac1798d70880b1014368837a8187004c0614cf5850233d267bce3d0ce52a9e446819311dd10161898929080a0c4c1888ea5154e249a668c1e919ed2a9e12f8924947f063c4624a079302265412f896a90b7289c51f8a32908f211c10f82291a65211e6bc821d1a851fee04c8fd70185173e7308142880b1a943688e890cca198425086830d92145c2028021004602646ee8eeb0b9d101618883131d4a0b9c35286d10d061b242d48fe31d12128428b84051c5e173c2f985c507ee3ff42798ff902f9173e18986d10d061b242d485db0aaa0c440df8ea51fc624142e78aa70d461a94744849b06261b4434186c90b52176c2af8e611d4a0c447f18ff912721fec4948337124d1fee503863b1b4d173e6bc8d1103da367a202c31106261a9436886830d9216a47528e890cca198425085170b9e3ff4202817d09e60e0c6ee885110aa211c42d8fb310a5101628b86830da21b2474484a10cca0c4c2e485a90b9e3fdc7fe84051d4a0c447f186611ff63ffc6ee8cd10ff53ffe189880a880b16a420280c31ff605f27fec025004e3a32717c4af093638bc06480cb00fa05ca7fcc6d106f60c4c40588090da20dec1898e890d061b242d486651dd63fe47fdc0db01ba180a7fcc88519a335ec07e8cd0837f15840df4ff78026005474647738b021dca7cbcf971bad3fd636486cb0cca39b27f9c53307353fc627c851a9fdf0d4c7ea44d189f210dc28d40e789a2124a071c0e701c600a27f6c04b1fd7025c0624a1b944e196c50d4fe9809a014423d4fe78be6112430f4fd39fa61a9a7f2c55d0c9904ee730813b1cc93e860748fa09fc709bc316862b0d8d04ee027813a9fc319e43388e8f0d593f7e2fa86cb0d92126c33284df08f639942b18e6c9c6b131471a4fdd8b5a0fda7edc4c507cd3f66369835306f5))) (q (q (ReplayFast.packedGroup 6 0x235660f8b61185a31545678a6511a92d8660f82db20762b3a591c06103a92b3e62a8acd14cb088c10f8bd504722fea049c093000a2b3c5a08a6516c20b6c81d8b69159a088c59181f117c92d8600289f7037606e428c851501de016408785cd094a136424b82e1054a0a8c0448e651bf60f7a532c519159e145c30b8a6506f52d56111822717d1024e0028acf1682024c30b8c3a81272f341b48277186227dc0f48b2b0522135c0498c1b18762d6404f837717ea309411482f90f892d0603082db03a92b3e0028acf185a2d545af8b6116ce2d043da857d0b02187c0878b6906d60944113901696d32cd40f88c7296cf31f45b1c36b044609425b0c68d0a2e1b6a5a0cbcb16822f5a5afcb55000a08e404f8093041a2b525aac68d169b145c5a2c6db18752d061778a0d9682025604a8a0c9683145c28c825114720d1c57d4ad795aa2f3459581e117512b5656a81df03ca2c7a56acb2303d62e8a567c5190a2a03ba50cc195129d283628b851914322b541998a0c9433145c28c8325064e286246ac68d0a2e0b6c36d88d4959b145c28c8f8f143238545664a0f915e063c47448d585b60b7446a8519159e235e5078ad7031e235a567c30318d5235628c8acf141a063446a4b3997e230ec584c1df178d2c0e5d78c1f03be2f5256cc0330a8d2a1602e81d89503075c0ea857d00ba2cf253ecbc703be07ac5f88b4914eb01740ea4a6585b60d9a522c2f30f89281602e857d03b127e628a8517206e29144fbc9f713f22e8c0f68be493f3079c0ef8bbc93ef2ea461881e3179927d65d1822517811ebe28a8517151e29942f18a8486db14643d7836d13ea0d1453047af8a2e14645028a67068229ca1b6c347068627da002d02300090bde1b6836f183d0016002890e85eb0bd417b479f8a3223c22dac8fb033a2202197c191032a2262002c005065e409c2da47818a3210cc472432f865e1cde612837118a917a6199832d064e28aa2dac5170a320d822b9c01d0a89151e37d80a88867065448c432f8a2e14644fc85170a320cbc4fd833f14f90cbe28b8519064a0c9c5024253868a0ce451c42518a2e14645678a0f067e2b62002c29d000a0c541879032847308dc80a420b80ae40c20d9c33715f500ae19d833d14850016002802b047202440fa827720321c6437d87110e521c7401a830f036602a404887290a2a146407a80ef043607dc17c820a8473083c5fa402b84ee001480c87130e720c3c01585170a32083c07e8239181e095410d822706c62ffa11cc2550a2a145c28c821b06c629145ff8223179500ae13b800520321c4c39c823904a2087c015425181224064389873901fa3d8428a851718ea095410d821d148a2f5a11cc00504ee40643898739061e145c28c8363043600ae07e8254800b09dc8168005061e085c01541b397ea06cc612402b96b22d34389873904a22d541298b6304722d9c0158b7084a7145c28c823b06c509465ac84a5094e145c2548519092e09445b083630436094c12a8191033a23ea128c21f04730dbc129420b851e306a0d9c5170a3240fc1b140958a2e1464198832f06462902015c5170a32086c2da836316a2088c5b14005a05a082c13b85150a2e29d4002802b005e06c438887190e361c4c38e87290de21e8439c809504a22dc42d7903716da153411c821b0c0a1824307856903662da2128ca75000a00ac13b902d005e06c4388871d0e261ce410587290e321bc41088094839f015c0e741b38776163a0d0c5170dbd0256017819f043202540d982510342095428a851901ea041c07782450866183c1298c6f06d63172219c5190a2a025c07580550b52145c2ff8569039a2f842058fae8343145c28c8c6517d2015c0d081cd056214940fc82ef086631d2128c5150a32025c03080eb01e603d4121823f04a231941b58c748367145428b8c0f206e302c3d78bcb0486291204ac5150a32086c04b80f301de015407a806f02c6407a015c00514ea40b410582770a2a14640158219012a086c04b84d701e62c9c030821d1645025604a84d71681025628a8519206e06cc04a8b3c836715340d987130e72135c59885150a32094c12a836b01ea2cd412280ee89af145428c8095812e0252015c005205a09dc1088b71162e40dc5b6854d03661c4438e802b0473135c5a882390b69135e28a85190ae2073402a809f047a03ca015c5150a32086c04f802a8127145428c802b80b203ca002ca75205a09dc28a851916be1cdc002809b0056024c5a2825301de03ac11d8059166a0dac598443386c20da412940938436089428a851901de40540858b22805709dc39b85150a3200ac10d8225012603bc07a825a812740541b88bd4805709dc39b810304a9001613b902d14ea2d7c39b80050e221c6438e87290f3e1ddc015809308662e0428a851909ae095407a8107012e03ac02a806120622f82285c5a703f5135e5a285728867019c28a84a5092e0f841f2840b0c32043422b40938a8e00f42a9873708660ec45cb80928867135c1c484d71702145412a80f50ae6142c219843d161e173458445738a2a102c22a450b8a2a146428544d79702145428c83f904aa03d422a84d70a17301c59c85a703f6023c80e44d78a2a10ec217843916050256085901c8127151c1d8838b0712117c27e83f917022f6c2d381f903f60254049850b04aa) (ReplayFast.packedGroup 6 0x236c59e81eb1779236e0f68a648e6f15f4186423985ee0b841b287370472138c26c8a05141a1a9a11cc737047230dc1b282f705c20b6c04980050a2e146426c84970d1a30ec1bb8de1184a185c26b8a3f0c6a1d8c3f58e611cca0dfc151813113ee08640d4805d03fe00a23b1c97b131e0ce44ef423985ee0b8416d84e50126001425482390ec6069c0dc82910546048402c808501a200a428c879f8ffe200c0c7883484731e7c34682390c2e37823cfc2f705c2236c3cf8a0d8daa283246dc73706ca136427186a70f3f0bdc1708a0484730bdc11c83770f3e08fc049479f800a32440f38bf084731e7c17b82e105b6024c00284e509521bf40f38a2b04722ecc46d8bd694570bdc17082db06ca024c27284a9175e2f5446dc1a703720a44151812111b508e626b823893eb16040ed4239800a1e7c37e81e713ea083411c89f693eb0bdc17082db06ca024c13b84e5095208640d381b905220a8c09088db16a21efc5e548db80ba076c04280d115b91bf61b28277177a3184639820d042a1bf23cfc365000a1e7c0d789f709ae08e410c479f800a0bdc16d81af0f3e0ddc3b1479f85ee0d94170837b0c2e283239bc2f705b60d9400282a50e6e307c5818baf045e1e7a39bc2a50e6e236c15384a909ca0a5409082a505ee0b8416d83650126001426c849713ea1b5430b89f70352017456681db043214ac29b853903fe192c3f5802893eb1a746f048db85ee0b6c0028763978e077c0f68bf1045e324239bc2a7052a0a9417b82e105b60da413b8c1b170a1d8c28c82ed0e6e08bc5e682b311b628ac0c78af08e6f2ea401c8c310a9a06dc38b876106111bf660587bf16d9192628c80fd11022264314c18f10fd0c3630b8e0e85df0bbc3e2821516b10bde17b8365000a192418682a3054e145c51c86db0a2e146463e8bc706c20b24314430d8c920bdc1b285170a320c3451c86db18fa0d8416e8a4313e90c36152864905ee0d940028aff0d1a0c3417489f506e21cdc1648b02861b0a54152836504ee145c28c816305ba0d8462a8b8d1766310c08a803906e2049c37e830c95ff192417b80050a2e146436d8aff05ba0d8463e4aff8a2e1b6c1748aff059231f257fc5170db62c2428b86db17e1192617b8365000a145c28c8c1f184a0d8416482c1179a306c57f82a5054e27dc5d48b8503c204545958b45007209dc28c868d0c923fec6148553036e1c5c37f8761024e0c340cd818d11f52bfe51c8b4c95f7268c577c18f116d2b7629c81d300512b3e5d48b2b03de30c2566c03f00ba02140ed80b51d752a0e2be81da9503129424b857d0c320f842cf4a4386e231aa3cfc1ed18c10bde1b282f70f3d28e6271851709b240a43534365861e0c541b28a390f3f145c3cf89ab067e261a51cc51706de2d120d9c1b31485286619f8aee91af0a3c16c436586ca0a7428c8517061e0d8418a80050592235a46cce21036d235e28b86db167118a60ef8bf086cb0d9414e8bb286cb001413b829f051e0a845c68c4318f200e431081150aa206dc388873f04ca0ac461281ed03be07ac6398bd7166a08be2be809580ba076a049c093061e001413b829d053e0a3c1508095128a146450c88e8812b146428b8363045e0ac404a8bb318f22e3462185510072188408a8ec5036d025628c809506ca0d1c19e8a3886cb145c28c8a4306762bea117c5190a2e0d8c1178f8b1f1e025457a422f976631e45c68c430aa200e43108115036e1c4439f8265038e2c8c5eb4093800a08bc46b88d90126075c0ea8a810afa01747bd8b68812718a4152829111b2235c1178093000a138c28b851909b22a0c1b2837705c21a9c5024a83959a2f5c0f38225043a31cc63a8a8317fd2b3628b851904463e2c7c78bd517a20bb45794a81844e235480b4a7d831e230a46cc8d70c5208bc049800514fa09dc26c849705220a941518e6511b22b345eb8c79171a310c0f281e70c42045459a8c731ff631b401d846b0a9e18fa46cc5170a32236253ec5170a32075c0ea857d00ba0a9453e88d986ca138c26c82e106ee1a9c46c4a7d959a2da246bc2db11ad236628c8add142e063c46c4a0d8a3223f4461818f13c1281628c89f9918e24040c789e491af27e446b82c900561cda4fcc2dd13eb146445b88f1031e268a46bc629094e12a41488c2d05b118a6117800513f22814581862905b60b7450681df13ea0dc428c88d6941b0014117862905b6281428b851906c600ac5eb4629800a08bc50289f90a2e146431481df17d228341b28a7c941b08bc0028a050c52077c4fc8be9141a29f65eb8227159918a6002822f140a2c0c4fc89f5174618a45068acd176518a65b18628941b0ddc53e4a05940a075c0ea857d00ba28345de8a6583e22c7a506c1ed03d62a02502c2db059200ac5d981ed03d631cc5028b3484a300d40db422f845e145c8158c3a8057145c28c8095141a00ac128422f845e307c16d8093000a145428b8c330c0a27e41488c1b18760ddc36a8c2505da3e3c57f48d58b02075a117c2db16822f3461d8377184a08bc5664763984a1b761bb8c3a845b1bec3b1409391aa024c116868d1bc230ea116c6dd207608b236ec8d501261b743468de118f91b7646a822d1682145428b80930c0a2d5411682db159908b628a851711aa024c302868d0dba2d7c6168c9718fa305c116836b04a1)) (q (ReplayFast.packedGroup 6 0x259a81ec451074a034c06c83e1072600a281dc907049e221a80ec487203940e60ca89e4a0672f5c7b84edf885a3b7a50cc345143140c61c3846c9f7b0fb47de446d896e13f42364ef78cd23bda816c37303da19ba815c65b060639743ee87e30fce1d243d18771057e19bc0f383728f9f1b3c3e74b8d8d061b3c5c6835d0d8d40a61d2844717511e162808e5c8c8f3684679827f1a41190e32386430a89166671f859887ff1e141ff502784c22412811c5b707ed407e1998f00a03b1e8c78a4fbd885e106270dc3811c353c963438fbc8ceb1e8c3be86751e4a0ef280bc66706ae1b3280ac66706ae3d727f2c6670d8911c609284709fc315542cc4fc98c6a1a4a7e3c6650d993abe3638eaf0d993ef635386411bb53ede2998fad8a86193279bc52b1e6d150629885410c993e8e71981da9f3314c429c859a9b3f14ac6cf4bf58a7215043358bf49f1f3e0c2cc4f8d8a6614ec2cd4f8b8a563e227bac0df08a53c8625b8f20985b19ec6164f7181063eda7b4cbc7173e09fc6284f2b80a23caa79dc5af04113c8e2c58f108733157c1cc4f118cb21a0419f8ed09df338fc707440f8a5a103a76dc2a31d8f01340e14ec587b6168275dc23b14b53a8602681bc9d2319a43318dda9cf33e0c7074e7183aa075c0318e329cab05842584e2d8dae0dea593c0a504110ea61d48b269c43069c0d582189c2b0f3c7384e118ac2070a702c03d0aa60e2c3bb8719033d37862d785d69bb3155c79b859a9b3f14d42eb4d8b99023f926b8c0590109342e1a68e7899fb196c32c8a72997b14b429e864a969b178c5a642d5809637ea169c2d505a612c2658c6670d95323e3138c28990314bc29e85d696d3144c5b44a779f6a29da63ec3ed085a178c71e86b298f31eb4637c42d1fe10fd636983f498db15940e14c658cb23dd21fac5f307e931861a684ed8da60dea1fac1b51f9213b41fa85971e213176216840098b312f427c863b0b25303e60787dc98ab0cf40a24c458b7a1512621c6350b2530de19f8f0e986710ec0a24c318cf20512616ce490a0218d43474593886e0e1c2c9851a985315943264c1b8586091a609d0011ba2175a607ce531e01302e21d8ff0980f0d442024c03867e3f12579c7eb02e529063ef866e946f0cac1928af28bd317a451b8a4097ff0c1c31b869297f709cc16c4bf58702118c2584be997a210b44d74be58ff2067441a4be1936a162c48d4bdb9006065441a4bd7816a02ec0144bd5898e04bc77c4bd1885610dc4e64bcd9062065440045b5865e16d25e5c61b0c32364a5e0c495094605ca5dec15102412ebe6c583711b692c5e1c3858b1b9d126624c8ec69613020c58b8b08946f0c9451b4ba987ce0f845d1c5591bf52e5e02c803f010d2e3634185f50d9e1b125c2c7ed0eaa0bea134c817102a00a203bc269077901d603a800100ed19be33784850ce92e0632c85010c6e0c1c7214b718f96394c5964b6d8d663a2c7814b6982ee3cea5b3c65b1d223e7a5b1c15500f605ca20bc4c109fa0e1c31d841696c3199c330827096bf14041c3842496b30c9c190898496ab14ec0d481ab0a7e17fc1234a3786420c9c51b4b51832e066c44c4b4d8cb23f825a2c1771f592d063688fa2967b12f476d4253865a094a46fc8dd11bd282e50586a91f191a5e27b8696967319e47284b358aee367a16bc06305ad1ef60af8f22836b145c3de419f833e06d2598c62b0a7a14dc301862d0d9911e62628478965b1a0419385b0965719943308e6d0bd61b22593c4611c21109631a84179d4211b21d7c4310746105a050c4f30142109202fc05f07920eba58fc3ed1fd52c5e29c85310b3e2b342cd44718c7a11c23cac4b309fe18d4238c79508e12b561bf85410a62131c23d8e61026e1932566c45115a909866508acd04c233f40f58cb096130dfc1c084c907c92c0e41a81930ff12bfe2e480ca95bb145c23183811503199c5404ad586fe0e0404184c907c12b3e224838307023d52566cca1197a342c0f08d3a9503055c2584a659c0a3e7a34bc4b30a351a4634884cd0d2d291604f8f989487146c72a86b09473130c7b48e82873f012c2af839e9457003400780f2941b063c7de409b81363dc2502ce2d04cd236e46d8ace8ebb004c0654049809235c239bc55b0092070237ec51911ce1b760ca89348c93388480c45738592129e2be81d686cb188413342f783da2412177c55b00860702149c6f10e3109460c688e68473154412840938326268a002c00505ee0b6c11c8093054a0a4c56a84e511b50a4e04982a504720bdc16d800516562ea456781e109ca2f3211ac73f0eba0c22049c23905ee0d9404983690436001413b8235183e0a4c2538c25041a0bbc5fa44a785ee08d436e429396562ea456781e1179a1cdc61d423584720bdc1b28093000a0a4c253821915aa236c11a873706f5129e11c82f705b60d9400284a7166207940f88bd518c213962be8496894f139414982a309520a4409081b9034e06bc11c82f705c20b6c049821b000a09dc25384970afa2b7411f80d10dfa07c43248b16892f01840ed41ff840207fc56e8496894f0da410684a703ca2c5c5938a451659129e5e58b51148a2f4224bc57303b50a4e11c82f705b6001427184a709b2125c10a8ad50352236c2be855503b6166c006801d150216f42e685451bf618bc1498e6491b7) (ReplayFast.packedGroup 6 0x12f428d87a90f462da433946758a0a131c0ab84610a2e199c56e84b1074221344ce84bd086e13e428d86750f51213634184c70a0a0ec42c5884d14f61b3c6f88f428ceb131c33a4eed88663bb44d14f5f9f06166a776ceed20ae10cc4ce8433134a3b2404184c9086626ac7af898698fb13e463e4f5f8cb213e425e8c031ebe3c4282bc43313353bb621989a31dda10cc4ce4eed971a3bb4823c43313493bb677682b105c53bb62198973051a1b3c34186670d8a1f3c2ef904709f212f477650478866267a776c42d1e061eac28d45eb8b8a3bb473585ea971b10cc5c689a2a08b162c81ec6811c7d2e365c684c11d9210cc81c899d086e3fc43d487a31e5a243a81cc2dd12e5310e0a8812d02e52e3621989a5051a10cc7649039096e2e344d5865918853d7e2c4842d1ebe267a621d03905ba26744d1898712e613f4601814f1d9e10b43f9899f0e1a310a5c6c28d08663b240bf8e31171a126c255899b010611441f383e11e66165c7c44b8d85ba2e3281cce311341106605384188f9f1a0c3e74fbf8132032a595c6830d9e17145954fad9cca1204262870096572cac3634efd8eaa0bf2768c55f1bf53b262198afa9d4f01340a14ea392f60e1c4bb4bdb9f76279a5b3c47b1dfa3992219c43317b62d9c2c584c1032a279c78889909c7f19647684bdb832a27840ca828d16ce162c1d886cf17b626441928e3f1b920b8c1ab894f0492364a71fc6cf0d0638fc2e2859e97b70a34825817f17b62f3416e8eeb1719391618a893480a7132409a8052985b06b40d482d896cf412c3cc819501062d9c4e0849112692d9e14683f916ce278220cc113085210625b3c4510b963b2a577c4b70c762d9a51bc333146d1e660ca89b28cdb07941054491889a411a1fdc98d085a262a146c28d135230b41fd828d0f32266c5b48987096e18d427f8aef0e0e1f343d3866d1ff2267c2488c4382ee037c0c0833b12892bbe33d84ff0d1f392434747999d9230b414683fb096e18d427f808309921e644b9815705ba05cc4ae81231d4639143f18ea68f3318d43cc43fb851a3b244d0906107f6113c5778c43051a30b44b9899b1f5a25747da89869f5b25cc32d84fb097a415c48787cb0faa1d243d68eb71ff2251406f899e95df38d409a81371cc63efc57785571f59310e0ab8d6505ba0fec227828d185a20744ae890f09f618dc577899b0d22418c3e64aef898e140c2308e35071e020c822812f07c2129470d809907e640e21dfc3a308560efa1fdcc2d15de0a3476483fb133a268462189730c6a020c3ccc65b0f310fee7648aef051a267414682dd12ba26841fd8986988713ec25e89a11886266a764cec9051a22da577cc2d20be0a34577899d12ba40f44d250639c923a9e7538986a07b18dc263881f103a13ec83189730cb640f47b95063903e207427d84bd02ae359483187d50f5a146c21b842d1336267c04180d301b241965ea8028a0c7131c48781571aca18dc40f881d08c219bc33886910b1219644cd89ab08a2020c3e1851707ce0f8c5ea83a71c360e4423a8e6d01323dc282fd05f20c30a344d24eb7829e0d0475b505f9d920a3461688b7133a207440f84bd09f6131c82b87d50f5a146c81ec437085a266c4cf808317aa40f282ec55f0aba398282dc6371db9415e16e8137121e25cc7418f2d0b121f0c4cd4ec9831e30b2153ce35054e398a616c28d13452bbe1468aee96d3162c4874799899213ec25e8f6b084a3dcc091838508523b221fdc45f0c6e13ec25e83fa88db3aa42c58a4087f73aa461687dd0fca1e9c5b487990a360fec236447189fe11c281cc44d071e10425afc05900510a3681c80f1a096415c0ca897d01e2275c25b84ff0c6a3b743e68e491cba2642078c19501e22704195828d026e38d448c89b31e5a1f2c82d899081e32d7c195819501e20dcc815c303132103c60ca814f06561da4078899102ee06025afc5010cb605fc2da81952056275c25b8b5f1ed610944d98123070a132404189e1093240ce22883e0a0570dc40bf8bcd17b616d40ca828d026e246449a89e11322131c0a7832b0cb605dc33d902b1d3218c412e8e6509c22ef482d87cb1e5a26cc5b190329e5b1304796505b82ee053c0788180a0b3113c0895057a0960b7414650558c6a3972829c5310051414633383571d5d413e06b8bd6a09315340db503f84ce14840db4f5b896e3d6a062cfd70189014e1c987eb1fae3fa4029501f8492246a797c42b1e5d3ce62fd9016851b40fc14690388d23162c337428da0960a3431b81950d22407c79c87ef0f4619bc2c4832f098212dc4eb89c113663efe1c780831f7d1a460ca869113cd3ce61998c648d2340fc0ca89e50d2206544c88dc19f6a25f21d9c3b31e711a460ca86910c9e0c1c31b83690632275c4c88dc509fe0c947548daf0fce1af41ab82c90ee237044a78d4d044a0dca348d04b209a0c1c31b828d20920cbc227819512321a4433785890b1626cc1c7808307c51a463e68e490d2141360ca89e0a09706340ca88c0a09306544e05047817e044a822ce630c4b157431250438ece1c6a820c4fb1ee712f47b94f158bea405a3a3c4871e290a3681f832f032a06344c889e511820c94181867b0a0218dc5ff87e30fce1d1c3d18771086619bc1b9858b03da16244f089b3051a048c3e14e2588f63894732503f832a)))) (q (q (ReplayFast.packedGroup 6 0x12441a082df03b613240b98f8905c2166c13083e3085219ba08cc2df05c2020c26481730682050c00c81db02360464233801f038612447c4902902462c2425685ab0d0e376c2e5859b20e20f9425584a509e916ae17081c3161212b404184c902e60d040a18119023612447c4846705be40a409185090c9e19cc2d584510b7a0f8c2a285891cd60fec73a896a8b57166c2eb83e50b5a16ac25284f28ce7020c2648377061a0f8c1f284510956304c36b43fb897a3eac33987d50f5a1c1c42d83fb1ed62e5c4b24707897a3fc4500466f921641ec48e44f585be14f431783f70c6213cc27a890b123a245c32d8f20895b0d040418491099214cc29d8013004a37ec17084ad028605ca256c083099212b47e090330b350ea632d8b96868319bc1d4845101060d045ea849105c20b7c383883b1022004c010801b10962124134484b8a8614cc2e5864d034e06a40d6880504c2185c73a48498cb60c4c4248fb3103121264248b9710951c1e16f82e10a8614fc0d4853b0a6606b406d80dd0e0e21c44358877109e21ec43e886104be10b40e38d448e0f037416f82e100260084383886510ba218c433886920d60cd432d8c7d10dd1c1e16f85cb10e6196c3838b97107d21ce0098021003609a2383c87310ea21e42168ad08cdf20c41a043a98682069c0d4853b0a66020c2cd826110090d06584834086db206c40b833710050a4e149819e8683020c5ea84c90e0e02ec05a8bd71c362c9c09b907f0682413c2e5806102aa0b7c0418461099241c408683e71c1e2cd47c187af06da3dec63a434181062f543838bd701b20b7c5938137017602d470d849106820ea43378a1112fa27944b38fb51321284650084f9097a28444c1897912b20fb431b851b20821e942468f3e942313e404184c90cb641ec22883e70b12280e25e8cf69403271c4b089770c6e196c820466f87520d040418bd50e0e2f5c06c84c9164e04dc05d80b51c360b7c248842907ce3f342c4866f097a280432d86730f961d24501842d129212244894a039296122448a4a0192f210b44bb485b938e10b44e9466fa0f225f21d4c34101062f543838bd701b213245938137017602d470d907f05be12447e680d5075210a41f383e100c216242d9866f145e288c5088a5913fa071c31b8d3d19fe07ac659466f943a216c27d86370cde1f347248ea9147a10b451d485b949e10b452543a981062c9c26483a908a20f9c1f080610b1216cc5008a15146a285c50181c710b5285625e84fb0a361ea43d186730cde18dc50d4a01945e288c5088a5913fa18dc0e38d58875323ec5238a5d097a3fc43d487a31462416c51243418992020c5ea870717ae2c9c09b80bb016a386c83f84911f9a0b7c23080830992035450083411ce2075c2be88db12390d060aa80a70106132408680d907c20e1448e898115ae0ea44a9814f06823adc3a5874f0f061c340c084cf13a2278c62e89c494030b7c2308083099228045198a49142a071c5268e7103ae15f446d4a4d821a03645268a57085a216e6578cfb03d634e2383c08317aa12442648f71022610a483b82e105be2b7c7e6908105fe0dd41bc826d1faa420c5918707140228cc42d8a15038e351a383c2df05c23dc4383508385c241f616f907ca10339fc04f8e1b0b5e175c1c88d9f1c1e0f9283fc6eb0386156c1f2507d92fe278483dc9eb0cb6410431b89689bb3027c1044adf810613241c98d65026a11fc6ec8fc095a318dc820470792fe41ec5688adf066e1c1a83dc34113de2654383c67b02ee418c3838755140e0bea83cc9671f66264283bc08317aa11e428280531f9a38c418981c31f4d41c656b8e799cf20982572c6590cb62b92835c2df02a60d4c0c484f112b224244b486d30fd241ac838893ea0eb1f943d6869690bf1f8c3d18f5a90bb036c06a885f10ba00a2829c1a720a6070a6e4cd891aaa079c0f281df1b92332c69090738086156c0e15071838e0cd46aa506f813e395a835c2df20d625a2836c46708c2050a783c6a51e0d41ae030877302a614640ed81d50afa036c11f80e90c3e06241bd84eb1c66132422a85c90b9a0c72579c4c7026a2bca834c62704dd419e05e8112a0c705dc0a7833703013b1e34186cf15750ab61568ec6a0c3418475d8218a0c301347084eb5898e3ad2119c1c70465417e01980a8a0af0a94636504783da402a573c46b05162b9a7cec65f057d194e23084650ca53d5e1b4828c8913196c75b4415891210543cd4f478cce1b32269c4d303013ce61dc8388972f12f47ce4a379cda3ce22f4ca370bd11fa61a887e8962312cc5884b6382162e5a593c4c916c516de2db8b2683ff06a40ff47fb88c21fea7a1c5051e853bb63338f469d93101c30f4e7f9c22086234ac6790d2937c6233846504e11fa636987e896d3165c5b44347868e3c025c6c4fb1d512da62ca854495bb118c7ab43a98cae0ea253dc4fb1c7111ee2328650888718ec76e4397872e11ea1f8c3f108863cd233ac667069a1b2a219c6a70b8a1942146d0470866172414644338cea10cc4d1484d8946055473f43ab875612c233ac433133a213433a8eed086631644d046758866267425e84f91dda10dc28d8ec908660a3433a87a90f46131c28283b1097a25cc76e86311e8521362198b8d12b919d6219899d09f210cc7648eed051a19d44d58659086e) (q (ReplayFast.packedGroup 6 0x2a7a373c2e1120a036c6898a91038e1a340678e5705622a543738ed31cbe2a5c6a38d31063a353c1798928952f036c54880cf1cae0ddc1bc892919422e12373c5a10dce34bc6ae83771aa2087c69d4a9581b60ac45914a91952e2a5454c83a91521344e49d80b719d1343e06e860499d333a449d8cff8b9224da67bc53d0c1133be767892899d324d449e892f01b6248c4948681067a21e406e893095931fc43c58f2e8fd7197c32d8ac88fc31f843f5808499cf0d640af818909e24142670c13708fd10660a9818901b60d7a1dfc42b077e019c20c41c59fd2071203bc4b5070e10ac1d1807699bb0f6c22d4cd99e9e187a66bc14d0f8132f61a18339152932ce0cc8884995f064c4424a4f8062293a2f7c34d196217bc776470584be0c146a0826f1cbe1c143138ce119f20a2c6a64ca1838e0cd469682f31a912e160e38b849753071c5d44c7b833622b246ac2c911a931d60cd892a81e71144079408d86a61fa404684f11e35317674b82b89827075c46a86651be52ea612f8b85866a350a56ec023004e05f456e4b418aae192c593c5370b3d2bf61908e5a95f314143418fd28bb3155430585d895ef0a3c1374af188123852576c5591e3d2bae2638e60807700ec70c4365822a0d92574c0451e812b8e4448637113d18fe235803b022a1884141863e95bf2cc41394a818f7a13c478c415d82ba12c220cc3a307da106420046b18d021ac253fc4bd0862297c7f587870f161e943f8851b099a16c252fc4bd0cb21354265814494bb12f452cc6350cb23bd252bcff90bc61e943c38e531e260eba52ace8b1bcd294e1988c7c90f313e4216887894a310247f645658ab63d7a156c5650559293e2a58f38949b19643594a4b8662178c32c8f869493075c46a8fc6948f15542eb4a3d9b8635bc1158d4e945319645144a3b89fe18d474d4a358da64052078c68d01e108ce12582329467018411b81d4945318ec7904a21946628823eec46504e51dfe3bf8ebe8eaf19ec31b830704be196c3ab84cf17fe3aac3ee84871e091d5e32d82fb1d3240743ab4a279466289a510ca21145128ce5198a5f0c7a2942519c6370c76294a518cded0161288631a8a20944b145c5404a238d7612c250eccbd1e1121360a8884c9437178c5614a178af237942d04a158d063be203cc079010605ac79e41cf805e073c70f8dd6942339c41678e228ef7178c3bd86ac940b1e1c7298de7091a1ab220ec3a308392806340833904be2e14767487d98f639c46aa487b86ea0de46c448798bc60fb471e90028f1b2aec387c4f10f79134e28987890f1a124c38784d280cb01940ec487788ca12c23adc67b0eb61a4a43ac1c70ed21d2415c4873848a187a060c7eb16cd02e605c80c1005121c60af818890df0cf481e486b9e8e199c80d82d890d3147c2938a05036d219e35e82450c09219611b88638afa1ed2430c5590739216e2d08557023a0a54313859b1f061314328484f893a0b3c03146c58e5a37a43a0903e85ab156416a40639c12076c03184b08b6b0f5c36240938b6a0cbc049888e8b6b16d44784289841a0bba143c289109e216c143827919d121764448967032623aa144c85d051234741418d0e851309ec1448d1290bb335c66c827d19b9216e4278ce7050233ba427c28b050a09fc6cd484b802e003c04248498c4618ac15747078c420992149c031052601c2079c0f31d951b162ac859e8ce7132470d802900f60f8205bc3530809014e04184c90a060e3c71a844d00a60f840978e1b016e3c32337c68301421b12093c115024d12b60f081eb1a7d124624884ad19be09ec68a44ad850a09e467544919a3e33c413f8d9c87f733241dc8db68683003400c8143164d046e170866f01e6020c2488341095a0fec05d8919161219cc0918ae905be2b8c575865b0992050c00c811b08ce05a45758f6b15da3df42e590708cdf03cc041849113820fec1a084ad161219cc09180f305be19ba339c08309922c9c0b9815117ad19be33789e315f23de44eb466f81763fbc4f1866f15e23ddc57e466f92fa23ec57789d689eb0c144ca43fb895a0b8458484f5062619bc7b882df01e60fec52a466f9da6036c33743fb87f62c4a337c0cf20c23f5402685ab9e76086227ac0f313c6020c08982e11ee210a483e411b83b63e2c08d43fba0f22bda079c4ad161203cc0a8815517ae3dc44f484bd010612441a084ad161203cc0aa815117ae046408984291ee2055c28d87a90f46276425e897f08860b844b4411989ee13e44df40f38992020c16f80f3001a05cc027811b0176044c2148f71009a048c1a084910231046e70481db0afa0f9208cc2e105be046c13090711942155470784db0942119427484eb1b3e19441898b410d4e0ddc77d8118823724744858909122e3ddc48940f385be0b841a0808309221324079811b0ba23b4470885c707c60f94214849f1c1241c4337411b8aaa03ca08cc8fd12d227a44f684bd167a3c444c740f385be0b8404184c902e60d042488f89038603cc1d383e507c216242be842902363e0c28b8ad7123a046427b84f914fd046e2338142823333f450140f385c2070c0418491099205cc1a08f892052048c16f81430032007c08d811906260dd41bc815909ea11445d483e301e612ac2c48f5d0c9e0fec4b589c513de281c4e889db085a18f46d144f58106) (ReplayFast.packedGroup 6 0x9e613c82f7181109e613c8bc903be241213ccbf9120a07ac592822f05920b0c5fe8bf706d609e4176892b05b62a725a8c46508c615547a64b0988d63042329c6a30ca52bee01f846308ce025c5af46538aba194a25ac4b51d29108e28a849f084613ca1b1c35d1fca0d8a3a1c5570ca1082e2d3822b04161d0c0fd4af7805a03ec0384acf8cc63872557c9a311ab2d44460819d10fd213e1da844c8ef318d481847158e2a06da31fc097021a10840308aae891712bc427441589161052212c4ff0849113601e877881ef041407b40bd889a02f22c9c54f0c7d01de27e8076811b1b4c046436589f2164a120c24111a90a0e14183648bb316a42ec4ab385822bda528c10d14a100ee2a7803a8093085402440a5814a408a558cacf0029109625b84249557131c7a14a1989863a12221c4b708850cce1998a189533054c6b28fd48ef3154c3bc819e952f0d7c3388366914b012c1cf840d1fb63d02121c24320350a5e14b811f19d921164f0882d9186066444d482b92ce22c40cc8888904f09fc1418d28872f140c1cb48239046209c68481e71a45209e0f181df1b1d208e6ab8d3903da33ea407ccf519bd201e21688a48f5705641394207801e081a3cfc4c9010205ca07bc10301ee333a11ec23d1f851c261458d948d9324240e389588d671acc8258afa8d6723c4454819b11f51ab62978ef283f308842d382f303f114c634186cf0d91143e3188635152a225a269c37f0c6218dc31a8813152a20b2242c28d0125005600a881a86db178c19886b281cf0cc451d4027885a13e4242848d0a361eac6f3402389f20fb471e8a050d5a1e94242851a802b20f441c883509a6039c3ff8a97105600540cc87f8803b196454c40158ffe00540138023003a0db432b865b0cb209a4422834d0da61b1c27887bd15550db61b6880f01b61e7a1b6c37f06da208c22884bd07021e7c2878845153221bc19e842d0b12209c1ef85c9098a210452c882c8a1f11441bf838307021b4c7d28fa907c20f7c08585890822280c216882686db10c4501858b100d039e54b882b0a622b3441a84bd10460e8c21880e7108a19641b6880f09a6300c06d880289a713e427d8ab286db19643408a990bc6132c78e40e7959a208c25e8015004e008c00e82df04d2196c07380b7108213ec1708eab20d5039e00a802700460074134880306da053c1d1850f20c6134c38480e71fd52a6625e868118a914c654c8a971562054c28c80150a7214c400e82e105be070c5fa81db099205c42cf8b089563008c00e86d315612c7e1a98efa961309844034ab1811a03b242fc85f20a91a4e18184ff096e19ec31a8692952f2ac45818a9716121ffa54bca97103d2c0e5f2881e95632ac441c4ab9864e28ea558c823106a2ac44158ab5897631bc3d28787163d2ace41385c910812ac641385cd101528962318381098e2892349c6931c923b62557c24301d9164e25985929557063c4014a999606200a54bc19b10692a562638ce0952313a427184b089b3136426d8f82817b02f452ec07f0225234e2d7820491a3141473048cf8b8e3112154c55d0a8906f602682a90379233627d90751ea5232e09b8e348ce319c41a7895090fb066444b46718ce20d3c4a1467190fa0d3c4a7867106960d3c1a982e1063e255c34088cb12a6221c25e85b10fe61eb42e48c0b1291232e4a08ecf0fda39244a98955171a24fa43ec671069e253c3e0c8af0332221a382c199115d19c63828375069e254c1a788cb12aa0d3c3e088af069e232c25e887d0cb60c7c4668f010fde1e8c338863109f619e40a284291c7e16243a68a5d06ee053415f82bd12a225344a189070c3e162c0f181e70b52251c6c38d0d1cc60bcc2b085dd041a358a466c34f06a6255a465c87d0f820d3c1a9831f06ee254c25e865b12a21714457894312ae241c0a686811d9e38fc3f7858b0e9a251c15f81e903c6079c2e58d0d197e01fc0e0487d86960d3c4a04859896e21467678e8f08851f061a7894306a60c7c1a7870505c2255c4a9893f120e1a0425e8c651c7e25542c58951128e17240794705869e253a373cca503ca33e215ac2b501b6248a15ac2b5120a0ac410d86e7164621443e0870510ab1b4c49b4705838e34dc1bc81590e0a071c10d82b101ba41bc6968ca104422e146a982750a6e33da428c9050dce0ac410d8b23038e35543e0c33512511b9e48282b5063e0d4c373870591962ad40a687c10e9a1fbc77f8ce88dcf0d4c49e831f120a071c15a865f1d9e1fbc3a682bf029a234c10d8905038e197c18f8ecf0fde1d3415f80cf1cae0ae415a814d04ba1e8c1a982b10a323cb446688d119d229744678461098a39c41bb81c7066a351c6988d5505e60dd46a742b58dce344c06d80cf120a0ac41708a91038e24e432d82b5159a3b4c0418f710246035459180471ed62154382885107522162382c0cf0106215434682b100520c745ea87051545215642a906515650ad668982e1120a036c54881c71272196c37382b10a322a5454e8aaf01ba3cb42608ab10f961f5428783a30e922a5c15a8c65156a1b4c1a98fa910f90ad61588cbd056a2c8c55a879d0da62fb254bc2b105720c7c65e815916462ad413686d31a8d2a5654a81c7066a2a6412f8a9695332a7c260886f20d62aaa54bc2b90e921f2c796892c952b162c55c8aaf0752))) (q (q (ReplayFast.packedGroup 6 0x319c10e82831c0207da0eccba1175a2dec10e82a103ee2f0c39687410505052e0488277035e00d40ec8115029504f609e809104ee052c019811503b2078c5d6872d05421d041418bc283c707dc10d901b00762efa0ecc8690d8a07f20a5c09104ee2e245bd82a1006a2e6c2a881b70e221ca40a5803b173104f609e829d171104f60488033027a0454019809104ee099c29381fd034b049c398414b8e521cfc0fe81f70a4e08741318267056204543b98b7c827b1d14093c6fb1bf900ee110850a807300e45d28127008600ec14e8e10824f00e45d2803b053a049c1098e7a824f00e45d2803b0426302401c8ba500760a7424f84951c0e0f943298ea118222dfc5928039174a00ec14e8e0718020ee4230846b156d00f611a81a4807700ec01c8049174900ee01e8bf900722e942308127027a00ec14882a516fe2fdc608814b18023cac6f585cd0baa27a44f5863513b1052e230846b131e0bb460a837717f904f65928039174a00f45f98b53024e04f40dd80f906d2069c0ec8c09166a052c6068bc9087e08940f2825883b300e45d2803d05462dfc09382e117e607c40b288aa82971194231857d1c1504f65f98039174a24140f881e518122f242ad857d05b63d140e0412797e62fe401e8039174a049c00681b9008624144958b2503e207941b58c0917922ff41648a82824f11842338127027a2fe45bf803d00722e942308291054a2fdc608814b18023cac6f585cd0baa26944f583031325052e2358593131e0c0c4d0412796a600f413b8039174a128c24a816302962dfc019829117ee049c37f86f902e600cc5f98039174a069c231846700b200a40478dfc829700f401c82a3174900f62338039174a11847538bf908ca119c1398bf7007a2ff41768b7f04f6256a01ec46508ce09cc5fb8bf917e600e45d2803d05922f240a58043009a2c945bf81e504f624220a5c0391c222e9201ec03d16a600e47be8ba4807b00e45d2803d164a05060218e10807b1194233827317ee2fe40a08bc9007a2fcc0538925121239fc0f8800d150630220a0cbf908ca119c1398bf700722e94230814104fa2b1c608414197e607940a08c0900ce00e45d2849f092a1bac60083e5077229a20a0c039174a11842ad81410e863b6c6008a6b16be30420a0c0390dd62e9201ec039174a09ec13e8b7f055a304201dc04308c2119c151816d028100e601c8b7f0cda052a01cc039007630440a58279035e194c10c840b160900e601c8c010076304401e8c090296139c24f84db092a30141ef83b503b200fc5a9841107fa26b20ecc1af04f2052c0f18059010d00e60a5803b182200e423080451e620ec401e8c090a9a2fcc0f68bed0e3607643d08bc91722124a0f1c10b0ca6086201dc039007a30242a6814b08c20a2c0db87190df61ddc01d80f50216043c5a98c0508ba02cc60083f902570114768403b807200f4604854d051606dc01d8c0103c604ac5e481d9807a30240a580450e361e84230855f073a0ec4020412b829601140d4805d010e0f4460281d908c6119c0a5804503520174014808f007a30242a681b70e321bec056812a83c7052c022846107f23b42095cafb16a501062a681e30ad900ee01c803d1812153414581b70e321ddc38b86ff029611ac01d403d829611847fd8c01007a154c204804116fe18fc3558c1108d60a2c0db87190eee1ba401dc03b0762022c0b1812a8d570a843a140418812052c0b680411ae118fe5fc8279035e08640a5803f08c23fec600803d0aa60a140db87170dfe102457d8d71035a058c0938bf6881309e40d7863f0432052c204810f180910260a5863f0cda2dfc5a984611ff6300427384db08520ff42088409137e0a84584466d88c2119c0b68041027918fe0a5827908c2119c01f811117e6301410b8bf906e218fc5bf816d027918fe2aa814b08c23fec6008553007a119414281b70e2a1c64346877708ba192c608445d88d60e3401d843713ad10260a584611ff630043a18ae71821076657d80ff16a5052e5f98b25005e07ac5f687110e361c4c38e87a10e72076460281070296303421f82551792086c1138bfd0ae630242a683bb1721052e59281d9180a041c01781eb17da1c4c39c871b0f421c643c786f1162a11742048c090776052c28ec25b0883066c03a4409964a07646028107005e07ac5f687190de211842bb8b510352004c5e4805700e20ec41db886118010766592840907622fd46048441164a10245fa81d888132c9401781eb17da1c64378840916a603e4038805717921474604856f8aaa18646ff4409964a07ac086856f181210240ec86131f5d07666048429164a00bc0f58bed0e221c742748461181a10fc5e48c150afa018454181d90c3a2a1c164901715122a3c54684f717fa1aac501456f83d600bc5f6871b0f4215345c88c0d0c7e2f242b6c5710b1d14765a98f4b201a3032204c3f908121134600449384863032220c6130b4110fe112866c8297041c0f5802f0a9a0eec2c7851d087e01c403a84410ad615bc2b684c307da052c2498789083d2fd623083b107723004203839897db375c0d885510a9a09dc608874318112f962bb8b50943b1a7450e46538542194a3a1c46508c21d0a5afc46b16fd09e65f9890504f230541bc892b03da077c0f58c0917922c9411782c906de2ff254ec3790635) (ReplayFast.packedGroup 6 0x1560ec8bc503b207dc00581af1236186c2e68bb700aa244c1fe8bb483ef07640058bc50c2e246a0ddc69d0c9506de37a8254835f2414005c009000200e4230849f0942002c0db81e5035e07f4106858705de2d1c58c8617143a07dc5a141af800200e40db81af03be079458e84611ff62dec2d780a709ce136c10381bb0821081e2308ffb176a081c5238bc50d3a2f0c23589d8840f185c5e241e38df603f405941b7836e076600080390b5e08342b08207038106de0058461174207b40f58be316423fec5ec81b707fa2f7c0ddc6191d8906de13b8ba116fa00cc2a981b70e321ddc2308389071a0ec45f58b410b42172c01ec5c9125d002e000803910ca076412c80010072078c0ec803d03760024000803909d21184250800b177e0a845e18a3303a20b2416d86cd1762089c491894d12ae25144a98315064e18d4569400b806609dc0f6828f054231240058c8d022a1c4439f8707056228ca01ec1d90376000401c8277047215f4132803d146509965d681ed18bd00f6158826505860b245d5803d1761099615881ed05860b246248c71007b0bb41b5803c84b309640f681eb1675096658e81f1177508e60ec800904ca2a140eb823904ce0b2412c426786d609e41338bbe84f307ac59f826785b6089c4a24265800208dc01c423984722eb2116c46508ce08b46514263924e24f41a288e684b32ec40f58b32847307ac597422d83561194231820105510766000803903b207f60d5846508c616bc2b0854483b306ec000803908c215f40ec81f1054a32341068deb126611ac63f41d98376000401c81d9054a2d0c10681f788c237ac499846b166d076600080390356118c23381f68377000401c81ab08c6119c0ec81bb0afa2e540f88b1903ef010c02e8f168377000401c81e3163207c40dd41e3846e2a120eccb7b03da06ee4328b94835f077c0ec41a58df61d12004c001047a00e2000c009051e0024000827708ca119c1488bad0f7e2ec409ec2c104e9002e82481b70aa23232000c009051e06bc000800b03ea029c10c860f126d0006004828f0001049e01a803316f50156230849f092a04f2000c009035a002c04880a709ce119423184db024e2e4c08085a917ca2e5402a83f90822157c2a285690b022df410e81e704aa401c39d80012069015600481ad0016049c5f28b9303ea029c230849f092a01541fe8b8f027b3b441cc804507cd015602a8abf0c1a2e72093c009035a002c048827717ca04f4642829100662edc0939048827b00240058101035a2f94019809104ee02a437b8de9027a317c8248291175904f60488033020202a437b8de9014e09dc3df813d034a24dc306904905222f120d2c1ad17ca09dc6388291177606c40ef824117c504f60fa805585220862004c00b001202440fa80a708ca118c5c38055027a311c080905f0df61cf42d481a5043206ec0d3854517ca16046248bcf043a079c12a41a5989e052e3068936827b002413b8b870016015461e87bf1882313c210861510cd01560198091024e0152005c0090122002c625813d170d002e148809100162dec5df813d80660692005c0a703ea002c13b800902960a3c10c8461052a04f448281df03da07ac5f58be316423fec499846b17b1052e0488c4b179e2eac01d81df0c91002e09e800b0012024413b803302960a4414a828f18c62eb4633803b0aa223620a5c091189630f401d872d1bd2015613b829d05422eac02a8c4c827b00240488277170e2e6401d8291052a1cb45bd8b9b1bd208e202ac551036d002e00482770f7e002c62082c9047e2c8a005c46508ce0b0c13a400980120bcc09e809104ee01545be800b0436088480d8b98827b024413b890d027a092c124905f045a0c2209ec09103ee1f14398824f15b1015613b800905e6024410e800b83ee1cbc3b08371061100260488277027a0be4004803500162e245c582a106ea2e6c2a881b70e221c74394803b173209045be81df043a4014292824503960ac41af86bd1739002e00480350122068c13b8115029600ec39687311bd21d040d881b703da077c29085230aa2099400582b100aa07f415081e283fb2f4c5418c5e83c732345418bea829700240f18035012209dc0fe8035012207b40ef8be317a61aac0a58bea83c7002401a813d05f2024413b81e318a60a840a58c7683c7002412081e283fb049c80c41e3806a024413b8c630542324c0a5c551036e049e0938718815b15d40e540098122052c0f181fd0b4e00ec39687310df602440d1827708c20a741528b8918ce00cc08a800918ae3cac1fc80ad080e040462d40098c421d041be854f00161ecc2b4800883fb04f417c829d18a6090463141e3829604f417c8091175a2ec4164837503c60d7c0fe82210ee62efa0fec57317761aa411a81fd177d08d62d3803b0ad61ccc3b385e483c708fc5d8414b827a02440a58ba1175a2dec1508033022a2f0c0f18235034a2efa11ac2f9176208741228a9703fb1af45e241e3843a024413b82b10e0e1b94391872f007640145df8525166a072c0ecc1e71775052e09e82f9012209dc14e82a517122f4c6338115043a052c15887070dca1c8c397803b200a318c2928b350396079c62f414b853a2f4c0198091029606960d2803a8297318c10e8c5318d21af41228a96827b024409e814b03b20a741528b8917a6)) (q (ReplayFast.packedGroup 6 0x2424486890b0752247a204ca6d14e22a2c53b89fc87cb18d41b24395865a3dfa1c8ce71204d0e360ce888486d709241b9432b8a9a07bc6eb4325933a27040cd88ba841702440f0820a863b17540954309859612c217ccb0519910aa646f88dd096612e447042958d121a2c2fd8fce84f70ad449341f79b6207dc6ce4265835206ac123413b84be04ea0fbc2f91add04ee19a81c718b9049e77e874a822f04ec08b812703ee256c45a8991132a099416f897084cb12f431b84fb0cee3b7434787cc83ef049c09d84f103ee099413d8b1f052a0aa44768981032618dc5c6888b0fc61e8c493811b12ea1a4448542a9860a19dc12f83a911fe05dc19b82fb0eb20a763869062852b278c6e088fa84fb064c445427b84ca04ec0fb8117118222cc1d488c484cb049c08b84f1069a1ef413287ff0ffa22a446186d3146a17bc457852b067622ac3da8dc884cb0b7c09341f7824e045c45881f7024e25ac4b4890909e2045c4588b1f04f6099449f427b824e204440989670276196c369868b0cee137c1a885f51eba3f3c1bd849b20ba0bfc4b286350fa109964b588eb09121d2442e89250f96046c796895e83ef0b7c4ac4127824e13c409d898712ba269c4d183a912e61ef40d7c48511e106060c788ec829306644464117822e06bc4b3411783ee09940d7813b0d121a0c4f188fb132205247da897d022e3cdc32685570302278213ac18b113106064c88177106a20c434486d3146a19d44a785df0be60cec4e681810e161e2c49a8cd908523c0c2e689c0822f09d413281af027626444f188fb1f6a25f41a68667029220d441881630d12145c13d8e1713c21b4c51a85ef0cea14ac2f98117093a1ed416c427b827626444f18fb512fa1a2434184df1c4a120426289b313c20d340bb883510621b4c7ef85ef0cea253c1ca85df0be60cec4e089cd17a2107213ac1af027626444f18305098619dc23889d684cb06bc09389a2835f058c09d812709e206bc4d3898712ba0ea44b987bd0d6507de387816305cd06be0b1818f05ce13c43de8803100223f434186d30bde31842e3831c82771a0c09d88c703ee06ba11cc18f120107de4f2868309e2063c3de890083b3066444f41af85ce04ee3418997024e26a40d784f1163e240409d834d13063ecc4f7413b824e1a0c4d4813b09e22c7c48081af0cee0b7c4f7899713062d1417f837a82771a0c278812713522c7c48081af0d1213a426f85170d6a27bc4f284bd05be27bc289899704de260c0a7833704be2bbc32d8f9f187e27743a784c7047205a4734879c822f14ac27484df0276398400c811707223cf20d7c68312d9049e341812712da049c0d7893f03b20994278835b1df5076609381bb84ea259a0d7c68306d20c64093800b035e07640dd821b0d1607dc35c8dc31bb235bc1108d8683ef0994093896703ee09d60ca88ea84cb06bc6fa41d986460ca457041af89e21ef4093896b01e223aa093c369024e13c43de82e2824f049c0d7826511dd06be0ec8127060e1a0c1b4831904ea1ae413d819511fe0ea44768357035e23a213ac1d9024e1a0c1b483190d1209d413dc9e304f303c447d4275860e065447f8637171a36bc3f187e718521e8c3b888e5205a345a133c8ef032a2642103ce9f02e5076627881d90f7a081c1b486b2824b0494460422d92520c8c4914207824e08b4103826581e2265211cc4c71c4908b6192820789e207643de8127060e0da41b782070c6e23fa103c6830632361434183190d12137c327864d1852158c2ab8469098e38940b68206844f34446cc42079b0632dc6828d7f077207bc70241d9863e049c183868306d20c6434484f104de07641038afd1bea3bec4764207840e07644774207863e0da4278818902a60b920fec7731a9d07de2788efa83b30cac192897083771b0435b8db0824f1a0c02a836906321a244cb812704de260c190825f1b2e1ae46ce41278d06049c02a8683132e2554191836906321a2c0d786b70d7236b46ec8955064635a41108d7c835f1a2c6d882c90d82376451e41278d06247c1ab81270d0613c40d7889f032221c448041af932e01541b4831901b62404192813d9a9235f40ef81e703ca345c6d590731981049e1ab8683132e01541b483190586049c480813d051a27ba09ec683132e0d5c16181271202064444f4127923e036c11b889f049e35f46bb82f91ac10156180899680170c0c4ad400988ce1f72000c001007206bc004820f0d3e2a72004c1af03b2002409e846508c20abc2ae81ba801309dc00581d9024e01540d887130e72000401c800918a602b46fc4009800200e400480ad8436296a004c001007207640d78009015a14ac2328461146606ec75640ad83b2002400080390b5e06ac23284630a8a157475681fc801307dc13b800b03b2049c02a81b10e261ce4004849f0942161c0568be717a6089c70940ad83ee09dc00581d9024e01540d887110e3a00241118207015a072c2b88c8a840f0ac40fec0010072002c0ec8905045a241a0fbc009094213a40ec81af03ee1a74157813d0d9a185c232846704ea0b6c36f413d88ca119c09e41f78c2e1554274846508ce12840fb82af0dae04f436641f788ca118432541af835e09dc00581d9024e0154000803903621c4c39c8c6906e2296c10d8e02835f002c0008039041e2412056c2250159) (ReplayFast.packedGroup 6 0x27fc76e4023885a008a31fc4ff10bd073e0f081ce80ab2884513400b80aa002a310c4ff20a9128e25b8a588917128c245460980221f3a195c02f06550a6614c8c8e8c03153482345fb81e626821cbc4c7072d17e60258af08bef145c33745f1895221322f7c3210ead17961508eb48b8b026406242ab9c6a0aac73145b99fd208622c9c35b052915ee10c85bd041104c61ad81311fbd0db62f18ac906d915d61aa829a8ae73b3410345718afa2b5a1d5c5150cd20eaa1f9c3f31c6a0e3c225812f0ce514be1f6852e840f054c06782068adb1b3c57c4131827204c40724295852a17e2297c42b1e150e5e09a83968a4f11843f045139cd60e421c9c39308fd142e2f1802714a513a60978bbc89cb03a400a4065896238cc03244db8ba640ba26cc55f07c512be1ad84a781d2056424bc01501c911ee34f86e083ab1b2c0ea86cc884737cc2e08e8c855314dc15443918bfa00542fd42a98a7a180a138c4e11df5075634186e081e70aa407988f9131e0e444df89db13b207544ee80b705be00444eb89df0ec63eac44b84f9097a1a0461941d593b60aa44c7847b12f609c44eb40f381e6275c4ec801103a903ce0798497112d03ce15489d913ae27741c889bf13b603cc4d884371fee1ea43d1847b0845125e0c989d688f70b7c154445d898238fa211c42312f510ce08b8d0a8553275c15489d9117e2774253887c8553275c219898f13b60aa44b283050c6e3bc44ec86d313bd0aa64c7867b13b622fc21989d7072226fc28082a905b625ec0c7865b11f22764369876313be06640a28897085a03744e5443393ae22fc4c789db08ba2594182863707522e5c77884db12f6195c21989de88bb0b6c4bd814d031e23e4499830f0cb60dec48b831f06a619c40e389df057e1d44787444f8cf238fa219c15f1cdd0e461c889d884e30ea413844239e5a245a1c8c5cd12650c1e3de84f10dc22aea101cab104050a6e0ac80e484e30b844b24203889e3f5403e906683ab064c44b41bf847e1ed20dec21920ba37820bec00b12b9015618380548017002c4b6401184e21b54253801106f605f430c820302260b7c27285710b8a167c2e582e1037e172418f890515ae06f40ea8e75053509c6253817d0c32080c08985710b8a167c29b85cb0b920b7c1708270837b17142e586a10d3206f47c8420382fa129c00885710b8a167c2bd85371dd2172436a82e100fa05b40b5817109b22a445b3843282fb172c25386d505c206fc0be82031b2a34a417b8dd2840705f436a80110b96129c17081bf0ae20b7c2e4890506f60c7c0ea820305372a945508a9f153610dc27c858b0447196c50142038daa129c170857100220b7c1bd831f0b92172c0df817d03aa241473a863b1cbe09bc66d85210b162ada0eac90515822aa45568abd158a13e473a82b5097610dc12e8a090a36053c3d28749057a0ae43f581c7180e248a0bec5cb094e004436a82e1037e17142e482df06f615c4350869902fa14dc29c853b0ca2142c06081d511b624120eacbd5098e118429d8539037a044c30781d5026a3f341c841d5898e2d9c24c8f3302e60034007858702a60a6a060c4c702da03020dec4c708c23f5c7df417d837a1b5425380110b7205f430781d50bee0dec16f857306cd07561bd88730c1106f636a861f094e0b7c2e582e1037e125c087902682fb1b547f385cb0b72301c25380110daa2ac405b837b0a2e171435085c90ae20b840de8df3093612bc25084ab1dd63ff401083f702fa1afa0dec2df06f606f40ea816d02e201e4060847a83ab183c0898a2b0fb106f636180cb8c4619aa03cc17100f1004600883130daa129c1ba82df02da10140de89050196036c11180d50a4d032e1318ccb10f607ac6904011894e0b7c2e485710626129c36a869b0d4a15b417081bf0406144c27480cb00222414297845d06ea10142ba80db019e075474f826084071a9434d8313094e1b5417081bf0ae22414297845d040637c4137862b04da14dc00c8151023e076c13089f702e212c4211807888bb0c4c2e485b90ebe1b54555839915422a8c54f8b171551080e36a84a70ae214bc18986a50d3615b417081bf0b720dd420286470aea036c0ac82b5019e080c59188531d3e1172297c2e1062639ec1ba8405044624942ba826f0a5e2c9a2bac2630c8d088e06d906f056a088c549457381ba036c30445718b92129c08d8ed4894f172c253456d802a145406e8adc88bb044c130860f048e1172008c26d003e004457f455d914a0f8a065c00d002e032a25cc0570ae21eea138c4e904e1129e25c855a8447086c25382231ac634fc1148d888447088c6aa821f1a61088e10e82231ae50e061c08383084e00522adc27b2025155e21688f680ef25dc4ba897900ee25ea293c1d504c1148e0c788e4896b13f425a45218a0a1a1432086a68a2700843ae450b889217c2274c01f0022032a25cc4b90b960d2c80944db917e23e40c789d684d709ac16c44b98daa0dec1898ea50d1a33a4809449d8a6e19a45fd44959206063c46441c5898e141470381c511a1124e2d4860b0c0112061218a8081df016407780ed02f63bec42544719c662a12231c5551f1d117622e8a6114c60ce4533445d88ba0cf419a8a7288bb29bc1a18a788813239448c891d02fe1a340ca818f08124084487441d9232065448744098812))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc0d885db040a370a0d8c20d015202446b7410d99aa361c30c8d2b1ade024405486f30e5200ec7068dc2813701240374071925e10b4498406f9b0e33246348c6b1a3e07ac04d80f500de0ec40868dbd00e23354149838b1b6e1c64300900b203236fc2a8827707a60f1c6e285b30922047425882c720d101c6664809b00de0ec468f8d87024e01c46df854d01ea07ac017832b0e421c64378844080e304346c38127076203d468f81eb005e31a4635871d0b5a08446b782351b6e01c480881b10aa237142d9885b092101c607a87110e321ca43788071000e015c01d8d4f0486370a11ac0f503d6067c38c87130de21ce428e410d876203d46c38d1f03d600bc0868cd5052636dc1e78dbf0a9a18042ee87190dee08d2037c09b199201bc6de83ef19aa03d46c38d1f03d6049c23989ad071624b45f4873d136a037412d85cb11e626e407889b688e707ac093843712250fbe0378dbd1992361c68f81eb0d222442037c09b01ea33246c38d1f03d600bc0868cd507de36fc30087190df61bc4054800700de01c41fd81650abe377c67843ef8136043466a8cc91b0e347c0f5802f18d231ac2aa861908a60fbc805819f036215446db8dc50732377c23984910aaa04747c743ef81ea049c38c86fb0de202a400380dd0a4601ba04dccc91b0e347c0f5809b19aa03e4441409b9a3e361c664812707de0ec404d8dbd05fa224c216889511360e9438e855c8137347c6c3809b1b7e1ba419543ef9b0e332409383ef1b7a0bf4348889087df332404d83ef1b7d1676309859c818f347c6c3803f022217e404b80c68bf304441088d6f0bf219746df854d03da1cb41d883d1172236dc3db87131ed91cb6110865d1b7e07b422a8ae9082636dc2f390431ed9197630c8cdc8bb7183c79345ad8aaa36f438e85db1e4e16b479a865c8e3b0ec40f5802f0c16370c48282111ade08847b08255000e4092374c54d03d61c6c3d08b910bf31c3c6e143ef9a3e15346648d8703d6116c3078dc30dd236dc1fd8b910f6e1c4c0cf409b9a3e361c2fc8db70aa6186422d83b1085207ac05390111c0a113438884f70d2e1c7439487a70f06100c38783ef1b8600ec21f8d6f1a9e08dc04d42d185a212c232ecabf085a2b0a319c8071145163610e856b8486353a25cc0a9087602c21c5c02d0df61bc425c80a8846b1bc4054800700e1068e6b781a301220e2427c810f0e1e370c11085a70ad600ec11a872d0f721dd43d9858d071619743198f728e47361c66a8dbd0e2f0ff408080370c8602cc28f854b0de636fc39482890a8e35ba38ac60103da1c6c3d08b911b86043c387c60f1f5d190e01b810107fa3d240594389806e28c41c445dd83e21ee43778b9100e2370c02b8f4b1a9d153e1d88cc901f215840d38037070a36f41f183fd01661bdc37987750e520e2428f854f1b8a151c6b785af1a5608342ee859510ae190c6684547812240140fd8d4f0436218a149ccd51b0e03e401b8d1f03d6067c1498719000e151a37fc0370bae1bfc37b86f30eea1ca43878dbf0a960ed41c4470f8c160a246e1870d9ade024401d470b9a3e067c30081df1b7e353c2cfc5550afa167a055c091006e040437f80ab0de636fc394859d0e0f00ec6e146f999aa00dc6c38d1f0df21c6437d86ff1ffe36f237fc1010bae02ca37cc19f0c02077c6df8d4f0aaa3a022cec5770b391bd666a802d1b0e03e468f81eb0aa63e5c05944b9800e2bda102c1f101f2403c6b785af005a0ee42a58b9109721edc6a787130c02347c106820481570ed41fe854b01551ba62af8f1e8d230eec1db8dbf15da36da2ebc3fd15d236da26cc5d7148e1362210c7df17fd0cee1d8845485f310846f141dd867622fa093c12705f2036c4a780dd139a03544c88d870d22268c1918db103ba0d6416489e71a9e178c37441dd83fa35bc6ec823d03b91a466c3837b06a60d2c4f381fd0bc61a4217cc8991b0e03f408182f88dd3087434846cb807e35c20eec5351b8607741128d4e8d8b1b145ac8999065a25c2362c98713560ce44b943298d8a0ca44a1832112811b164c38945066a25ca361c6c30d831b04191833113311b064a1832712ad0d361fd8dbe86530c8c194897086930a344d3412791f6049c36042fd8202041c17c4127824e0bf447d433b918a232425188c685fb278c4f389910d0205dc19f8c371b621fb43f787550e9a0bf419d83491b0e25f40a78b451f3a259c17089191182079c51c433b93ce264419f8db10d8a253c6c3821d0592353a093c9e1024e00446038899129e361c1258918824f27844f2899111f6278c093834d146a36c419d894e824f05dc33d897d066e36c41a8894f1232361c24481fd024d1b161b38db11416266419b898483fb087411081fc819b16bc2db80cd04111b0e4a28987067a26aa360c17f13c51afe4d386350bf51ade31a8a4085f30be466a46b589462272355cdef007512160f28d00845334d41148d6082ff05fc24245b98b7239fa2e2c4610b891a863a88cd68d2335bc11e8dc28d1f14841378d9c8d17178c2178b6c8d130d540a98e4115e615d2342c15f06b2199c46b41fd83fa370a13fcd7b04fe343233bc58b1c7d19d606e80148ce70dac48240c38042030a337c0c90a061fea336c28f1d9919466bd8d47043a359a326c1c7057102fe05f90588c9309244ff8f2c8c8f) (q (ReplayFast.packedGroup 6 0x32dc0f78d8282cb226c0ce89a480b7016c3ed415d808631b2063c03b018e3412094c2e11089049e6a58d6b045636ea08ac1151b6a0eec6614115876a0edc6634111923e25540e38982821b066c46340c783c232da059c951203e269200bc017001e0222057c0af207609341248882815f2514487824b111d02b628c815c8157102448f409b86ae32c2047c00116b901be0378ca503e2346a037c1ed03d6331a020c89b0496254201dc6e703d6077c6564037939e10c44f0403587620e6a016cd87006e36f40378dbf006a00ec016804107f2012466a8101018e35bc2c68091015e1bcc37d87290e7a072412a81e71a9e01744fa8241058607da037c035007600dc6de802d1b0e0bbc10a8e0d19aa0ec41eb87171b6d00d668f8d87006a36fc0f680371b7a01041fc806e806b347c6c380410076090c6a781df006e36f41fc808f1ade026c66a8035020202cc37b86f31bd21ca46eb851f2009026e6c382431a9e077c1fc840d1b6e11341d88e0c811f08f401dc0371b7a361c6e1804107f2023c0558d6f009233540808091013600ea055c0371b86023c055861f041a24da055c0371b7a00b46c3804107f20a241778d6f042a169c66a85470202024404dc09b0e61023e01b8dbd1b0e01041fc8d1f011e36fc0f6806f80de3354206884f1b6d023e68f80371b7a361c6e1802d00820fe40478d4f03be08940558cd5081a36dc22683b116c502ae01a8101036e02ca047c0370702370c0168d8700820fe46348c6b10ca35bc0478cd5006a02b2047c22f0afa06a42aa803f012e2d8c0b083cb07ba166c25885bb0cc62da201bc0ab005a01042058cd5080e36dc1fc80371b86183c0478dbf0a9604346b7809107120ec40878458821b00b405580c78ac2010c06340378156158401680430082102c66a84071b6e00dc6c383f9015a35bc063c20d038102b604886ab016102ae020840b1a3e33542038db7006e361c1fc80ad1b7e02ac30040ad8082102c66a84071b6e00dc0168d8707f20f6c38580ab83c61c62054c1e71235026e37d80ae811f0f6c2ce406f820200d4653860080af0ec4043403182da38ba017c3b10b4100b60178cc91b0e01041fc80311b7a041c0378cd5005a02cc37b86f30dc61bbc394808f013636fc0f883bb15ee015c2b5409b808200bc6c38cc9006201bc66a802d07f236f408380b30dee1b8c3798729011e026c6b785470a4a090c6a7805703ca08740e6409b808200bc6c38cc9006201bc66a802d07f236f408380b30dee1b8c3798729011e0834522408f99aa33246c38dc3087e353c386820d11a501be66480311b7a010420682151b6e0edc39b83e3125900c602083f9080e102c6db8cd5006203e405986f70de61b8c3ba8729149e36fc2b78d4f00ae079421f8dc300de35bc2a3821d0a4a0732037c6130aee0be2017ccc91b0e01041fc8c6918d6347c01781eb00de335437a80f91b6e02cc1bf855f0dee1bcc37d8de90e521cf430090111b7e147c2a88dc50136023c6e185a90bb2182c2bb8699148a35bc048900503f6353c10d81fd0352124c56782d71bca3f82047c0f9201e023c6b7409b9b0e01bc66a80f91a3e07ac10c808f815a0952037cd871a3e07ac1fc840b081a36f46db83b70899010603780410ac2010c0e080410152026c037808f07621c8c6db8f2b08d233546c38dbd05fa010c2b0820d1cfe09dc76d829119e23674019811503621f1c094408f8152335404d8dbd011e36fc020806f0e02175c6db83b51359026e0378041008615840e080ab076201bc02090091b6e026c66a8037011e36fc2a5837d0852361c093820d034502ae0378041008615840e0806f1ffe01bc020809b19aa08346b78091201236dc01b808f1b7e361c3078dc3044200ec39887330df61d9c0d885e701ea104c22a409b842a0444064408f8082361c037828905de357c6b782151b6e33540478dbd0e460ec437f80aa811f010403782ef042a33546af8db7006e19741ed80f5021901066c3806f024e31a46358d1f013636f40548cd5006a031c6db837f1abe157c0958ae9008a36fc26283b10792153430081ed201a1c6438d8dc30df61e842d484b90082163c0478d4f0ad206a43b985450cc63952063cd1f006a0bf42a983fd0c8602cc1d886f71bd21c2a054cb0500dd026e68f8d8700de031c66a809b07620f6c6df854d0e29026e68f806f018e33546c38ae91b6e1be430c8dbf03da043c07e888280df33240938d8700de026c66a80a91b7a05941028dbf07c607c479584c51c9601c40b283b101f200b409381b107161bdc39e86ef0a3908160548dbd1b0e0814664806f013633540b2854f1bd636da102ccc900de026c66a80a91b7a05946c380f9005a15840d3820d0362153c6b786f31b6e0244394837f1e5600ec6e1860b0aee40042908dda82cb1c046db83fd076e26b2054ccc91b0e026c66a80f9005a01bc10283b104ae36fc0f8825b08a234ac6b7809101521bdc37785dd00ea152c2a481651b6e37142d98cf084b733246c3806f0136335407c888501f200b410681b11ade1bcc04887290e1e1c1a12bccd50ac2069c6c381270c3234ac6b7809101521bcc37d87290e7a151c01d85a51b8615dc44d8839088e180c2ff821b0b26095c11ac19511f908166648d870136335407c802d00de15843808db7021a36fc1fd854b0bba) (ReplayFast.packedGroup 6 0x9c20fbc3dd0d6607dc04382a103ee0f741ae41f783ee23541ee82d103ef102419384fb05fe066c4628659097a07dc5968e430fe618c43d682ef07f510261ee89a701b6196427d82ff128a3d641c0c3810fd90e2605d838887f7037445e43dd85c20c3c1ee83ef996622b21eec30f05b6156a1e5c903032622821dfcecf1e1e26021dac8e90326221a1c9c8c9033222821c5cc6f1ff2272405e89ba8713114452e43819c921a521bfc2d713c50cae7298c37147d08be11789e084e30b742f2835f04e108be11789ea84830c3c49d422f84820b7411742418482230c0cd89a48483264c0438845045e0a4c06d80dd0c0a0c3c4a8834b06560cf41208a1b1b950906043824086fb221c0748894865708bc043832b03360b74464435d810e26aa195c08713560c3c49e422f845e264a184c19b11690b3e0ce88a08543066c464422f810e08bc4f68289054227a215ac19d11350a8641c8837032a23f419382ff147606744ec820711350a7e0ca89028293052445a429394fa23f2117c22f061e24da117c22f035f06bc4d3422f845e0a4c18789288527261c117c22f052619ec04384fb05fe269414f8ecf0fda392471c863113d23f2407981290cea0df4461429f85c2238a149c22f134a0c3c15a8cb2845f25cc1878926810f08bc04389e28513066c461422f845e021c144828f833a2272144c22f010e27bc49c828905fa13ec41e883b0242081c4db89db09760a3c3d287a70f521e1c3c1877d13d2173406e89c513a20e1c1df428f8976146c21b89e90b9a2712144c22f010e08e60cd88c4845f08e4170822e84f324040c9889e84af06ac78b4239852608be04389a68137095c04d8014841b22a40cc8880836b22d40c788ee831b08e44634087831a0b74043820d031a0b3c13c82ff129e2794418883512fa24644c883290cb6071c1b5863f0ed21db44eb87490f0e1e8c263813709123b0415f8edd1e5a23ec2478631136627841038eb51cce226426e89c1036a3ef44e6418d859e09e4043820d045e23040c6832b11f508be17f894f118225f448c8329029a196c1b581c71d8508361678087134501ae796858b00d61f4c39381f2810f09e417f8087041a265c4aa8323032a066c0ce8901118e227c16e8121130626e4324891e841b021c16789a882430a7c769408784f20b3c28b808702421acc0bf822f11d223bc19182ff0562196c1ae825511f2118426384091ce23ae2090c087097a09e4167819b033a0a8418d83090242083417f82dd102e20541948941040e0a243f3877106d6242a090c1530cf612f417f865b06421f4431f863109a60dfc3fb88870a1e225c26381371d6a399c0b984e1051e224c02281211106038c1b5889518f21dba1bfc67b05fe196c3e884d30c6218fc1be894d0cb618fc19084bd13b2173406e89bf139631bc3d8877106d6245a1bec153098e04dc1038a951aca399c7698ff286130b3c13c84bd010e066c0ce82a1115e0c2419588b286130c8c0cd88d50cf613ec25e82ff0cb61f4431f8631117e037445e82ef0f621dc41b588aa85df31bc7fc88bb1cc622e2150c2ff128622d440d8819111a081c16e898f12e20ca431a864704922432043c2cf035e0b3c13c898705de40e417f865b06fa0c2444782b102a6251428b8461098e04dc2f2817309c2140c1508a75031226744878a9500b210ec0e38045010e0f441e48a231ab50df632d881f103a0bfc103830885df0b3c13c82ef12e60cae240868485df22dc0cc888f130e19ec4a284bd05fe196c19a82550fa217ec318890f038e08943a787490f5a1f2c796899b1cc603741928c6f133d081e26381370cda081a13cc2ef04f20b3c0bf890085df0cac4f282cf05de0cac4c880db06b620c446a84af02a63bec099879f09c213c448c89b30bca3abc2c589d70cae1a4a195c2ef06560cce0ce80db113d0cae177835b059e0bfc0ce80db11aa3bec44684e109e2179475788970cae0952177c2cf13520b3c1ad82ff05de3bec27084f10bca3abc32b8987061309542fd42ef859e036c168c0c7111d09e619582d1059e0c2413c84fb05fe23bc33d809305ba23b432d82550fa223e43188137098e399c20488f511fa037c47b842d140616242c582ee83e3162c0f8432b8612065413c4309859e06ba17ec19511fd0be6191836a85df1f0c47942d784f2268a168c6b3059f0b8414941cd8fd2073426f8ad485270c3c49a88ad126e1b4c0c788e703320a4c44242c7833224d209cc139098a0e4a149c78d0ab507362fa835104ca1b4c3f483511eba0a5426f81cc813717f404d428992e218844bd425b8b9a0c6a12bc3570529095631a84ff1eb61f7c7e541b38bd206ca127c24f06e5094e76e82dd12fd09061bc86d8845f0b74476422b93e2265419f88fe83e31adc0f841b3845606cc57a422b8666094c51642258cb63bba106c2dd111503fe166830881ef03dc65d80ff1939081633c865908423a120fbc8bf157222d20f8c4ff1f91078e4a989f10bc62742073c9bb136e26e407389b0836f08346f54115822a06da0f0c2cf05a1073624d905c8187376c06141c98c66229a0e0cb01160e2c342158b0e818f235406388b6836f36e466283b91b6506c6343862f1bb503260d58ebb1fe9031e0cc8aae811f023c60e40c3818616fc064403b818e00ec69a41a38ba2108a037c06f1a0a))) (q (q (ReplayFast.packedGroup 6 0x92c4a18955127e23a47da895284eb227c440889d111a3ed4444413d86ee361c0de827905c221741828aa680ab09d402a813d05c2106412587048833108c43f413d87ba0adc591813c87bb222c1258940827b04f41c1824b12862554182893e8707227c450889d07ba2222176c24b066a223213ac05504ea0b840bd8b23056e34dc0e387c0856f0adc19a834313310ade4a1833912ad09d613a8b2302b209b415b898312e226144a0898112b20cf41ee42b7856e34dc6bc8111038e281c4ab83dd127d0ade15b8d351a660bb44cc834312850ade0e382b71286255c49f8f6312a5015627680550706106443d844792fa253c19a899087070104159c37506f2021c43d844704ea05641368d7b140e3eac1598b231a7d09d613a8382888f045c7f18a490d8e35ec69f8657140e0ace08882b3097a13ec4b88eab12b110464f28991060a259a1c7c3530379015602a89e081df25f44a789911752259a02ac055008203bc42282e120d21b5c79b8d7b03ae0dec5038d3f152e3eac08886c9172e264a077c055108a0b847db864f0a823cdc0eb8e2b042a0d4c58f815309c205e457980ef20ae098210ac441113501f64f389e512fa253c1f988c080ab0154020807d108905ee44580c5833222ca03ec2e10dae0dec6c38a9700fa27bc27a896a80fb36545918d3f022218dc364405580aa0d4c1bb807d037a0b8405cc8fb13ca25f44c889671f6a278a03ec041037a0b846ca8d8704f22174182863713290156422805505c2045c524838f1df613840bd80c501e602e420c807c81730c6c10a80b9113503162638aeb0dd603121c7c9e112d2226c4f480b904f2064c568865b11d9085620880f2817310ec4e1405580aa211203ec9e313ca25f44a78635038e34f202ac37b0a2e0b8408b8a4900fa015477d815902a613ac13680b901e60b8418d838f0dd6085421489e1082313dc208863b088d10464f788cd1329085627784e1042a1042223cf730cb625fa1c7c26102da0a1a18dd06b12b502e67c685a11f320c6c1a080b91f4d015608b8a49071e25a444d805513ca25f44c88fb511f501f623084c70a06399c097807d02da05a473c4055876a064c02a88ec809f013c7a0443f85463eb220cc41915b510ae21f842b095a1212220c19311f90d1647f8345130110fe2158ca903be32d2215ccbf095a3432211c89f1116221c44e83e51141108646189eb12a20f944bf44198496229a02ac64f038e092c0c980551a79102e32c8a18868b053c1a28f651d2510260c788b287e7335c1a187511dfd0f9666b83430e9a1fbc7804347831e22bc45983470ea212221eec4bd18c90e5e260867684eb09d425e83cb076a09e41cb8c6487070e0c4f1439786862b2a1c7c6d316260e0e44e819311fd07660ec88c684fb25f447d8489129d09d64758193111106f60de8a0d04ea2302106c27d12f906f610688fa818b03140de43818da610ca120c8cb04810dfe16e8418848313242e4844b0a060e3c7318241082218942e6866e86db3b4c0978acd02a6359477243659da6033c099812d1dc50d8e12d86e100590d766878dca81df0ccc07180ee86670d3c14d431b8b4213242b243198086414a18bc0db02b22c8c06a80dd04c2069c5eb81130baa114a156caf301e501f615686eb009a173a03cc07d0cea146477d8fd509d6037429d85430cd601e218ac4e11ced09061c18240818f03d4063431182161b2a0e2ce3103890c3e254848a8613021c42442ef810e3a1a157c087055d09c6043831684b7021c18c4241872e0fca098c4e5026106be1808afc824303a424b40e79c5a021e0438e45010e039c0908195062a239a090c087062206bc073c0e7033a0484043831501b62212090c087062a039c0ca812111cd07de71d8b2c8243021c18a892901ce06740438315110a021c07381f7033a096c1208ec7062a38c4090860904e2249c499892d1262196c27b8431059f32ac5014271810e0c5449c424185fe1b0412088871142227459687f50ee20dac441425b810e0c5449b4241810e0c543468ce8845f1b3c34183630a6107de043831518f6039a086cc6f1175039e0438311062a24aa043c1f713ca021c07381f713e5039e12081f701ce065448040e7848207dc073833312a9039e12081f706d20c6c086822f010e0bfc12d889f024209c42e680dd13de039c4e389d30cb20db212dc19d048307dc4d482e1021b09040fb810c848307dc4d4824103ef021c0fb89e703ee096c1bf81f7132207dc12d82ff13c6268c59683270fea1dc41678899049e2462167c1f713c6096c4d18327165a1fd43b880db13460bfc4a7836b12310aae19c833f145d096e18781f71269081e0ca88e683ef096c0fb8207032a23ba12dc25b040e07dc150c19d1119096e12d8121010e081c1b4827103ee08bc4c7831b131217344c583e51329096e10381f70611081e0fb8987061e24a40fbc087040e0a8414f82a1010e0f7410381f704b609c4167425b8542081c04382cf010e0f7410381f7045e04844f889df1376096c1f289c885430f7404389ab040f081c0fb82dd09f60c9c17f8381077d081e1ee81af07ba07dc0438207111e0b744d384bd0cb219ec27d82ff12e61b1476781450fda10f421d8e491336267453d82ab0d7d081e1ee881f103a07dc1178121040e266c12d85fb0d7e0d944ce427181b6) (ReplayFast.packedGroup 6 0x257a034c2df019a010408d805501ca036c58f8353019e05e4591831b01ba09b400a80ef0222260440a898312ea18dc74f8a9900d2162c05f80768223097c5c2813c81cb0b7c06680410236015405c80e512b226044c189750c6e13ec23640e580aa039416f80b9019a04444f7896b11fe19ec18281770276254c0e689e88223010408d865b022225b44dc890114ca3b5a088c65b09f60ea44af858b140625a421b85cd12c1039616f80cd0082046c07980e51302260c08889750cf607c2072c2df017203cc27b80cd0082046c07289ef12d6281c47f83050c7a05dc19b875a81cb196c27b84b308be1434072896d11d6257c31a8425029e162c1d98f7281cb2bbc1d4890080ab01044c8890d00aa0b8416d88b501ca05ec0c780db11dd04a600781b9017616aa072c2e1010e206c40c8041036a0d4c7ea81b901763ec410c40559322265c02a895b00820b9c4ca89930702266432c85cd15a2262c216898d01ba06d202ac95b00820b7c08d899512e2262432d8ad1086e264c2e6898a8083010448c805500820664441405581ca172c020805481cb010448d4055a0420154066c91d121a247c48489190752242a02ac2df1155010602080550b9604a2062c4bf0986278a04ec8a911720cfc1cb404180820b9c02a8313013a0d2c1bd86d5108902760de804180aa0b7c06683130082086c062837b0ce2172c04e40c585be1b541bb809d02a6056477d84e101d200545aa80e515e603cc4c980c512fa278c4b3885913cd03164f48fab12fe12cc27b80c513da1a0419c8145086a273a062c88910a2228204ec22910ba085447d897d17b6278a020c05505be0334189809d06f60d9c33885cb00822c8c69f81c712fd027616f86d506ee01041c780c5013a04e43408c251846062c28284c71ce2226c69b81e902a60564579826d1af2281c25e8e3f1a0e2f8423c81c283d3064c1da82ed11d9062e02080c502720274340838f01e612cc0c5815302b22c8c71b826d1a6e35e45038e3f03d2341c5f08cb906820c620c5c44104f1033602a86d1031608342ea8683180e145c18984610a0a131c2e280cd0b71083602a82551d4a02dc07985cb04f223f40c9885d041a3ecc4f14279913a222c4448aef1101095605b8229954e26420ecc8b3091222ba0c5c43305cd05ee4ca88b5132e26644a183e512e1057619f833911d9052615b833d128102764c2809d12ad051e19c8f63090e319209cc2b712820cf44c240c5928625c404ec2b702f5015606289e51322015416d82df12ce23044f184c3013a279c32c8eab0a0227042e689e0813b0b6c1c089e080ab03144be8831132220d444c89e500aa278c0a389e71d9e0ce43f784a30f4603cc79689b302920b84460809d031618c409c88fa8293278c4f2899112fa3b3c3f787a312ce18dc3a38f62828f031402a814702ba27820a3c97d13c6196c418899113ca02e420882e7163e054c25782550559031606282df0452076416f82db04f205240a3819905ff23247ca88b084f3228444e888d15c63e4c444422985be0b6c1c0882c828f066446240c580aa051c17081d900aa051c11482e1029209e4062867b09f60e4c76783390cbe1fbc0cc87a3118a077479684bd117205140de82a701d210ec21a89bc84f3052445087f9113a222c3fb887f067228e404e82790946162c31880f3112204e609c8332845301540a3815d0252051a0aec351010e13b20a3c14702ba0dd417f82e704520de41e589f3130625b40c98a01083224021e5c2ff09f609d44ac896b12de2b9425e83391f8a042443d427584ea26041c1cfab172d09d61d4825f0845057608b87e9132627a44f5806912d1051e0ae82e704520de413a89f3130621044f7896d107e3b3c0c98f630fde24040a387a3069e3bec221829b055b1384156427584520de41c183dd069e064c1e5885d04ea23fa1eec3dd12d6281c4c0842393e20d14500841982ea3bea1eec4fb097a3eac5cb895912de0ce47e281091af90e0e27d8111060a25ac4b78ae5097a064c19c8fc511d610d4074896286f322844458339070508a64ca888d132e256c7d58ad1032610d447780e91319057617381170fd2264c4f581170fd227a4034906b10b901a61d4897e80ab015411482df05b627944a7899112ce23044f184c300d20de421989e7067a3192034c05505b608a44b389e513c618dc44c82df118201a44a7824b082220c441a8cb71b0a06f40ae87c9007e3e9a114c2df0f820f74114834b03790f7616f82db05fe0de421983dd0846092c223887a87bb26544cb899912b609d631b8ef084530b7c16d82290832108c125844b04ea0f72225cd7d088f0cf41c9442391420cf41c1441985be0522114c2df05b60e0408b8f470082226c0a4841904ea35f40de8481047a08a220cc2df07bb06644634275860a20aa02ac05504ea0dd41c7c89912fa253c22382ed849605ee0e3817a85672c8c6a7427580aa279444c897d129e111c4f181c7049605ec1bb8d8708220b8446083e5071e279a0bdcb231a6d015602a808706f20dd415983dd05ce09d45918dc9056e0bb418d8943027b25541d489528223260c4b8830512b1015602a831f06ee04f41a986710222092c1c182e1083104466c38b231a7e04440e38971060a05ec1708958827b04f41ee827505c209e41258a0e84f318a4440427584ea)) (q (ReplayFast.packedGroup 6 0x1e42ea85cb0082039c0ab84c70a0a11840018aeb01de3d02001c04f0baa172c334853b0a72039c0ab84c702c61414230869d0d32000c04c8ef709622d9c1d6812f17ae3752001c2110ad20ac45e38c3b182e01d464b82210b4e028c2be8bf103be072c38f87250e261cac37884d7033e07ec5a48c830006001c7a083b100e5028e64b84a50cd2161c64881d103da1eba03acbc70ad240dc2c08c9117e215340e784d71691013e28280e70baa0864027869901461a742e584c708c2055c1d5816308d2029422b845301ea020c1d88bc716f230ec5a481eb00ea38143768c830e2638543008c90809f17542e5804102ae131c282846108fa2bac02780ef9dee138c0d086a6814b131c23081570756039c71885050d3a1a6405184a5187632246358bc716f2070408080a5173e0a144b440a5898e11dc770889a8147131c230815707560294334853b0a723bdc25884f316ce0eb40518eb081cf14140ab8af281cb15c446d40ab8156010449d82df01563a94062c041202633a41f740b985b60d2c0af818909e2056406d80dd017102fe31a863d12d502ae16d80ab09f601041c08929124a24e449e84bd0cb23aaa05ec29908fd02ae0208936813b04e415b897080fb14147924079898e1bac7f48c6d15d501de6078b8c80cb3094611806480d7071c034c24b00d501560fe8d6e8083010402a801113c2010402a801100d201dc4c9807901b60d2c06e867513da20dc4f48951139e3f5425e8659067a21bc63e8be1017a270a03cc04100aa004403b82df052501de0208055002227840208055002225fc02080550022246c0208055002201a403b82e10526264c461814d00f20ce476787ef0e9a335c7ce86711072254441b89e9053628e40dc8d0680f3010400889ec80ef01dc02080550022278203bc069008201540088077121a248448589090d02197c19c825f0d5e3d9c3f788ab0e9a046c15e891d090e01f203bc069008201540088077130a01e4173898512e21a04020811b01b626040a484bd00fb2f8471f407980820044476840912e2010408d8981097a2f847884077808201dc06d82e70082015400880691326046c03c84bd17c227b478888fc80f3281c47f89f10456053c32f8e73077d01de034804100aa004403b867500fa2a5c03c82e680fb010402a801100d201dc0e382e700d2010433a80550022046c2d0807906ee2c8c6ae8be113d101e6008811b0b4201e418b4077856e264c03b8957127e23a432f825f029e3e1415e407793260adc0e3896913da097c7c282b880d3010402a801113c2015405b80410022246c03482e1052501a602a8ea505ce010402a8011016e3a943688c071826264c202831f023628544bf89e9097a2f8447e8e831aba053c3e581c70e9221b449f40558082015403482e105b601dc04e80db027201f405588c7123e260c4f989ef12aa1a84787407d80fa2462055c05500d20b6c04e804100ee036c09c80ab120e24744908cfd123617344898c7d01ba2452055c05500d20b6c04e804100ee036c09c82e1015626044c289411f5610842e6897718fa03744bc40ab808201a403b809d01b60b8405588c513e20fcc4a940ab813a01a416d8fab097a13ec02a804100ee0b8404381390cea02ac05f80e5018a19c40e383f3044a1d3c3d6851b0b9a272421680dd13a9031659180c51fa90396043800f037202ec2bd40c5835620346508846817f232445785cd117631f41fd40ab81ce19c446183f313d9027603480770082036c02080871fb2037400a883702523fba03bc06905b60b8402a8041015601dc4fc82db05c219ec04e89e312fa01f44f388c111f60aac2888a391c9e05dc251858b0fda1fbc07989b30e9a0a9c06f8225138227340f3850107da1e6c61c83771841027616d809d018a060416d818f11fe240c1f28a3902ba3c3c474858b09461fcc47980f30f5a037c15388f718de23d204ec67b05b60b8446488a9118a02740ae832b068e12f406f81dd0f4a22f4153810c80ef01a416d80ab05c201544fc82db010e02fc4f1807706a213b44f0407791f625f403b827c817f0b6c1708087017e03140c08087031e23fc072835109da23f2072c18f1006200427d88e9066a071c112874f0e921eb43e5851b1e5a23f447985cd07ea155c47a40bf9152231405f835109da230a05fc8b303b201de14e874e80d30154020806905ce01dc06d834b01ba057c72c815909e202e405f89f113c6254c0f189d10d020cf443c89c50b9a1b5c1ae40bf817e27944b389e71182253c4e68637018a2d3205fc0bf13e625544e98659067a31f44e385cd13d502fe00a84fb017e20444b7893f12c63f5432c8a5712be0e244b440bf89f612f400a815f171a2e5c3f286570cb21eb461689d507163f5205cc38115be21aa03bc069147e01a402a8077017227944b389e7118223ec205832b0f9502e60c682ff143e0c1431b8ef1092901de03482e70702278403482e707020a4a034c05500820b7c08d80cd00d201dc06d80b912fa25644c08383130502e616f8139019a02e44f789e312d6254c1828275038e0ddc1ba82b2817302e44f28967028e279a05cc4bd017227cc82289b8817312f433d83a912de19dc4af40778172039425e8fab017e01dc5cb898281cb27bc503834513e102fe32d84bd00ee2e5c4f98fbb120101de4b788eb1e46) (ReplayFast.packedGroup 6 0x85c00841cd841e00420e5c201002107262de8010838b173400841c38ba600420dec5d1002106e610c8010816b02d400840bb817600420dac5d5002106c61968fb8834713cc6fb83f6833306640d0c041134906660cc89ed11fa06841b486e08343004441b89e1034225a44f481a312fe064c44d818b136a196c71889d909ee2f8450184370baa270a0d1c1a105ba25a20d0c9e10d0609dc0d082b51e320d640a980db02b20374154827310d5068613b819f86d20b8a0ccc6a916e9064e0ce89e0824b04944b3407d9116097c4464015802a01f20c7c0150ae5038e00a80e2831b005451b418b802a0d920c0c0150361030e00a80c281930054064417b802a3fd2056c015015905de00a868882cb00542c94163802a15d20b0c01509b5057600a81a2829f005414a414d802a2a620a5c015159d052600a88ce828f00542b64145802a17c209ec0151d2104ee00a8160827300547594129802a3a3208dc0151cd9044600a83e8821b00546ed40f3802a1512014c015005103be46a82d081cf066c45540e5883a2392066c1570d6503166138ee7170503065db8bb909e5029605281c9085e10d458640a5961e18cc21d8b0a804b0104012881c80ef13ec25e8204804b009441f8811106220640ca8801018a01dc05288150bde20ea012c0c1102220dc418883b100206743fb80dd103200944218829097a2cb43f987ad18de17244124025835600940098021035206b400d86cf1d7a3b1c40c880d04d2097c3284077908601dc41d40c586420c9c42180a5102903060ca88308173010417140ab8b960042052c667035206b41ac815f05b1028e18081f6813b209c40740999c420042046c257002b0104046801510060374581408d907a0a343fc8191103d01e63c9877880eb0cc47804071866216c202ac4bb09a101060208010807b196474e401180aa22b4038892b04a201c44958011007a036c1164071807a01c44738935015609ea038c2bb00ab004401e805500e224ac03a82df04c501d606d82df013901c602a893d00220c9c494405580aa239c03886dd125501c6494805511ce004419b808c80ab004401e80db1252248c19a8323124e02e44954011926e24e402a89350156249c32d84bd007a004449d84fb00e23aac494407180aa24941708055007a24d4055855a80ab24d449c892900aa24ac01e8075124e065432d88e700e2066c31f88ad1266037404c4071926e24ec038807880eb24ac63a88ad00ea081a038c03d0c1217240384075926e01d449d8ec700f101d601e80db12460c0c339876b1c922e3416e892480ab24ac0cd80a5127624ac03a893d0146249401e819511ce036c494827120de24e425e8055124e3b1c49b40558602248c158825f01820dcc49b86cf00a903063b4876f0ea61eb428d84cf099a0bea05bc87506d502964958075127a028c49288ad007a202c404819511ce24a4466893315320d6449383a91271028e4568207007a202c40482dd06ca24e4493892d0cb6028c49d8e31126613dc16740a389f60b3a03ac075125501e603c803c80eb081c05280a3018201d2051c6a919d200f203ccce9040d01d627d8c30807b24e449a8079110a028c01e893d00ea249c06288e701d224a40cc819d115a24ac0a98b1f05c20d4c05b8e6f02f22c8c49280cd16c20442062ccaf126901d601e893d014624d4442878d1ad900f649a88851ada24d401e892701560e34495403d814600f449189291d9e0ce43f987ad126a22140ce8075069e24aa01ec935097a24a476787f10fe61cd43d68937068624d40628e891fe200f449d40c5926a221403c843b087a24bc49683f10bbe08cc4824075926a22140cc88ad02a601e4405880902b23bec27080e315e601d434b843d020a24b40408cca814724d425e8885018a24bc21d8ff10f4a394c051892b0156249c0728cef1279039605188551255031649a838d00f20314496814b07e1031649a892b110a10f4062893b0daa24da062c92b0156249c25e8e890f521e8c7968904811b0b7c4934079910a24d46b6888500f224c449a8435014624dc49a892b0156249c491880b101224a4046893d1d9e1fcc3d680e50d2e1a3449980c50a0a0ccc0a98af281cb02ac49389290672197c49d84fb1f8a030625e8938811b02344954079910a086c16388ad126a064c4738939071a01e2052c6591271028e1c6893480f322144988923125624a449a80ab124e196c19a80a3127a02dc49d83a900f1028e21a868114be1dea04cc931101210d42188071110a014c496407985c2249203ac0f3125501ce1e483d5096101963418ea5144a01d4032881d134a2cac7638f1500e608ba03ac6831d4a289433389e11d8e1b3c78a822f0d8e20c4039c2c10bd50196333815700ca30b41ac8bcc80cb3a94512806505820d641ab82350bd608ba032cb2b046a2a640b2404f934a25a418089928007131c23081570cd214ac7188505000601e40278ef71f0638cc258857f00ca11f4575816d1bbe098434f8ec9123501963518002809f000c3518e310a0a01e416f847d02da0394015c519123a1e040bf89fa8007000c0e2866902ae131c23082df009e38cc0e8857d059200ac5d9806505ee31ca027c00305be013c37e892a809f000c0e28157098e14142308ef71f0624141308cff0181001e6938d9303be3572001ce310a0a)))) (q (q (ReplayFast.packedGroup 6 0x3140008b8316ae306401981b70072024417980b1034a0a0a000c04d054a04ec0628087011e0a442308f2b034e11940008b4b16b606dc0b0803905e60a0c372872f03f22dbc2bb858116d602a45a7413b811e014423084670285023e02682a3009a0a94024808e818b2dcc0008c34811f013404780c5027600045b9408f810e11842fd898f0606277405589d8810f021c047413b818a00045a5846b16c901360a08041009a2f04175404d809a41b208fc50113c9047615782870125043e011895c8127085c011c1bb033e25a41b4802312de029436780928047259c10980230d52043c4b1836901b6256c49f86c10db61a0443c85c912c1008e354810f12c60474011819d1112036c49f86c11fa1008e2ef810f12c6047410a811f1b620da44ad817d0d0217240118960823f0c9c4ad410f821e259a08ec967023a043c4b1411d823a0d641aa896712de256c340893f0bc6008c0e28960823b0d64051410f81ba084a086c041060d03ae70881b8819b10b42c58387097a0e8c1de84f70efa1ea428d40c19dba222a03cc0791e010286078891c813b2244441889d1142227c260858b089d026e04f81ab011a04ec13540938f1a2a0430686e081130ec4044401f82361b3200cc60d1e321b6a003c1c3000d00260208092800f0284020847b000e002400c81cd03b20854020801f021a033404d80c11a060a2c6ba409b81361194315801900820272066c007013618ac10a81d90012007c0868019039a01045ce8ce301820276160809d04b60d7c35281b50bed030610a8183043e0dbc4a2409b810e2acc3d5401f823a189c14b8ab30311001e02086b3029e002400c81cd03b2010406680e502e205ac10a8007003e026c07586530126020c0604007821e024c04180068183030408f8d031a0208744a2411f83da077c5f884631ab9001e04982210b42168c003410f858629d2075c215010e007c7b486a30ca62844263864e819b0334075410d9a1a1c2467240eb801205cc26484c7042a01040498221038223ec47a88f311f2316447f40cd810e055c0a8826d0143053c00481d9042a033400f400980120284020847b0d66021c05180a5822e2aea050c91b0082002423d816f02da05a40ec842b05860764020847b0856006410a80cd0f6a0284052857d04b238ca004c04108f6010400486a304b5033635180870382362a004c0410012096a052cd0d1b2a0a046bd4009814a05bc0b481d9010e009410a8e5f0012028405181dd037a057409484b10afe0602004c215010e00246278bc505023262060c2190492284a052c08700820b92050cc51178e0a0464d409d810e047c13640198382006204dc27f19c900660e1801880fb0104359402b8cce0b6200cc0190401007e04e8d150182369a00cc019003e010410a81d900fa1a8c34f8087004a026c0158245019a08a200fc041042a076403e80190d461a7c0438025013600ac0de813d030207440528d25003e161c1d380a0805706cc1b08dcd1a420a046d0401f842a076405280190d461a7c6928087004a026c03e81cd039e010400f86ad0219007e2be801f06c20b2c05083db07b210ac0158ef700722fbc64a8b77178a082c5a340a19eea116a04dc1bd0a26057200fc5770afa091a00cc07d03b2021c012804100120064136826f003e047c640862d0d4a1a7c0d183610449006603e80a5039a076404380250082096c0de869f03ba026c352869b05820b0c12382c305820b140438009166a05942ff849d0032007c08f80eb014200ac411810f04c1068e28b815d0bfa068a112c0871cbe41a410a8fe30366060e6e68d21051633ca0b2c0df012501f603e820081830a2c675407d8d3e077405586a50d360304052804102ca036c07480870306085422b8da500fa06744b9825f130d060e28c800904da007c0bc8fa082cb06f404380250d3e05940ee80ab0d4607341aa815f04520564074822a8183146405281cd03b2021c01282010d4602ac0de869f03ba059406d80e901c2115c1fb80c1030a05e40c18225045208ae13985370bfe306a114c13d037a39340c0422593220854043897d04da097c6d240c18d4a1a6c3518215010e3c1c00484f30182311c1408c8683870104055825a814b010412d80a5010e009434f815d038502960528201038702ac05141c1836a0802052c5f5014a053e020847a814b17d42fe85a90852021c020814f038608940e080a501060baa0a7c087004a09140a74225838606f426c81c0844308641a4412f825e00a210cc195065e3d5c4f14215842a021c10bc04112b9085610a836904b50856055808712d1084e0ce888884233b6c0b9420f93ca40ac4d141438546050a0adc15b06bd08362c380f2840f066c45c4205833622f2100c04104b507fe01481fd85460a4476641fb91ea2704059c1951339028e02089a5132627b405980a3010e1b7c0fd89eb060600b20fdc9ed0326278444d80b30146264c4f486df0336230c59687ef0f4612f40ca88fd03f618c412941fb810e0c541bf40b3864e264a051c19313c225a44f489ed1136065447e80db132602cc051401586be0532008c015002107de2e3801083030604008416182c200420aec15d002107c618e801082930524008413d827a00420f5c1ff002100160028010821b043400841e98b8600420eec5c1002107661098010839f) (q (ReplayFast.packedGroup 6 0xdc0e289c6806f010400a8031016e1304050858b1d061f5c3b887d50f5a03341908303011e13ec1b9836b1ff202bc06e894a806301040508017011a005410a8973005613ec097858b028e088a015c0411345001e10f861b000d005e02080a104060054066808d021e04bc036866706b200ac018803b05ba339c04580170282042c0be40318b3e010401580a103ee0054066808d021e04bc036866706b201bc02e803105863b346738037044100ae1018481052200aa101c08d022e00620fbc01502c204ba036c06d02c3162c050412f808202dc4d3406d8082083c25d800b025e08540b08e890f521df40d7818f0782028403682dd116d06be2f98a8082c301040a3c43d0862223c06e818e825f0c0c097843d0862227c06e89d2825f0d64540878d0bea185430889550646371a087c08d019a0684087830313d5043e113808d811a02ac0d040a981b602a2046c08d01560582046c04101561a0c0668abb011a0bbc08781a1060204bc10e408d8d1a02343418abb01562f840a38015098206d41cc8dcf1d463a0c3ea87ad13860e1c02a89d6828f1a0c2aa8598825f097c4bf40e58d9e1a0c1778025028d0336020812f029a02dc00a80e5132e264440c81af131a264c2e481471316263c06680a0835f18244c9418f8082267a0aec041116d0536020898681cb03944c840698082028404e806881cb264c02080e50542261a072c041130e005406e898d086202dc00a84c11d121e943c3852f038a262a047c0b7002a01043468ce701ca13ec7fc80db0f521e8c04780e79e5a0282072c21b01b606741be40b793c60a3c04689e309f600544f480dd13a23fe40e287a5138a1e1c297408d93de02ac4f44037811a003c0a04015806e06bc4db80b7137200544d9803711e606bc0ce80dd112102de05589b4806f1e640d74023838e067a00cc041157600643704015936623cc10389b3004600544ba89bb00ee057200ac041004626ec4d988210d1a0ac419684a3007226c406d8014804726cc41080371362131c0728975033a22444c480db06060ea41908947004604dc0c780a104ba02da072c82106b205340ce8890806f262431a89b3097a20844d786210fca1f8c0ce87ad0f4622446378e891dba26b401b897506b2080a05fc7a513d2278c3c8883b0336065446288ff1da603741b68123031627444ed8b1118de02fc4e280a58b9227ba050c04101ca246c115891901422484052890701ce245428581c51225039e1158919033a037444140a5845624640ca88e5033a036c44140a1923608ac48c80e70156028416e822b123e201448e890b014a18d448b84c70c62028409b8e67152a24640ca88e502a60674441818b1aca07dc1cd40a58456246427d84bd1dba1f347248e5d1219028648f891d12322424050890b07522432050c0410142239408b801901490286050822b8082243a050c0a1123d05d630b861902e908a60208944844f01041b14215808226a20d7c041133505be0b781cd03da0852063c041018d05d61098183076e0692077c0411339038e0ca89e2806f00dc4da40a992320104054835b13ce268c4c8835512fa3b3c3fa8771063e22644f08227049d02a602080ef02a626444d1889910623bec0ac84a701d202a44e689e701c625f40ba813312321e7c4d989e30efe3cb20bac041021e09b40d740e389e23c544f040a98082138457989d702ea268c054897d05ba043c4f18033896e00ca054c04113460c9c34086a91ca21fb43aa80e3004604cc3cf80a8844f0104055820e844b0104174417f808205fa08ac041134d001e00381148443001c113411d800e047210fc0070699026600380988023001c008421d800e1a3a093c007024d00b6003802c80df001c0374219800e3dba075c00701d506be00381ae828f001c0a34217800e2eba10ac00719f1084e0038db6841b001c6bf420b800e36ea100c007183907e60038c1e83bf001c6d441d9800e36e20eac0071b05073e0038d84839b001c69a41c3800e36020e0c00719a506ee0038c9e8373001c68c41b7800e33120d9c007199906b60038cb68357001c66a41a5800e36f20d1c0071b7d067e0038d4e8307001c6644181800e361a0bec007037105c61c88170828706b40a140919c620244171412f825e22320b8c12903a902a648c89e31366162c054416f800e37746c181df1a3500ee003803a82d3010436c416182c227820b2c04113c226940b0c19503360664461415d85ba008a09dc0410dc100f6250813a801705f4005803c828b131c7eb8144825f04bc4c8414f80820baa01ec03d1351050e1578024828308243038dd08277127c232820c826b12fc25e88c4825f06744c340e38602391a062c19b1321027604e890e816304d4097402b86b200aa054c99113ce278c4d9868108b900ae0af802a813b25cc0e3894481231914320800301e5023e0ce888a8073067444f80391141021e4468303009b0104447403d860a261a01cc19506d203bc440803d0072222c59c87ef0f460cb40a987f709f619e434683690d52013444b8137098e05cc44e809d010212f476e8e35072a18c42878893085239941e4842d09ba138444a8efb1f02056c071404d91160cb435a403d85ba00e60118077113900ce5b8803c8003023c2308f2b038a023c230839f009a0a94148813b08c2023c79583f9010e) (ReplayFast.packedGroup 6 0x664c881dd029a03144b881d911de00644cc866702ae1ef41ac84811d8e05e416c810b01ba2cc200cc14d018a25c4008895b0006263c0ab899103be06d44c54003829a03144b8801112b6264440c81d911de00644cc8077002e02ac0de80028033045c03280188077013401d41e3809a051a0efc65909f228a420b812303a907760ee80db11dd07764c881d9832a05320c9c1c5028d03164c8819d018a22d40d080171322064c4c784f70022065432d88ef1f363d6c0a981230faa07543d68ff901ba26320eac10300ba05ca0d0c0ab028d064e15889910326066c45a8e310171064e4c8801709f6064c005819b032a22d44778153098e04dc0b9801100ba02842c580dd044610c44c641939322067413380db1286056e15880a1164609240ad4147828e064c0d040f5802a2e8c0dd405781ea015a089c0f50675021607a808481db03d407640238226008a03fc07f00450136026802280bb017401141cd8892008a06fc0df0045036e06d802281ab035401140d781ae008a06cc0d90045037606e8022819f033c01140b5816a008a05dc0bb0045034e069802281a30344011413582f204d208fc4f9023d072e1d8839c802b0f9c00a41c187be00520ddc3e1002906e62228014836f0f3c00a41b387a200520d6c3d3002901fe03f8014834b0f2400a4199878e00520c6c3c50029062e2ca801482f7165c00a417587ae00520b8c3cd002905be1ea801480f701ec00a40818102005209ec4c5002904ae1d38014804b0094079409b8cc6026a085c2d905ba09ca016cf2b00a2159c283810b0dd5006e00d8045005a158c6fd8e31004a0774020402d803604ac0b6847c803701140de812b15d2141c0a78225098a0014055802d0a4e021400d813c815f08dc057416581de10ec0154143887a10e44e04017802e2792098c7a31e5a0042087c01d0021005e4f581c5042a0654480819d004603744e989c7021e005c4f9850b01b62552087c215032a240441f819b118e067401180dd13a6271c21684511ee2030c024818b0015028e0e580a2801303d4004410389920052061cd9106e20692051c53f0a7a14d40a4802d02fa072429f853d0a6a030c09d817d0146050c29f85a90a5a04c411f817b0046043c66581031b11050e0be813108560282098c1e91609028e29e85350a5a14fc0c681490145041e25e84b713ad040610981ab07fa069207dc6ad017e103c0a140b3816623d207cc10101f2070c07d81b281f3041c07c81c0820306b40db81010375042e152843e82133aec0be4105929210dc4a740e5825202a2060c94f11d206541144073844623b2029c05300e5021e16e8092809301240b24073838604140d640538212040c0db40498092185c029810b00df01bc0504053812e185c024802300a60424082820103f207540d6803f062201645b184c9014205bc0d4816b1f4611c40b18f2903c1014e30d81c30142186c30b804900de01cc0f6805303b101ce30b804900de186c0dc80538212042c011400782ea001a026c451002900e61d280148047008c0268899007202ac0a340238012051c02688990fee005c28b888d02e2225c072889f0022235404384bd00a6224c011860d00e61e143f18a81018101ce0a98011098a118428b863115c63ad454a813709c205cc77d86bb00e5008e3fb851700a6224c00880e5113e1314230819915c604c416e8887111602847388022833312f402687850fc61e34060c7a3018105c6055888d009a226400b889f010e235433d804d0fee054c00886210f2a1f9c09187710f3e12bc05082f9110d056e0e381cc828f00b444d404f838a06d40b4402d834227840a3804f0336230c0ca802c828f06844f088370146051c47e801703160a220a3d04d034102460bf8010805b06640164041808202420a1c04102e10276020809c828301040fd40b3808202ca09ac04102b504be020820e809f0104027411580820b5a087c0410d8903f602086c281c7010419240cd808225ca05fc0410dbd02de020835e815f098405040a980821b6a052c40d0131023e0208328811b010440e408b808223c2041c041135501b659e801080bb020c00a400b8082002a01dc3e3002900de29981a70a86192c0a14011806e274408a89e3033a065444e80dd11fd000e020806500061b7c0084037822a038c01b803b11fe104c0f185df13c6010400b8115107606740cd8a81113a23140c582e2807723fc03689e900760172036c9e900da02ac4f181c5138a10b401b811512a627bc4ca83230606077c0d286bd041501b608a88ff00ba278c01b895313e20cc428589c5011601b43588994811713ec052406d8fe61eb4729811513c600dc4a989f10a16271428c806d086a227411c89e30a32045441d805313b612cc05f406d90761a5c28d89db026a014e029824080bb278c01b811512a6005400b8431097627c4198805d075e13542658a4280bb1e1c3c587a50fe23fe42669002806f010401b89a713c6036c147403b8082269c4f18451051d00de4f182fd022900c607e8180802f010404680cd002a005c0508031016e13042c58037041e25f41908e830fae02a43b8836b129d00de020808d006200540508017019a00dc4c18303011e13ec194894106d606743b7888b0f5a03747fc8978806f023401880b7014200542c584c1021e3a0c3ea87ad00aa))) (q (q (ReplayFast.packedGroup 6 0x64c00980dd0281004e04b8019053e006404b801b01be031403e80c1179a004c02a87a51ca601d2009c19301b2034c01c805d0206004c01180150096053416a40758022006403a80b48037025c00d8019032a23da04bc0db01ba029c00d882913aa029404b80d5019222f40a981d5008e02c401489cb025a024c0ef80108193066c00c40a58036252c4ea84370149029e00d84f901ba252c4ea8003014e10dc08740a78032078c011805d0409029627c801d821e000a00dc01b0032066c03e80db0191006e21684f9156a078c02e8023014e006c28d84bd0021006e55a842d09f21e943d387870f063b7c20083a1070a004a00cc1930056006c052818f01a203bc27c801d014e004425e8c6f0f4a1e9c3c3878308020e1400c8ab500260e8476f40198326006c0c780ef0056004425e8c6f0f521e8c00c80cd01ce078a068c07d005603740ae84bf032603bc01584f9003a029c0c780a507da31bc3d38783080500760c980a100320334077802b003a078c02a81310f5100760c9801b0056063c077801900462ad402e82248033004400c8003009e020c06d82290056064c07784f9003a0374052404f80321e340278a80814b064c05240c9915e142c46440ab815602fe18180b58342005a055c183030207940cf40a581de10b40c7400f8606005a006c00d001d028e0cb88c080cb01940a3409b82f6051a01dc03b028d001e0038146812b05240a340919d8e051a045c5ed028d022680a8146810b2f2c0a340818d9e051a031c61d028d017e30a8146809f18340a3404d8bea051a022c5f3028d010630b8146807b03a400440378102031a018c0310355003e00780ec805f01dc00b40259b1a32fc1dc8d92803f016406781590051006e06e80198122022a009c10300ba06ea002c0010142004c002804502520982002c0b70026028400080a30032006c2c28005114a0342002c0010142004c00c80a30036074400281d30abe007c0b781790111001600280b8803f004c2af80a1003214dc00080a30036074400f858303a6161429d84b1005e05f40128029016a05ac042402f83d600960a88224803f0004233846103d604da00dc0b70002098400f801b0a76157c012401b836a006a012c0e50c3e051a00fc55f0002161c0958035021a07140da813b0192013200cc0130142157c00080a3003e27dc130802f004a08940bc816d02d60064230803d03e200da00cc4b10032037c02f40258002004c050801f04c2157c051802508ca018c0be804100b2026a020c0010026028413089f70abe0d5c0278dfb006a0102031c0010026028413089f70abe10341cf8e27006a091c020c13d034a03fa012c0f3004a026416e8310805f157c01782cd0cc60994079402f8abe02e4112816d061203cc04c80a51609007e0a380b70abe000405181a901e6004c30f81c5015637ec01a813d005e007c28b80a8805f12ac33180950029007e05b8013038a157c6fd8035027a187c0558001014606a4079846500c60b2400f80a8802702842af80010146004c0178d5f1bf600d40d68199017e03ec0d480f3028a0c3c0d484611c522a4428b80050126053c05c82c30c5e086402080a8828b052c3158623023a11d41128eb5017103ee000830d085502fe009855f005e37ec23080351abe0284000853b0afa062c56b842b017e285c07d813b0d72405c0aa8507028a0892017c171038a00ba0b8c55f02e207142cd417182ea0294000810d0142157c2be818b085608ec07d40138142157c00080130096011409481550856185c07d41698316051a026c1690099013e027804c82ab000411d817c829b2f5401441298096034200fc129003d02de05b80a0826f0e7c0be40b7815e06dc0d98001016e098207bc153018d02de00080af036605c40c681b7016e294406840b791b602dc12c8c2f174e07bc59440d1846e05f205bc1e11ce102be00080f7016e051c30c8045015e034479d40f7800202dc025817c81a3003c05bc55f0299014602c80ec80030004375404d9d92051a016c1b9028d00060d7802d034e064c2b38051006a3cac09b800102a601ec0ea402d8002064c79581af0ace014401a802d034e004400b811502fe022c0ce805d01a100060d781931e56159c0288035027a00b405b800102ea06dc00880170142069c5ea8211022a05540bf80c10052022c124819d016a03da000c0b703263cac0d781370ace014401a813d005a001400082dd1ce202840088017022a05fc060808b11da09240ce81c700ba34fc24c813b009a005205bc2a503263cac0d78eb509c2051c0d7815303263cac09b856700a200d409e80050002069c16e81730312075400c80b7039204a20d7c0c700a201f40d380d5019e07fa085c5b702150486090809282f3040c26381ca82672cb400141218602000a010c02100262c6c04c407b82a6040c03d8c4302e604cc090407b81c2020403d8b1b094e00a40fe810881af024447d40d197aa035c0688028829b101c01a4117929e071c4be410d881a05f207bc0f70045042e11e8426818b07340a340778606000a032c03903723d5202bc1c100360052005ca4d0021000e4c8800b132222d402b800280b706bc0864057833a053200cc05b0962015c0d2400b83360532001c14d018a25c416e81dd128605344ad801101420924001898f0c760064005864f039d) (ReplayFast.packedGroup 6 0x13e400c800b0206003404186811dbe0e84241848d082a06ec0e08fc5160a0bc402081008017001c000800901d2063c0c9800101de2ad40154001800e031c0c980070002050c0058015049a070c090802100260b744be40138142001c000801500d60042000c19300160054010800d13ce0cc44e08007002610bc4e680390036007c4be800100ae005c59c80a10fea1dc4097824e8003064c010801f12fa006400d89c1000e004c21789cd0072002c045851510620054126821b001a026c0b480a101e6064408b846511f6054c25880cb0002008c05c40018326008441889c1000e004c21789cd0072002c045809b02d203cc00d84650a2a006400f819111f6054c258862b001a032c0dd8001028a3e2408e4023814200442c480670b6a07cc54a8727020e1f4c741401f8326006400d80211382001c009842f139a00e4005808b0a2a20c40ab801f013605a40a5887701e5007e0c9800b004227040038013085e273400d8019002200e400a800d13ce0cc402b80171702021a00dc021000e040c05140138326008400989cd0072002c0458007001214644188015049a086c0068d91185602a4063810302a6015c258809b02d2052c05081d7022e34e2009c193002a008400689e70662270400980068017064c00a8021001a279c19889c1000e10a4005802d139a004e2f1868b091a006a005c011004200344f384c10016275c0998193002a008400689e7066227043f787a3016e00642638f510c62234454a80171702024a005c0130326008400689e7138200541988079070e13f42148833105e001c1268b2d00e2002c26a867f0cfa178400f84b507fe1e5a00fc0b70c7218ec294876506160832009c1930042270400387ef0efa004a00ac0150042253a00ac007004200340d0812f002a02a40188006802b064c00480c702a6038458d803f008e014c0b980e90226040a009c3c3014100360c98013001e000c00c8153002a001c00f83590122016c540878d1c6e005c02f800d00a22c6c18180f8803f068400f4021833a001a00fc015000e067400a80130006005c181897d02b6253a00cc0c7000d005600380c70326006402780cd002200ac25e80ef000e004c0b28ff10f4a1d2427c850d0452145c0018103002a023c0168039008a019408584e707d60284738809d024e19345ee82f48033013c0668011000e004c0348228802b064c02780cd002200ac25e80ef000e004c0b28ff10cb61e943c38749031e3b7c247809d011e0afa009c0070012001c00a80f7002500560c9835b000e008402684f10d9a1984332809480270d6c0c4400f8012001e0c980190026001c00780150102004400b811501e213ec47a807d097a019c02e8055086e02843d4858b0efa39f450140158326003c0038013003200540c081a1002e01f40a0805d023e028400882490b16045407888e9086e0224039401580320684017400f8032000c05f80150326004c007878d000e006402e80db0302028453a8249033e00440828949129e25040f381a1023e088a007c1930006004c06e80070a2e006404080170606003c35c80490132042402c80cf030a010c2b08fdd0052119c2798509002a017427480b1098e00d405e40158026003c1ac8224801f064c0038b05000e02640078043003d003e0be85af013e036c10440078006001c0f180230026006400a8081001e012200ac013000e005404d8169004a02840558018804b06a403081db048606fc08d8f46802b00640d0801700ee001c01d800100dd001e0038025009600cc1098063002900ce0c980328097064c0128007009600ce0578559006600d2025c01906e2012c0094025800e004c00c802506e201d4025c04b1b1901d60c980af0066157c01a40258032009410f81a3030602bc1dd80c2804b0064003801102c2085c05780158092008a003c385000e00541c2801300320dc4012804b810200ba00ac0190b1200540258371197e0edc04280c280970e1400340158032004c0408063002e008c03b80488027004c00a80d6806702ec01140158326004c41889c113ce006406e80cf01b603544e6894f07da0cc42f1800b0fde1fc4381878b0e6a106c20f852f0852123c2418033017600a40ac819301aa033c00988310052061c00c89e701b6253c19880dd139a178c00587ef0e061fc439a89c10f1614bc1f6841b0852107c247848300662c141d0874d0fda16440258015026a04e44eb84fd08de0e14008803b0b12292a00ac1930032004c06d89e7129e0cc406e89cd0bc6002c3f7874d13821fc43c5852f07da107c1d0848f030e035406788310052119c3818735083610a42418033030a2c1403a801501ea040c09f40158326146409e80ad037600542bc855908ea3f7407f811080eb3b3412e81b1058225f2025c4670a32279c09181d5026a3b34092825d13ae06c409e82d312f900ce06e89cd13ce036c4a785e30662035406788310046019c02e807f1182028400f8029049208c40b381f5024604d4075401b94aa002a009c1930026006c4de89c9104a006402580cf01b603544a483310bc6002c3f887f30f161eb40718153006601d405881d50862195203ac19302a604647fc81e300ba07540118047005204b405c40338326054c4128019000601d405889bf05ba0044019809280eb075453f80108097064c00980b28037)) (q (ReplayFast.packedGroup 3 0x3f40c9800d0002020c008818f0bc603bc003868b004e00aa002c19300020234007816302be00440048005000e00ac0898037003205dc03d810302e617ec049812300d900460088193001a000404186590012001401680ef005601543d487a31dae0282004c19300020594003400583260004077802b09f20014114800d003a020a002c001000e001401e818e800b001c0048193000203bc00287f10fe61e2c3d6802b18de002e2418ede800b0064000800d00161e9400985df0009004e0c9808301de2814340800280170004015800d0106023434b80030bf63b3c0bb80cc800b1e9c002800303261e1c00080ef0056) (ReplayFast.packedGroup 1 0x3260004077800d010600440c78005019a197c004802b09f2000c76783390fe23f143c5800a800b000400680050452))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26710 : (runProg 6 (evenMask 217) (s26710,get4 s26710 0) p26710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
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
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s26710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4122 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1072,(R (R Z5205 u84 84) u124 124),Z1072,Z1072⟩,⟨Z1965,Z6422,Z1965,Z1965⟩,Z2835⟩,⟨⟨Z182,(R (R Z4751 u14 14) u78 78),Z182,Z182⟩,⟨Z1316,(R (R Z5392 u84 84) u112 112),Z1316,Z1316⟩,⟨Z2206,Z6648,Z2206,Z2206⟩,(R u45 Z3121 45)⟩,⟨⟨Z369,(R (R Z5071 u14 14) u78 78),Z369,Z369⟩,⟨Z1520,(R Z5792 u56 56),Z1520,Z1520⟩,⟨(R u45 Z2337 45),(R Z7410 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3418⟩,⟨⟨(R Z750 u7 7),(R (R (R Z5135 u14 14) u78 78) u124 124),(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6184,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7654 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4154 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1152,Z5241,Z1152,Z1152⟩,⟨(R u71 Z2032 71),(R Z6461 u88 88),(R u71 Z2032 71),(R u71 Z2032 71)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4767 u14 14) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1346 92),(R Z5435 u22 22),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2233 107),Z6779,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u118 Z3201 118)⟩,⟨⟨Z455,(R (R (R Z5087 u14 14) u78 78) u84 84),Z455,Z455⟩,⟨Z1573,Z5974,Z1573,Z1573⟩,⟨(R u49 Z2492 49),(R Z7467 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5151 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,Z6294,Z1784,Z1784⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z7711 u64 64),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4184 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1192,(R Z5267 u93 93),Z1192,Z1192⟩,⟨(R Z2075 u56 56),Z6502,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z2978⟩,⟨⟨Z292,(R (R (R Z4916 u14 14) u78 78) u112 112),Z292,Z292⟩,⟨(R u92 Z1387 92),(R (R Z5485 u22 22) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2250 43),Z6848,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3252⟩,⟨⟨Z509,(R (R Z5103 u14 14) u78 78),Z509,Z509⟩,⟨Z1589,Z6020,Z1589,Z1589⟩,⟨(R u113 Z2518 113),Z7513,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3557⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1862,Z6340,Z1862,Z1862⟩,⟨(R u118 Z2769 118),Z7794,(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4410 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1275,(R Z5328 u84 84),Z1275,Z1275⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6584,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u71 Z340 71),(R (R Z5048 u112 112) u124 124),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨(R u92 Z1451 92),(R Z5587 u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2317 109),Z7206,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u107 Z558 107),(R (R Z5119 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1621 u93 93),Z6070,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7569 u88 88),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3602⟩,⟨⟨Z992,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),Z992,Z992⟩,⟨Z1885,Z6380,Z1885,Z1885⟩,Z2805,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1094 u93 93),(R (R Z5219 u22 22) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1982,Z6430,Z1982,Z1982⟩,Z2839⟩,⟨⟨(R Z191 u84 84),(R (R Z4755 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1326,(R (R (R Z5408 u56 56) u84 84) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R Z6672 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z373 16),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1540 u14 14) u22 22),(R Z5818 u112 112),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7428 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3463⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5139 u14 14) u78 78) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,Z6198,Z1754,Z1754⟩,⟨Z2628,(R (R Z7666 u64 64) u88 88),Z2628,Z2628⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4162 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1159,Z5245,Z1159,Z1159⟩,⟨Z2049,(R Z6468 u88 88),Z2049,Z2049⟩,(R u113 Z2930 113)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z4904 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1350,(R (R Z5440 u22 22) u124 124),Z1350,Z1350⟩,⟨(R u107 Z2237 107),(R Z6792 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3211⟩,⟨⟨(R Z484 u14 14),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1577,(R Z5982 u88 88),Z1577,Z1577⟩,⟨(R u49 Z2505 49),(R Z7488 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5155 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z6304 u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7770,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4210 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1206,(R Z5289 u124 124),Z1206,Z1206⟩,⟨Z2085,Z6514,Z2085,Z2085⟩,Z2991⟩,⟨⟨(R Z297 u78 78),(R (R Z4920 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1391 92),(R (R Z5507 u22 22) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2277 107),(R Z6855 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3261⟩,⟨⟨(R u43 Z519 43),(R (R Z5107 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1603,(R Z6028 u64 64),Z1603,Z1603⟩,⟨(R u49 Z2524 49),Z7531,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572⟩,⟨⟨Z957,(R (R Z5171 u14 14) u78 78),Z957,Z957⟩,⟨Z1867,Z6350,Z1867,Z1867⟩,⟨(R u118 Z2774 118),(R Z7811 u64 64),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3854⟩⟩,⟨⟨⟨Z158,Z4442,Z158,Z158⟩,⟨Z1283,(R Z5343 u84 84),Z1283,Z1283⟩,⟨Z2155,(R Z6598 u64 64),Z2155,Z2155⟩,(R u107 Z3045 107)⟩,⟨⟨(R u71 Z346 71),(R (R Z5059 u14 14) u78 78),(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R Z5638 u112 112),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u109 Z2323 109),Z7246,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3326⟩,⟨⟨(R u92 Z594 92),(R (R (R Z5123 u14 14) u56 56) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1625,Z6080,Z1625,Z1625⟩,⟨Z2575,Z7597,Z2575,Z2575⟩,Z3614⟩,⟨⟨Z999,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u124 124),Z999,Z999⟩,⟨Z1889,Z6392,Z1889,Z1889⟩,(R Z2811 u56 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4138 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u118 Z1131 118),(R Z5230 u112 112),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1991,Z6442,Z1991,Z1991⟩,Z2871⟩,⟨⟨(R u1 Z200 1),(R (R Z4759 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1335 92),(R Z5418 u22 22),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2224 43),(R Z6688 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z392,(R (R (R Z5079 u14 14) u78 78) u84 84),Z392,Z392⟩,⟨Z1558,(R (R Z5854 u112 112) u124 124),Z1558,Z1558⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7436,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1771,Z6208,Z1771,Z1771⟩,⟨(R Z2653 u56 56),(R (R Z7677 u64 64) u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1172 u7 7),(R Z5254 u56 56),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2054,(R Z6476 u88 88),Z2054,Z2054⟩,Z2946⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4908 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1360,(R (R Z5457 u22 22) u93 93),Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z6801,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z495,(R (R (R Z5095 u14 14) u22 22) u78 78),Z495,Z495⟩,⟨Z1581,Z5996,Z1581,Z1581⟩,⟨(R u113 Z2509 113),(R Z7500 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3524⟩,⟨⟨(R Z904 u22 22),(R (R Z5159 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1837,Z6318,Z1837,Z1837⟩,⟨(R u113 Z2718 113),(R Z7775 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4318 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1222 u22 22),(R Z5300 u124 124),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2094,(R Z6532 u64 64),Z2094,Z2094⟩,(R Z2996 u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z4961 u22 22) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1395 92),(R (R Z5539 u93 93) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2306 45),(R Z6991 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3294⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5111 u14 14) u56 56) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1607,Z6048,Z1607,Z1607⟩,⟨(R u49 Z2531 49),Z7541,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3579⟩,⟨⟨Z980,(R (R (R Z5175 u14 14) u78 78) u124 124),Z980,Z980⟩,⟨Z1876,Z6360,Z1876,Z1876⟩,⟨(R u118 Z2778 118),(R Z7842 u64 64),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3861⟩⟩,⟨⟨⟨Z164,(R Z4502 u124 124),Z164,Z164⟩,⟨Z1304,(R (R Z5358 u84 84) u112 112),Z1304,Z1304⟩,⟨Z2178,Z6610,Z2178,Z2178⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u71 Z351 71),(R (R Z5063 u14 14) u78 78),(R u71 Z351 71),(R u71 Z351 71)⟩,⟨Z1469,(R (R Z5658 u93 93) u112 112),Z1469,Z1469⟩,⟨(R u109 Z2327 109),(R Z7264 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3357⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5127 u14 14) u78 78) u93 93),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u16 Z1639 16),Z6092,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2579 49),Z7607,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3619⟩,⟨⟨Z1008,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1008,Z1008⟩,⟨(R u109 Z1918 109),(R Z6400 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2819,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4146 u14 14) u78 78) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u88 88),Z5234,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2018 u7 7),(R Z6450 u88 88),(R Z2018 u7 7),(R Z2018 u7 7)⟩,(R u118 Z2878 118)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1342,(R (R Z5428 u22 22) u124 124),Z1342,Z1342⟩,⟨(R u107 Z2228 107),(R Z6710 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5962,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7455,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩,⟨⟨(R u16 Z795 16),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1778,Z6222,Z1778,Z1778⟩,⟨(R Z2675 u124 124),Z7700,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4176 u14 14) u56 56) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1187,(R Z5258 u93 93),Z1187,Z1187⟩,⟨Z2062,(R (R Z6489 u64 64) u88 88),Z2062,Z2062⟩,Z2960⟩,⟨⟨Z283,(R (R Z4912 u14 14) u78 78),Z283,Z283⟩,⟨(R Z1381 u28 28),(R (R Z5476 u22 22) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2246 43),(R Z6821 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3241⟩,⟨⟨Z505,(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),Z505,Z505⟩,⟨Z1585,Z6008,Z1585,Z1585⟩,⟨(R u113 Z2513 113),(R Z7506 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩,⟨⟨Z926,(R (R Z5163 u14 14) u78 78),Z926,Z926⟩,⟨Z1853,Z6328,Z1853,Z1853⟩,⟨(R u118 Z2762 118),Z7782,(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3795⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4350 u22 22) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1226 u56 56),(R Z5305 u112 112),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨(R Z2100 u112 112),Z6576,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u71 Z333 71),Z4977,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R u109 Z2313 109),Z7193,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R Z5115 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1617,(R Z6056 u88 88),Z1617,Z1617⟩,⟨(R u113 Z2551 113),Z7555,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3595⟩,⟨⟨(R Z985 u84 84),(R (R (R Z5179 u14 14) u56 56) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1880,Z6374,Z1880,Z1880⟩,(R u118 Z2782 118),Z3866⟩⟩,⟨⟨⟨Z172,(R Z4546 u93 93),Z172,Z172⟩,⟨Z1312,(R (R Z5372 u84 84) u93 93),Z1312,Z1312⟩,⟨Z2202,Z6624,Z2202,Z2202⟩,(R u45 Z3108 45)⟩,⟨⟨Z365,(R (R Z5067 u14 14) u78 78),Z365,Z365⟩,⟨Z1477,(R Z5701 u112 112),Z1477,Z1477⟩,⟨(R u45 Z2331 45),Z7402,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3376⟩,⟨⟨(R u109 Z657 109),(R (R Z5131 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u92 Z1664 92),(R Z6100 u64 64),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2603 113),(R Z7635 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3641⟩,⟨⟨(R Z1064 u22 22),(R (R Z5197 u84 84) u93 93),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,Z2828,(R (R Z3980 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4124 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1090 u93 93),(R Z5206 u84 84),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨(R Z1967 u54 54),Z6424,(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2836⟩,⟨⟨Z185,(R (R (R Z4752 u14 14) u78 78) u84 84),Z185,Z185⟩,⟨Z1317,(R (R Z5398 u84 84) u112 112),Z1317,Z1317⟩,⟨(R u43 Z2212 43),(R Z6652 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z370 16),(R (R Z5072 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1523,(R Z5797 u112 112),Z1523,Z1523⟩,⟨(R u109 Z2360 109),(R Z7422 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3434⟩,⟨⟨(R u71 Z761 71),(R (R Z5136 u14 14) u78 78),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6186 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7655 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4156 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1153,(R Z5242 u112 112),Z1153,Z1153⟩,⟨(R u71 Z2035 71),(R Z6462 u88 88),(R u71 Z2035 71),(R u71 Z2035 71)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z237 65),(R Z4879 u56 56),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1347 92),(R Z5437 u22 22),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2234 107),(R Z6781 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u118 Z3202 118)⟩,⟨⟨Z459,(R (R (R Z5088 u14 14) u22 22) u78 78),Z459,Z459⟩,⟨Z1574,Z5976,Z1574,Z1574⟩,⟨(R u49 Z2493 49),Z7474,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3503⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z6296,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2680 u84 84) u124 124),Z7721,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4186 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1193 71),Z5276,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2076,Z6504,Z2076,Z2076⟩,Z2979⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4917 u14 14) u56 56) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1388 92),(R (R Z5490 u22 22) u56 56),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2252 43),Z6849,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3255⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1590,Z6022,Z1590,Z1590⟩,⟨(R u113 Z2519 113),Z7514,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3559⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5168 u14 14) u56 56) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1863,Z6342,Z1863,Z1863⟩,⟨(R u118 Z2770 118),(R Z7795 u64 64),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4422,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1276,(R (R Z5329 u84 84) u93 93),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6590,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u71 Z341 71),(R Z5053 u56 56),(R u71 Z341 71),(R u71 Z341 71)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R Z5593 u112 112),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u109 Z2320 109),(R Z7226 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3322⟩,⟨⟨Z565,(R (R Z5120 u14 14) u78 78),Z565,Z565⟩,⟨(R Z1622 u93 93),Z6072,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2556 113),(R (R Z7577 u64 64) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3603⟩,⟨⟨Z993,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z993,Z993⟩,⟨Z1886,Z6382,Z1886,Z1886⟩,Z2807,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,Z5223,Z1127,Z1127⟩,⟨(R u118 Z1985 118),Z6432,(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R u118 Z2867 118)⟩,⟨⟨(R Z192 u84 84),(R (R Z4756 u14 14) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1327,(R (R Z5410 u84 84) u112 112),Z1327,Z1327⟩,⟨(R u43 Z2219 43),Z6678,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u71 Z380 71),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R (R Z1544 u14 14) u22 22),(R Z5819 u56 56),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨Z2382,(R Z7429 u88 88),Z2382,Z2382⟩,Z3464⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5140 u14 14) u78 78) u93 93),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1755,Z6202,Z1755,Z1755⟩,⟨Z2648,(R Z7668 u88 88),Z2648,Z2648⟩,Z3684⟩⟩,⟨⟨⟨Z35,(R (R Z4164 u14 14) u78 78),Z35,Z35⟩,⟨Z1161,(R Z5247 u93 93),Z1161,Z1161⟩,⟨Z2050,(R Z6470 u88 88),Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4905 u14 14) u78 78) u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1352,(R Z5442 u22 22),Z1352,Z1352⟩,⟨(R u107 Z2238 107),(R Z6794 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3229⟩,⟨⟨(R Z485 u14 14),(R (R (R Z5092 u14 14) u22 22) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1578,(R Z5984 u88 88),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z7490,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5156 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z6306,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7771,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1207,Z5290,Z1207,Z1207⟩,⟨Z2087,Z6522,Z2087,Z2087⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z298 u78 78),(R (R Z4955 u22 22) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1392 92),(R Z5521 u93 93),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2299 45),(R Z6862 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3262⟩,⟨⟨(R u43 Z521 43),(R (R Z5108 u14 14) u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1604,Z6034,Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z7533,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3574⟩,⟨⟨Z958,(R (R Z5172 u14 14) u78 78),Z958,Z958⟩,⟨Z1873,Z6352,Z1873,Z1873⟩,⟨(R u118 Z2775 118),(R Z7816 u64 64),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3858⟩⟩,⟨⟨⟨Z160,(R Z4458 u124 124),Z160,Z160⟩,⟨Z1296,(R Z5346 u84 84),Z1296,Z1296⟩,⟨Z2175,(R Z6600 u64 64),Z2175,Z2175⟩,(R Z3047 u124 124)⟩,⟨⟨(R u71 Z348 71),(R (R Z5060 u14 14) u78 78),(R u71 Z348 71),(R u71 Z348 71)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R Z5644 u112 112) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u109 Z2324 109),(R Z7247 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R u92 Z599 92),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1627,Z6082,Z1627,Z1627⟩,⟨(R u49 Z2576 49),Z7599,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3615⟩,⟨⟨Z1001,(R (R (R Z5188 u14 14) u56 56) u78 78),Z1001,Z1001⟩,⟨Z1890,Z6394,Z1890,Z1890⟩,Z2815,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4140 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u118 Z1139 118),(R Z5231 u56 56),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1996,Z6444,Z1996,Z1996⟩,Z2872⟩,⟨⟨(R u1 Z211 1),(R (R Z4760 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1336 92),(R Z5419 u22 22),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2225 43),Z6702,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5080 u14 14) u78 78) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1560,(R (R (R Z5863 u56 56) u112 112) u124 124),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7442,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3489⟩,⟨⟨(R u16 Z786 16),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1772,Z6210,Z1772,Z1772⟩,⟨(R Z2654 u56 56),(R (R Z7681 u64 64) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1173 u7 7),(R Z5255 u124 124),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2056,(R Z6484 u88 88),Z2056,Z2056⟩,Z2949⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4909 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1371,(R (R Z5458 u22 22) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z6804,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z499,(R (R (R Z5096 u14 14) u22 22) u78 78),Z499,Z499⟩,⟨Z1582,Z5998,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R Z7501 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3525⟩,⟨⟨(R Z905 u22 22),(R (R (R Z5160 u14 14) u78 78) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1838,Z6320,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z7776,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3769⟩⟩,⟨⟨⟨Z87,(R Z4322 u22 22),Z87,Z87⟩,⟨(R (R Z1223 u22 22) u56 56),Z5301,(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R Z2096 u112 112),Z6570,(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2997⟩,⟨⟨(R u71 Z330 71),(R (R Z4963 u22 22) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1398,(R Z5540 u93 93),Z1398,Z1398⟩,⟨(R u45 Z2308 45),Z7003,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3299⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5112 u14 14) u78 78) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1608,Z6050,Z1608,Z1608⟩,⟨(R u49 Z2532 49),Z7543,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3589⟩,⟨⟨Z981,(R (R Z5176 u14 14) u78 78),Z981,Z981⟩,⟨Z1877,Z6366,Z1877,Z1877⟩,⟨(R u118 Z2779 118),(R Z7848 u64 64),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3862⟩⟩,⟨⟨⟨Z165,(R Z4522 u93 93),Z165,Z165⟩,⟨(R Z1305 u93 93),(R Z5362 u84 84),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2195,Z6612,Z2195,Z2195⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u71 Z352 71),(R (R Z5064 u14 14) u78 78),(R u71 Z352 71),(R u71 Z352 71)⟩,⟨Z1471,(R Z5662 u93 93),Z1471,Z1471⟩,⟨(R u109 Z2328 109),(R Z7271 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3372⟩,⟨⟨(R Z613 u80 80),(R (R Z5128 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1647 u28 28) u64 64),Z6094,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2587 49),(R Z7611 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3620⟩,⟨⟨(R Z1014 u28 28),(R (R Z5192 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u109 Z1925 109),(R Z6402 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2821,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1148,Z5235,Z1148,Z1148⟩,⟨(R Z2020 u7 7),(R Z6452 u88 88),(R Z2020 u7 7),(R Z2020 u7 7)⟩,(R u118 Z2880 118)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4764 u14 14) u56 56) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R Z5431 u22 22),Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R Z6712 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u118 Z3193 118)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5964,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2456 u64 64),Z7456,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3496⟩,⟨⟨(R u16 Z796 16),(R (R Z5148 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1780,Z6226,Z1780,Z1780⟩,⟨(R (R Z2676 u84 84) u124 124),Z7703,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1188 71),(R Z5260 u93 93),(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2064,(R (R Z6492 u64 64) u88 88),Z2064,Z2064⟩,Z2962⟩,⟨⟨Z285,(R (R Z4913 u14 14) u78 78),Z285,Z285⟩,⟨(R Z1382 u28 28),(R (R Z5477 u22 22) u56 56),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2247 43),(R Z6823 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3244⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5100 u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1586,Z6010,Z1586,Z1586⟩,⟨(R u113 Z2514 113),(R Z7507 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3547⟩,⟨⟨Z927,(R (R Z5164 u14 14) u78 78),Z927,Z927⟩,⟨Z1856,Z6330,Z1856,Z1856⟩,⟨(R u118 Z2763 118),Z7784,(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4358 u22 22) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5307 u56 56) u124 124),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z2101 u112 112),Z6578,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u71 Z334 71),(R Z4991 u93 93),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u92 Z1440 92),(R (R Z5577 u56 56) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2314 109),Z7197,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1618,Z6058,Z1618,Z1618⟩,⟨(R u113 Z2552 113),(R Z7556 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3596⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1882,Z6376,Z1882,Z1882⟩,(R u118 Z2783 118),Z3868⟩⟩,⟨⟨⟨Z176,(R Z4638 u124 124),Z176,Z176⟩,⟨Z1313,(R (R Z5378 u56 56) u84 84),Z1313,Z1313⟩,⟨Z2203,(R Z6626 u64 64),Z2203,Z2203⟩,(R u45 Z3115 45)⟩,⟨⟨Z366,(R (R (R Z5068 u14 14) u78 78) u112 112),Z366,Z366⟩,⟨Z1489,(R Z5716 u93 93),Z1489,Z1489⟩,⟨(R u45 Z2332 45),Z7405,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3378⟩,⟨⟨(R u109 Z659 109),(R (R Z5132 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1675 u80 80) u88 88),Z6174,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),(R (R Z7642 u64 64) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3653⟩,⟨⟨(R Z1065 u22 22),(R Z5198 u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1944,Z6416,Z1944,Z1944⟩,Z2831,(R Z3990 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1091,(R Z5207 u84 84),Z1091,Z1091⟩,⟨(R u118 Z1979 118),Z6426,(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z2837⟩,⟨⟨(R Z188 u84 84),(R (R (R Z4753 u14 14) u22 22) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1324,(R (R Z5399 u56 56) u84 84),Z1324,Z1324⟩,⟨(R u43 Z2213 43),Z6654,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u16 Z371 16),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1526,(R Z5798 u56 56),Z1526,Z1526⟩,⟨(R u109 Z2361 109),(R Z7425 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3460⟩,⟨⟨(R u71 Z764 71),(R (R Z5137 u14 14) u78 78),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1731,(R Z6188 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2617 113),(R Z7658 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4158 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1155,(R Z5243 u56 56),Z1155,Z1155⟩,⟨(R u71 Z2038 71),(R Z6464 u88 88),(R u71 Z2038 71),(R u71 Z2038 71)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u65 Z239 65),(R Z4885 u56 56),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1348 92),(R (R Z5438 u22 22) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2235 107),Z6784,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u118 Z3204 118)⟩,⟨⟨Z475,(R (R (R Z5089 u14 14) u22 22) u78 78),Z475,Z475⟩,⟨Z1575,Z5978,Z1575,Z1575⟩,⟨(R u49 Z2495 49),(R Z7478 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5153 u14 14) u56 56) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z6298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2681,(R Z7722 u64 64),Z2681,Z2681⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4188 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1194 71),(R Z5281 u56 56),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2081,Z6508,Z2081,Z2081⟩,Z2989⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4918 u14 14) u78 78) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1389 92),(R (R (R Z5500 u22 22) u112 112) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2270 107),Z6850,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3258⟩,⟨⟨(R Z511 u78 78),(R (R Z5105 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1591,Z6024,Z1591,Z1591⟩,⟨(R u113 Z2521 113),Z7516,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3560⟩,⟨⟨Z934,(R (R (R Z5169 u14 14) u78 78) u124 124),Z934,Z934⟩,⟨Z1864,(R Z6346 u64 64),Z1864,Z1864⟩,⟨(R u118 Z2771 118),(R Z7796 u64 64),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4426 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1278,(R (R Z5336 u56 56) u84 84),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6592,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u71 Z343 71),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5597,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z7237 u64 64) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3324⟩,⟨⟨(R u16 Z576 16),(R (R Z5121 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1623,Z6074,Z1623,Z1623⟩,⟨(R u113 Z2557 113),Z7580,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3604⟩,⟨⟨Z995,(R (R (R Z5185 u14 14) u78 78) u112 112),Z995,Z995⟩,⟨Z1887,Z6384,Z1887,Z1887⟩,(R Z2809 u56 56),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4134 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u118 Z1128 118),(R Z5224 u93 93),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1988 118),Z6438,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u118 Z2868 118)⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4757 u14 14) u78 78) u93 93),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1333 u28 28),(R (R (R Z5412 u56 56) u84 84) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2222 43),Z6682,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3158⟩,⟨⟨(R u71 Z383 71),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z5828 u56 56) u112 112),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7433 u64 64) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3465⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1756,Z6204,Z1756,Z1756⟩,⟨(R Z2649 u56 56),(R (R Z7672 u64 64) u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4168 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1163,Z5248,Z1163,Z1163⟩,⟨Z2051,(R Z6472 u88 88),Z2051,Z2051⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z270 u22 22),(R (R (R Z4906 u14 14) u22 22) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1353,(R (R Z5451 u22 22) u124 124),Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z6797,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z488,(R (R (R Z5093 u14 14) u22 22) u78 78),Z488,Z488⟩,⟨Z1579,Z5988,Z1579,Z1579⟩,⟨(R u113 Z2507 113),Z7493,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5157 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z6314,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7773,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1209,(R Z5295 u124 124),Z1209,Z1209⟩,⟨Z2088,Z6526,Z2088,Z2088⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z299 u78 78),(R Z4957 u22 22),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1393 92),Z5531,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2300 45),(R Z6973 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3263⟩,⟨⟨(R u43 Z522 43),(R (R Z5109 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1605,Z6036,Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z7537,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3575⟩,⟨⟨Z959,(R (R (R Z5173 u14 14) u78 78) u112 112),Z959,Z959⟩,⟨Z1874,(R Z6356 u88 88),Z1874,Z1874⟩,⟨(R u118 Z2776 118),(R Z7817 u64 64),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3859⟩⟩,⟨⟨⟨Z161,(R Z4460 u124 124),Z161,Z161⟩,⟨(R Z1301 u93 93),(R (R Z5347 u84 84) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2176,Z6604,Z2176,Z2176⟩,(R Z3073 u64 64)⟩,⟨⟨(R u71 Z349 71),(R (R Z5061 u14 14) u78 78),(R u71 Z349 71),(R u71 Z349 71)⟩,⟨Z1467,(R Z5645 u112 112),Z1467,Z1467⟩,⟨(R u109 Z2325 109),Z7260,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3352⟩,⟨⟨(R u92 Z605 92),(R (R Z5125 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u16 Z1628 16),Z6084,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2577 49),Z7600,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3616⟩,⟨⟨Z1002,(R (R (R Z5189 u14 14) u56 56) u78 78),Z1002,Z1002⟩,⟨(R u45 Z1892 45),(R Z6397 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2816,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4142 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1140 118),(R Z5232 u124 124),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2008,(R Z6446 u64 64),Z2008,Z2008⟩,Z2874⟩,⟨⟨(R u1 Z213 1),(R (R Z4761 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1337 92),(R (R Z5420 u22 22) u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2226 107),(R Z6706 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1563,Z5903,Z1563,Z1563⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7443 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3491⟩,⟨⟨(R u16 Z787 16),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1774,Z6214,Z1774,Z1774⟩,⟨Z2660,(R (R Z7687 u64 64) u88 88),Z2660,Z2660⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1185,Z5256,Z1185,Z1185⟩,⟨Z2058,(R Z6486 u88 88),Z2058,Z2058⟩,Z2958⟩,⟨⟨Z276,(R (R (R Z4910 u14 14) u78 78) u93 93),Z276,Z276⟩,⟨Z1372,(R (R Z5463 u22 22) u93 93),Z1372,Z1372⟩,⟨(R u43 Z2244 43),(R Z6805 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3238⟩,⟨⟨Z500,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z500,Z500⟩,⟨Z1583,Z6000,Z1583,Z1583⟩,⟨(R u113 Z2511 113),(R Z7503 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3540⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5161 u14 14) u56 56) u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1849,Z6322,Z1849,Z1849⟩,⟨(R u113 Z2720 113),Z7777,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩⟩,⟨⟨⟨Z88,(R (R Z4326 u22 22) u93 93),Z88,Z88⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5303 u56 56) u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R Z2097 u112 112),Z6572,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u71 Z331 71),(R Z4968 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1399,(R Z5541 u93 93),Z1399,Z1399⟩,⟨(R u45 Z2309 45),(R Z7008 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3305⟩,⟨⟨(R u107 Z547 107),(R (R Z5113 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1615,Z6052,Z1615,Z1615⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7545 u64 64),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3591⟩,⟨⟨(R Z983 u84 84),(R (R Z5177 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1878,Z6368,Z1878,Z1878⟩,(R u118 Z2780 118),Z3863⟩⟩,⟨⟨⟨Z166,(R Z4526 u93 93),Z166,Z166⟩,⟨(R Z1306 u93 93),(R (R Z5363 u84 84) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2199,Z6620,Z2199,Z2199⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z353,(R (R Z5065 u14 14) u78 78),Z353,Z353⟩,⟨Z1472,Z5671,Z1472,Z1472⟩,⟨Z2329,(R Z7292 u64 64),Z2329,Z2329⟩,Z3373⟩,⟨⟨Z618,(R (R Z5129 u14 14) u78 78),Z618,Z618⟩,⟨(R u92 Z1652 92),Z6096,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2588 49),(R Z7632 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3635⟩,⟨⟨Z1042,(R Z5194 u84 84),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6404 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2822,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4150 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1149,Z5239,Z1149,Z1149⟩,⟨(R Z2021 u7 7),(R Z6458 u88 88),(R Z2021 u7 7),(R Z2021 u7 7)⟩,Z2883⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1344 92),(R (R Z5432 u22 22) u93 93),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2230 107),(R Z6719 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u118 Z3195 118)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5970,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2490 49),Z7459,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3498⟩,⟨⟨(R u16 Z797 16),(R (R Z5149 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1781,(R Z6230 u64 64),Z1781,Z1781⟩,⟨(R Z2677 u84 84),(R Z7704 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1190 71),(R Z5261 u93 93),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2067,Z6498,Z2067,Z2067⟩,Z2965⟩,⟨⟨Z286,(R (R Z4914 u14 14) u78 78),Z286,Z286⟩,⟨(R Z1383 u28 28),(R (R Z5478 u22 22) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2248 43),(R Z6824 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3246⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5101 u14 14) u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1587,Z6012,Z1587,Z1587⟩,⟨(R u113 Z2515 113),(R Z7510 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3550⟩,⟨⟨(R Z930 u84 84),(R (R Z5165 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1858,Z6332,Z1858,Z1858⟩,⟨(R u118 Z2764 118),(R Z7786 u64 64),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4370,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5308 u56 56),Z1254,Z1254⟩,⟨Z2102,Z6580,Z2102,Z2102⟩,(R u43 Z3011 43)⟩,⟨⟨(R u71 Z335 71),(R Z5042 u112 112),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨(R u92 Z1442 92),(R Z5579 u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2315 109),Z7200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3314 u112 112)⟩,⟨⟨(R u107 Z556 107),(R (R Z5117 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1619 u93 93),Z6066,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7560 u64 64),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3598⟩,⟨⟨Z988,(R (R Z5181 u14 14) u78 78),Z988,Z988⟩,⟨Z1883,Z6377,Z1883,Z1883⟩,(R u118 Z2785 118),Z3873⟩⟩,⟨⟨⟨Z178,(R Z4662 u124 124),Z178,Z178⟩,⟨Z1314,(R Z5381 u84 84),Z1314,Z1314⟩,⟨Z2204,(R Z6628 u64 64),Z2204,Z2204⟩,(R u45 Z3117 45)⟩,⟨⟨(R u16 Z367 16),(R (R (R Z5069 u14 14) u56 56) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1490,(R (R Z5738 u93 93) u112 112),Z1490,Z1490⟩,⟨(R u45 Z2334 45),Z7406,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3415⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5133 u14 14) u78 78) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6178,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),(R Z7652 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3654⟩,⟨⟨(R Z1067 u22 22),(R (R Z5203 u84 84) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1956,Z6418,Z1956,Z1956⟩,Z2833,(R (R Z4050 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1093 u93 93),(R Z5216 u22 22),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u118 Z1981 118),Z6428,(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z2838⟩,⟨⟨(R Z190 u84 84),(R (R Z4754 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1325,(R (R Z5404 u56 56) u84 84),Z1325,Z1325⟩,⟨(R u43 Z2214 43),Z6666,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3139 109)⟩,⟨⟨Z372,(R (R (R Z5074 u14 14) u78 78) u84 84),Z372,Z372⟩,⟨Z1532,(R (R Z5807 u56 56) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2363 109),(R Z7426 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3462⟩,⟨⟨(R u71 Z767 71),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1742,Z6190,Z1742,Z1742⟩,⟨Z2626,(R (R Z7659 u64 64) u88 88),Z2626,Z2626⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4160 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1157,(R Z5244 u124 124),Z1157,Z1157⟩,⟨Z2043,(R Z6466 u88 88),Z2043,Z2043⟩,(R u113 Z2928 113)⟩,⟨⟨Z247,(R (R Z4894 u56 56) u112 112),Z247,Z247⟩,⟨(R u92 Z1349 92),(R (R Z5439 u22 22) u56 56),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2236 107),Z6788,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3207⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1576,Z5980,Z1576,Z1576⟩,⟨(R u49 Z2499 49),(R Z7482 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R Z6302 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2694 49),(R Z7732 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4194 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z5288 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2082,Z6510,Z2082,Z2082⟩,Z2990⟩,⟨⟨Z296,(R (R Z4919 u14 14) u78 78),Z296,Z296⟩,⟨(R u92 Z1390 92),(R (R (R Z5503 u22 22) u56 56) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u107 Z2272 107),Z6851,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3260⟩,⟨⟨Z512,(R (R Z5106 u14 14) u78 78),Z512,Z512⟩,⟨Z1592,(R Z6026 u64 64),Z1592,Z1592⟩,⟨Z2522,(R Z7521 u64 64),Z2522,Z2522⟩,Z3566⟩,⟨⟨Z941,(R (R Z5170 u14 14) u78 78),Z941,Z941⟩,⟨Z1866,(R Z6348 u64 64),Z1866,Z1866⟩,⟨(R u118 Z2773 118),Z7803,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3848⟩⟩,⟨⟨⟨Z141,Z4438,Z141,Z141⟩,⟨Z1279,(R Z5339 u84 84),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6594,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u71 Z344 71),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u71 Z344 71),(R u71 Z344 71)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z5626,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u109 Z2322 109),Z7239,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3325⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5122 u14 14) u78 78) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1624 u93 93),Z6076,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2558 113),(R Z7587 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3613⟩,⟨⟨Z996,(R (R (R Z5186 u14 14) u78 78) u112 112),Z996,Z996⟩,⟨Z1888,Z6390,Z1888,Z1888⟩,(R Z2810 u56 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4136 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1130 118),Z5225,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u118 Z1989 118),Z6440,(R u118 Z1989 118),(R u118 Z1989 118)⟩,(R u118 Z2869 118)⟩,⟨⟨Z194,(R (R Z4758 u14 14) u78 78),Z194,Z194⟩,⟨(R u92 Z1334 92),(R (R Z5414 u56 56) u84 84),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2223 43),Z6684,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u71 Z386 71),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1556,(R (R Z5843 u56 56) u112 112),Z1556,Z1556⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7435,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3467⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1768,Z6206,Z1768,Z1768⟩,⟨(R Z2651 u56 56),(R Z7673 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1166,(R Z5253 u112 112),Z1166,Z1166⟩,⟨Z2053,(R Z6474 u88 88),Z2053,Z2053⟩,Z2942⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4907 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1358,(R (R Z5455 u22 22) u93 93),Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z489,(R (R (R Z5094 u14 14) u22 22) u78 78),Z489,Z489⟩,⟨Z1580,Z5994,Z1580,Z1580⟩,⟨(R u113 Z2508 113),Z7496,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3522⟩,⟨⟨Z883,(R (R Z5158 u14 14) u78 78),Z883,Z883⟩,⟨Z1833,Z6316,Z1833,Z1833⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7774,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4302 u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1218,Z5296,Z1218,Z1218⟩,⟨Z2091,(R Z6530 u64 64),Z2091,Z2091⟩,(R Z2995 u124 124)⟩,⟨⟨(R u71 Z328 71),(R Z4960 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1394 92),(R Z5532 u93 93),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2301 45),(R Z6976 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3292⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578⟩,⟨⟨Z960,(R (R (R Z5174 u14 14) u56 56) u78 78),Z960,Z960⟩,⟨Z1875,Z6358,Z1875,Z1875⟩,⟨(R u118 Z2777 118),(R Z7826 u64 64),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3860⟩⟩,⟨⟨⟨Z162,Z4466,Z162,Z162⟩,⟨(R Z1302 u93 93),(R (R Z5352 u84 84) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2177,Z6608,Z2177,Z2177⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u71 Z350 71),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨Z1468,(R Z5653 u93 93),Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z7263,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3353⟩,⟨⟨(R u92 Z607 92),(R (R Z5126 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u16 Z1633 16),Z6090,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2578 49),(R Z7604 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3618⟩,⟨⟨Z1005,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1005,Z1005⟩,⟨(R u45 Z1899 45),(R Z6398 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2818,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4144 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1141 118),Z5233,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2017,(R Z6448 u64 64),Z2017,Z2017⟩,(R u118 Z2877 118)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4762 u14 14) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1340,(R (R Z5426 u22 22) u112 112),Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R Z6708 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5956,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7453,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3493⟩,⟨⟨(R u16 Z794 16),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1775,Z6216,Z1775,Z1775⟩,⟨Z2666,Z7697,Z2666,Z2666⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4174 u14 14) u56 56) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1186 71),Z5257,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2060,(R Z6488 u88 88),Z2060,Z2060⟩,Z2959⟩,⟨⟨Z277,(R (R Z4911 u14 14) u78 78),Z277,Z277⟩,⟨Z1377,(R Z5475 u22 22),Z1377,Z1377⟩,⟨(R u43 Z2245 43),(R Z6820 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3239⟩,⟨⟨Z501,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z501,Z501⟩,⟨Z1584,Z6002,Z1584,Z1584⟩,⟨(R u113 Z2512 113),(R Z7504 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3545⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5162 u14 14) u78 78) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1850,Z6326,Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R Z7781 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4340 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5304 u112 112) u124 124),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z2099 u112 112),Z6574,(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z2999⟩,⟨⟨(R u71 Z332 71),Z4969,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1403,(R Z5546 u112 112),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z7191,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u107 Z548 107),(R (R Z5114 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1616,(R Z6054 u88 88),Z1616,Z1616⟩,⟨(R u113 Z2550 113),Z7552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3593⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1879,Z6372,Z1879,Z1879⟩,(R u118 Z2781 118),Z3864⟩⟩,⟨⟨⟨Z167,(R (R Z4542 u93 93) u124 124),Z167,Z167⟩,⟨Z1307,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1307,Z1307⟩,⟨Z2201,Z6622,Z2201,Z2201⟩,Z3105⟩,⟨⟨(R u16 Z364 16),(R (R Z5066 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1473,(R (R Z5698 u56 56) u112 112),Z1473,Z1473⟩,⟨(R u45 Z2330 45),(R Z7399 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3375⟩,⟨⟨(R u45 Z634 45),(R (R Z5130 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1658 92),(R Z6098 u64 64),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2602 113),(R Z7634 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3639⟩,⟨⟨(R Z1063 u22 22),(R Z5196 u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1939,Z6406,Z1939,Z1939⟩,Z2823,(R (R Z3978 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4152 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1150,Z5240,Z1150,Z1150⟩,⟨(R Z2022 u7 7),(R Z6460 u88 88),(R Z2022 u7 7),(R Z2022 u7 7)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4766 u14 14) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 Z1345 92),(R Z5434 u22 22),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2232 107),Z6722,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u118 Z3199 118)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,Z5972,Z1572,Z1572⟩,⟨(R u49 Z2491 49),(R Z7460 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5150 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1782,(R Z6232 u64 64),Z1782,Z1782⟩,⟨(R (R Z2678 u84 84) u124 124),Z7707,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4182 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1191 71),(R (R Z5265 u93 93) u124 124),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨(R Z2074 u56 56),Z6501,(R Z2074 u56 56),(R Z2074 u56 56)⟩,Z2971⟩,⟨⟨Z289,(R (R Z4915 u14 14) u78 78),Z289,Z289⟩,⟨(R Z1385 u28 28),(R (R Z5484 u22 22) u56 56),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z6828 u64 64) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3250⟩,⟨⟨(R Z508 u78 78),(R (R Z5102 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1588,Z6018,Z1588,Z1588⟩,⟨(R u113 Z2517 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3553⟩,⟨⟨(R Z931 u84 84),(R (R Z5166 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1859,Z6338,Z1859,Z1859⟩,⟨(R u118 Z2768 118),(R Z7790 u64 64),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4372,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1255,(R Z5310 u124 124),Z1255,Z1255⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6582,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u71 Z336 71),(R Z5044 u124 124),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u92 Z1445 92),(R Z5584 u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2316 109),(R Z7201 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u107 Z557 107),(R (R Z5118 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1620 u93 93),Z6068,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7567 u88 88),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3601⟩,⟨⟨Z990,(R (R Z5182 u14 14) u78 78),Z990,Z990⟩,⟨Z1884,Z6378,Z1884,Z1884⟩,Z2787,Z3874⟩⟩,⟨⟨⟨Z180,(R (R Z4733 u14 14) u78 78),Z180,Z180⟩,⟨Z1315,(R Z5391 u84 84),Z1315,Z1315⟩,⟨Z2205,Z6634,Z2205,Z2205⟩,(R u45 Z3119 45)⟩,⟨⟨(R u16 Z368 16),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1519,(R Z5752 u93 93),Z1519,Z1519⟩,⟨(R u45 Z2335 45),Z7409,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3417⟩,⟨⟨Z724,(R (R (R Z5134 u14 14) u56 56) u78 78),Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6182,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2613 113),(R Z7653 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3656⟩,⟨⟨Z1071,(R (R Z5204 u56 56) u84 84),Z1071,Z1071⟩,⟨(R Z1964 u54 54),Z6420,(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z2834,(R (R Z4052 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26710 ok26710)
