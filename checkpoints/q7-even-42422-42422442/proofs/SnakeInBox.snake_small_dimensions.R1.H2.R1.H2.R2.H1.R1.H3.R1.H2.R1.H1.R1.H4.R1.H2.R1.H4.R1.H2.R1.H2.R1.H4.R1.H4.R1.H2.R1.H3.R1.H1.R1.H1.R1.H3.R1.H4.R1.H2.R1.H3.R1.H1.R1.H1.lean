import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s13125 : Store4 := (node (node (node (node (node (lf 57349) (lf 11806208975238779568176) (lf 1144046262788341966) (lf 138553498501216)) (node (lf 9346855575561) (lf 100948774286038799349235726) (lf 13872496543863466164312) (lf 846764700808478740)) (node (lf 123158188531856) (lf 6510288981) (lf 3350935) (lf 101167015591986)) (node (lf 33538930286629) (lf 15638241445) (lf 105562780467216) (lf 33538930286629))) (node (node (lf 10000375941) (lf 1613893) (lf 132507192074449) (lf 136353669906516)) (node (lf 114908697043081) (lf 6510223433) (lf 16980599019) (lf 103364025614356)) (node (lf 15906250893) (lf 1007691) (lf 3375445) (lf 134155988795496)) (node (lf 134702859460757) (lf 1908841) (lf 9150539902853831098384) (lf 134702859460757))) (node (node (lf 1188959098322862084) (lf 57729796874249) (lf 68727329169461) (lf 14161477688)) (node (lf 14295670933) (lf 132505178546321) (lf 1139548160517701820) (lf 846777895753318456)) (node (lf 2886000655) (lf 16980353237) (lf 3162467) (lf 2886000655)) (node (lf 12819341483) (lf 16846282987) (lf 109963242962996) (lf 12819341483))) (node (node (lf 139277) (lf 1663051) (lf 9298276040563618513076) (lf 103363488743436)) (node (lf 972878684649324680) (lf 9003002018649834406084) (lf 3293449) (lf 103365099356196)) (node (lf 131954281685136) (lf 1013431976714698912) (lf 3187075) (lf 131954281685136)) (node (lf 16980123837) (lf 1957999) (lf 131954818023496) (lf 16980123837)))) (node (node (node (lf 1204357) (lf 1441187619047669808) (lf 62129856946225) (lf 139654083887216)) (node (lf 44531361882121) (lf 131405666967695) (lf 13872496542763149099064) (lf 6567779561946705330196)) (node (lf 1884327) (lf 8120967257) (lf 3473729) (lf 7674692312553558081592)) (node (lf 64325255864357) (lf 16443547845) (lf 123154966773776) (lf 64325255864357))) (node (node (lf 13221666949) (lf 117111478853765) (lf 1085498367919587504) (lf 138555109113976)) (node (lf 7674638256168252850312) (lf 7583965201) (lf 2089211) (lf 828752502127525924)) (node (lf 1062946280492531852) (lf 1827037) (lf 3490133) (lf 1062946280492531852)) (node (lf 11437260579666500304918) (lf 136905372803303) (lf 9298275985030361579536) (lf 11437260579666500304918))) (node (node (lf 1188989885118226436) (lf 114912455614601) (lf 139104664576213) (lf 720654014831771656)) (node (lf 1237127) (lf 1080987069898621072) (lf 14093884496544902529118) (lf 1071961175657136190)) (node (lf 4228177935) (lf 1040479) (lf 3342697) (lf 4228177935)) (node (lf 16845889707) (lf 9224444023324234301610) (lf 131953475846196) (lf 16845889707))) (node (node (lf 1171471) (lf 128656686538890) (lf 9298276040562678857908) (lf 855771899660582926)) (node (lf 1269899) (lf 729159) (lf 3391773) (lf 104464745218086)) (node (lf 133052988022930) (lf 1925349) (lf 3441021) (lf 133052988022930)) (node (lf 12953559221) (lf 8523735143) (lf 116562057658446) (lf 12953559221)))) (node (node (node (lf 80273610948740) (lf 106115691389089) (lf 62129454063665) (lf 109963242962996)) (node (lf 10035389090457605734408) (lf 1712209) (lf 1121531563521802424) (lf 96766955749396)) (node (lf 1925291) (lf 16711885013) (lf 3424585) (lf 104466221613116)) (node (lf 64325524299797) (lf 7047274535) (lf 139647641436176) (lf 64325524299797))) (node (node (lf 9597689991) (lf 1630279) (lf 16443662515) (lf 9372081028500401651824)) (node (lf 7748434236364146507923) (lf 123709085573321) (lf 1711436586065756268) (lf 11141382182)) (node (lf 3288686607) (lf 1810587) (lf 3318163) (lf 3288686607)) (node (lf 8120639541) (lf 1080992019110461640) (lf 1687630) (lf 8120639541))) (node (node (lf 13490004101) (lf 128106595131529) (lf 139104933028053) (lf 720654015100207116)) (node (lf 12416376969) (lf 1728659) (lf 1148555360443678942) (lf 15570567272)) (node (lf 7583834161) (lf 1585320401457315920) (lf 3482023) (lf 7583834161)) (node (lf 1126004373065121946) (lf 139104396091627) (lf 109964048269376) (lf 1126004373065121946))) (node (node (lf 113809185431691) (lf 7315431437) (lf 1040503) (lf 6936768483318561112078)) (node (lf 156134677889044) (lf 103367511432038938879508502) (lf 3195173) (lf 97868346441776)) (node (lf 31339638579221) (lf 1990891) (lf 3383707) (lf 31339638579221)) (node (lf 1564735) (lf 140203907735783) (lf 138552290541646) (lf 1564735)))) (node (node (node (lf 9463472261) (lf 869299194305118384) (lf 13577312605488242360368) (lf 123158187999296)) (node (lf 88520417992841) (lf 5436465169) (lf 8523833459) (lf 8707691946493453205524)) (node (lf 11476967565) (lf 1843417) (lf 3490125) (lf 129754989428796)) (node (lf 103916265447573) (lf 15638257831) (lf 138548129792016) (lf 103916265447573))) (node (node (lf 11208417415) (lf 15503843527) (lf 68727597867093) (lf 1004396186532397094)) (node (lf 5704687637) (lf 123709085573265) (lf 139104664395965) (lf 828760198708920370)) (node (lf 7449485351) (lf 2056347) (lf 3473761) (lf 7449485351)) (node (lf 136902151184565) (lf 7449976939) (lf 2031736) (lf 136902151184565))) (node (node (lf 11476770955) (lf 8560226109437932765320) (lf 139104664461525) (lf 1098966279404814348)) (node (lf 14564139169) (lf 12544182333624451366932) (lf 9408965512754617893054) (lf 9002812838871671652388)) (node (lf 12953460881) (lf 123709622460577) (lf 3424633) (lf 12953460881)) (node (lf 68723839311925) (lf 16175177957) (lf 136352327729216) (lf 68723839311925))) (node (node (lf 113259362508938) (lf 1495254454881517580) (lf 17114783987) (lf 130851414065166)) (node (lf 12953329809) (lf 2023623) (lf 3211569) (lf 7010609521500759752752)) (node (lf 64325524299827) (lf 7315693605) (lf 3506559) (lf 64325524299827)) (node (lf 1040447) (lf 140203773452495) (lf 136353669906516) (lf 1040447))))) (node (node (node (node (lf 1161938600137375748) (lf 11806208975238779568176) (lf 1144045712696983758) (lf 139653010145376)) (node (lf 26939175854093) (lf 100949364644900102929465358) (lf 13872496543863466164280) (lf 1062937482922655764)) (node (lf 160535408844804) (lf 5973385289) (lf 3375425) (lf 9002857882564526833714)) (node (lf 33538930286613) (lf 16443613413) (lf 109960827043856) (lf 33538930286613))) (node (node (lf 11074117765) (lf 5704851525) (lf 132507192074417) (lf 131956428636256)) (node (lf 114910844559497) (lf 7583965257) (lf 2072827) (lf 104463537258516)) (node (lf 15906152589) (lf 614427) (lf 3391829) (lf 134156257230956)) (node (lf 134702322458773) (lf 66528037642313) (lf 9150666003643397701648) (lf 134702322458773))) (node (node (lf 9740205138888510980100) (lf 99135754527527676485877828) (lf 139104933028083) (lf 1071960072789844028)) (node (lf 954862087049461892) (lf 132506252353681) (lf 9335178535360133824700) (lf 1098979474886524984)) (node (lf 7449436199) (lf 138553499295956) (lf 3195235) (lf 7449436199)) (node (lf 12819341467) (lf 16040943819) (lf 113261777895476) (lf 12819341467))) (node (node (lf 9731940491) (lf 647243) (lf 9298276040563618382004) (lf 104463000387596)) (node (lf 972878685320429704) (lf 8117540287063797563540) (lf 3375377) (lf 6936741474914936373286)) (node (lf 1466419) (lf 1013431976446263456) (lf 3219847) (lf 1466419)) (node (lf 1548469) (lf 69826572574799) (lf 136352864600136) (lf 1548469)))) (node (node (node (lf 1138823) (lf 1441187618913452080) (lf 62129856913457) (lf 138555109113976)) (node (lf 44533509398541) (lf 8781650092566125297862) (lf 136905641238713) (lf 6936714443421567451156)) (node (lf 15436406918) (lf 8120901705) (lf 3506497) (lf 8707709980683172020280)) (node (lf 64325255864341) (lf 16443547813) (lf 131951059927056) (lf 64325255864341))) (node (node (lf 13221798021) (lf 125358554284229) (lf 1085498367919390896) (lf 139654620758136)) (node (lf 7674638256168252833928) (lf 62128917192777) (lf 2056435) (lf 846766900637040676)) (node (lf 1062952877965000844) (lf 1810643) (lf 3539285) (lf 1062952877965000844)) (node (lf 11437512784544570687526) (lf 136905372803301) (lf 1474612) (lf 11437512784544570687526))) (node (node (lf 9731907719) (lf 128107132035269) (lf 139104664576181) (lf 792721504474628104)) (node (lf 10805764245) (lf 696403) (lf 14093884496544902398014) (lf 12751994942)) (node (lf 7449600039) (lf 1843423) (lf 3178861) (lf 7449600039)) (node (lf 855787295240175770) (lf 1941613) (lf 136351522422836) (lf 855787295240175770))) (node (node (lf 1140973579) (lf 7315480645) (lf 2023543) (lf 10738581518)) (node (lf 4093861909) (lf 974937) (lf 3473693) (lf 134151559610406)) (node (lf 1482805) (lf 1990885) (lf 3473789) (lf 1482805)) (node (lf 139101174472885) (lf 8523735119) (lf 123159127523406) (lf 139101174472885)))) (node (node (node (lf 872488965) (lf 106115691323553) (lf 13577312605488510992432) (lf 123157382692916)) (node (lf 79724190736521) (lf 5436465225) (lf 1121531562716496056) (lf 6936777493816350752788)) (node (lf 11879669925) (lf 1777877) (lf 3375437) (lf 107764756545596)) (node (lf 64324987297813) (lf 16040927463) (lf 98965710602256) (lf 64324987297813))) (node (node (lf 11208302727) (lf 5302198343) (lf 9224480056519836713138) (lf 1004396184921784334)) (node (lf 1220629) (lf 132505178595529) (lf 1711436586065756220) (lf 11409817642)) (node (lf 7449485355) (lf 1826971) (lf 3375457) (lf 7449485355)) (node (lf 8120705081) (lf 1117020816129425608) (lf 1736788) (lf 8120705081))) (node (node (lf 13490069641) (lf 128107132035209) (lf 139104933028021) (lf 6789068428839538032652)) (node (lf 12416458901) (lf 1744981) (lf 1148555360443547838) (lf 15839002732)) (node (lf 7583703057) (lf 1585320401457315920) (lf 3252619) (lf 7583703057)) (node (lf 1126003272882405530) (lf 16175177963) (lf 113262583201856) (lf 1126003272882405530))) (node (node (lf 113809185431687) (lf 1495254455284219972) (lf 16712130803) (lf 8781496933888400261134)) (node (lf 156134677889036) (lf 1777863) (lf 3227941) (lf 7231952435987167510576)) (node (lf 64325255864371) (lf 133056612319460) (lf 3408255) (lf 64325255864371)) (node (lf 532543) (lf 132507192058063) (lf 139651802185806) (lf 532543)))) (node (node (node (lf 10000343173) (lf 869299194305118368) (lf 132507192107241) (lf 131954281152576)) (node (lf 114908697059465) (lf 62127843434569) (lf 8523833451) (lf 101165002326036)) (node (lf 15906201765) (lf 16711885001) (lf 3359055) (lf 130854501072956)) (node (lf 134702859493557) (lf 16040911015) (lf 139647641436176) (lf 134702859493557))) (node (node (lf 13356032135) (lf 1035941177416278150) (lf 68727597867061) (lf 1004399485335765034)) (node (lf 12147925139) (lf 132505178595473) (lf 1139548161054703836) (lf 846774597218435122)) (node (lf 4228259855) (lf 9224371956932425629850) (lf 3490145) (lf 4228259855)) (node (lf 16711622837) (lf 16040960235) (lf 2064508) (lf 16711622837))) (node (node (lf 11476787339) (lf 8560262138234951729288) (lf 139104664461493) (lf 10738565132)) (node (lf 828750302433935496) (lf 12544308436063486623764) (lf 3195139) (lf 97867541135396)) (node (lf 16174817457) (lf 1013431976714764496) (lf 3449251) (lf 16174817457)) (node (lf 8389140541) (lf 16980517101) (lf 138551351017536) (lf 8389140541))) (node (node (lf 113259362508934) (lf 1495254455284170764) (lf 17114783975) (lf 738678309751390228)) (node (lf 15100813457) (lf 1630359) (lf 3244337) (lf 103365904662576)) (node (lf 29140480991253) (lf 15906709733) (lf 3539327) (lf 29140480991253)) (node (lf 17114341567) (lf 1144046262788374758) (lf 138552693194836) (lf 17114341567))))) (node (node (node (node (lf 1106053) (lf 1441187619047702584) (lf 1974385) (lf 136355548954736)) (node (lf 26939175854089) (lf 100949364644900102929432590) (lf 13872496543863466033208) (lf 1098966279941685268)) (node (lf 125356406513796) (lf 8120901717) (lf 3408193) (lf 103366038880306)) (node (lf 64325524332597) (lf 15906676933) (lf 113259361976336) (lf 64325524332597))) (node (node (lf 13221601413) (lf 6778691653) (lf 132507191877809) (lf 136354475212896)) (node (lf 114910844690577) (lf 7584096337) (lf 17114816755) (lf 107762072190996)) (node (lf 846773498378748044) (lf 1007643) (lf 3424597) (lf 134156391448686)) (node (lf 3825623079) (lf 13282196226605860044900) (lf 9298239956233342550032) (lf 3825623079))) (node (node (lf 1188989884648439812) (lf 99135754527527676485877768) (lf 136905641320661) (lf 14161510460)) (node (lf 1237015) (lf 1008921229322158224) (lf 1139544861982818492) (lf 1098981673909780540)) (node (lf 7449600043) (lf 794719) (lf 3211625) (lf 7449600043)) (node (lf 12819259563) (lf 16040943787) (lf 116560312827956) (lf 12819259563))) (node (node (lf 9731940485) (lf 15772278987) (lf 9150688575524852891828) (lf 6789068429939049660430)) (node (lf 972878685320413320) (lf 9003002018649834406036) (lf 3457297) (lf 6936768496512700645414)) (node (lf 12148170899) (lf 1594336947366314084) (lf 3391869) (lf 12148170899)) (node (lf 16980091061) (lf 8523751535) (lf 138551887888456) (lf 16980091061)))) (node (node (node (lf 1204359) (lf 106115691421873) (lf 62129722695729) (lf 139654620758136)) (node (lf 44533509398537) (lf 8191291231262545068174) (lf 1121531563521933528) (lf 9002749779680795328532)) (node (lf 15436406918) (lf 15101272277) (lf 3522881) (lf 103366441533496)) (node (lf 33538661720085) (lf 15369543845) (lf 136349106503696) (lf 33538661720085))) (node (node (lf 1006706695) (lf 125357748953220) (lf 1085498367650955440) (lf 9372026976508780085344)) (node (lf 12013707411) (lf 62127843385361) (lf 2056427) (lf 1098968479770247204)) (node (lf 1062952877964951692) (lf 1810635) (lf 3424599) (lf 1062952877964951692)) (node (lf 1515577) (lf 136905372803273) (lf 1572928) (lf 1515577))) (node (node (lf 13490004103) (lf 114912455598217) (lf 134706483601589) (lf 10738532360)) (node (lf 12416376981) (lf 1745107) (lf 14093884496544365527102) (lf 13959954512)) (node (lf 1450033) (lf 1827023) (lf 3375473) (lf 1450033)) (node (lf 1126004373065187498) (lf 8389533805) (lf 138550545711156) (lf 1126004373065187498))) (node (node (lf 1140973575) (lf 7315529797) (lf 8523817079) (lf 6936723447322287325198)) (node (lf 4093812749) (lf 974919) (lf 3490077) (lf 6936768498711723900970)) (node (lf 33538930286643) (lf 1925351) (lf 3506557) (lf 33538930286643)) (node (lf 16980123837) (lf 140203907735787) (lf 131955220676686) (lf 16980123837)))) (node (node (node (lf 2483101701) (lf 106115557171377) (lf 111225344864161882050265136) (lf 131953475846196)) (node (lf 97316511015053) (lf 6510223439) (lf 1121530463204868280) (lf 9002812830075578630164)) (node (lf 11879669901) (lf 15101272265) (lf 3391821) (lf 114361826410556)) (node (lf 101716973740181) (lf 16577798375) (lf 131951059927056) (lf 101716973740181))) (node (node (lf 13355786375) (lf 13893181639) (lf 2007157) (lf 1004399483456716814)) (node (lf 5704425491) (lf 114912858284177) (lf 1711436586065690684) (lf 855780696961564720)) (node (lf 4228259879) (lf 1728667) (lf 3408225) (lf 4228259879)) (node (lf 66524816023605) (lf 1117024664621465800) (lf 1835104) (lf 66524816023605))) (node (node (lf 900799099506311300) (lf 8560262142083443769540) (lf 136905641205973) (lf 81373255860236)) (node (lf 12416360585) (lf 64327135043605) (lf 1148555359906676926) (lf 15973220462)) (node (lf 62126769446929) (lf 193520556818520) (lf 3375481) (lf 62126769446929)) (node (lf 1548349) (lf 16980484331) (lf 116561118134336) (lf 1548349))) (node (node (lf 79174434898054) (lf 1495239061718728716) (lf 17114800375) (lf 103363622961166)) (node (lf 1279055281267048460) (lf 2023641) (lf 3309861) (lf 8707691961886615994416)) (node (lf 33538661834789) (lf 7315726437) (lf 3441023) (lf 33538661834789)) (node (lf 8523358271) (lf 140203907735759) (lf 123159530176596) (lf 8523358271)))) (node (node (node (lf 11074084997) (lf 869299194305052832) (lf 132507192107217) (lf 123159530176596)) (node (lf 97317584773263) (lf 62128917192783) (lf 17114833147) (lf 8707709960891962720276)) (node (lf 15906201741) (lf 1777865) (lf 3440975) (lf 130854635290686)) (node (lf 101716973625493) (lf 16577781927) (lf 9150395787665754980368) (lf 101716973625493))) (node (node (lf 7305658333200028598407) (lf 1646665) (lf 66528306045013) (lf 1071979318270083114)) (node (lf 14295408787) (lf 132506252353737) (lf 1139548161054703804) (lf 1098976176351641650)) (node (lf 7449485327) (lf 15101305045) (lf 3514795) (lf 7449485327)) (node (lf 16711688377) (lf 16846266603) (lf 2080894) (lf 16711688377))) (node (node (lf 13624500363) (lf 8560262142083443769480) (lf 139104664330421) (lf 91268860657676)) (node (lf 972865490509791368) (lf 12544308434414017740820) (lf 3211529) (lf 101166076067876)) (node (lf 16174686353) (lf 8302034753247350751392) (lf 3506553) (lf 16174686353)) (node (lf 8389107765) (lf 16980484325) (lf 139650862661696) (lf 8389107765))) (node (node (lf 113259295359110) (lf 1695823) (lf 1144050661371822310) (lf 801728704534691860)) (node (lf 15101075617) (lf 2023575) (lf 3326257) (lf 104465416306736)) (node (lf 64324987412517) (lf 16443580645) (lf 1179664) (lf 64324987412517)) (node (lf 17047224511) (lf 1080995317913796814) (lf 139652204838996) (lf 17047224511))))) (node (node (node (node (lf 1138821) (lf 1441187619047702576) (lf 62129856946281) (lf 138554572243056)) (node (lf 26939175837705) (lf 131405666967751) (lf 13872496543862660726840) (lf 10738630676)) (node (lf 1368198) (lf 6510288969) (lf 3440961) (lf 7231970454783723536440)) (node (lf 31339638464533) (lf 15906676901) (lf 116557896908816) (lf 31339638464533))) (node (node (lf 11074183301) (lf 125908377215173) (lf 132507057856721) (lf 136355548954736)) (node (lf 6493974569610265067656) (lf 6510223377) (lf 17114816747) (lf 801730904363253796)) (node (lf 1062952877965000868) (lf 12765696389844098957338) (lf 3473749) (lf 1062952877965000868)) (node (lf 4228325415) (lf 13282160193960349040712) (lf 9372026932528314974224) (lf 4228325415))) (node (node (lf 1188989885118226438) (lf 128106595147973) (lf 136905641320629) (lf 720652915320127496)) (node (lf 1237139) (lf 1080987069898670224) (lf 2089087) (lf 12617777212)) (node (lf 7449436175) (lf 778319) (lf 3309929) (lf 7449436175)) (node (lf 12819194011) (lf 15772246187) (lf 123157382692916) (lf 12819194011))) (node (node (lf 79174300680324) (lf 13893197963) (lf 9298262528114529304756) (lf 792721504877281294)) (node (lf 1269907) (lf 9002984002601856041108) (lf 3522833) (lf 103365233573926)) (node (lf 16308936883) (lf 1892581) (lf 3416479) (lf 16308936883)) (node (lf 2072765) (lf 7584211023) (lf 139651399532616) (lf 2072765)))) (node (node (node (lf 1204363) (lf 106115691389105) (lf 62129722499121) (lf 139654889193596)) (node (lf 10035389090457605750796) (lf 8781650092016033906830) (lf 1121531563521933496) (lf 90169885884436)) (node (lf 1400971) (lf 14564368585) (lf 3547567) (lf 104465953177656)) (node (lf 64325524299813) (lf 7449944167) (lf 138548129792016) (lf 64325524299813))) (node (node (lf 2617319431) (lf 125358554259588) (lf 1085497268139327664) (lf 9372081019704308629600)) (node (lf 12013723795) (lf 62128917192721) (lf 2072701) (lf 11007164452)) (node (lf 3288686631) (lf 2056413) (lf 3391835) (lf 3288686631)) (node (lf 4362543157) (lf 1117024664621465828) (lf 1638472) (lf 4362543157))) (node (node (lf 9731907717) (lf 128107668906181) (lf 139104933028069) (lf 103363220307976)) (node (lf 12416458903) (lf 1990867) (lf 14093884494345342271550) (lf 1099005863165591656)) (node (lf 4362477585) (lf 2089183) (lf 3457393) (lf 4362477585)) (node (lf 1126004373065187482) (lf 13429788193594314408036) (lf 139650057355316) (lf 1126004373065187482))) (node (node (lf 5301739535) (lf 7315529741) (lf 991351) (lf 6936741461720796839950)) (node (lf 156132396138508) (lf 974871) (lf 3522845) (lf 103365502009386)) (node (lf 31339638579237) (lf 1990887) (lf 3359103) (lf 31339638579237)) (node (lf 16980091061) (lf 132507192090831) (lf 136353267253326) (lf 16980091061)))) (node (node (node (lf 2483134469) (lf 106115288670369) (lf 13577312605488510795824) (lf 136351522422836)) (node (lf 114908697059469) (lf 7583965263) (lf 8523849851) (lf 97866467393556)) (node (lf 15906250923) (lf 16711950553) (lf 3457357) (lf 127555966140476)) (node (lf 134702322573461) (lf 15638257863) (lf 136349106503696) (lf 134702322573461))) (node (node (lf 11208351879) (lf 13490512007) (lf 66528306159701) (lf 1071979316391034894)) (node (lf 5704425477) (lf 132506252353743) (lf 1711436585663037500) (lf 11812470832)) (node (lf 3288653839) (lf 2056395) (lf 3440993) (lf 3288653839)) (node (lf 12953526453) (lf 1117024664621449416) (lf 1966192) (lf 12953526453))) (node (node (lf 9597722763) (lf 7969930299079227113608) (lf 136905641074869) (lf 792721504743063564)) (node (lf 12416458889) (lf 12544308436063486623812) (lf 1148553160883421374) (lf 6936777502612443775012)) (node (lf 1369155863667154960) (lf 193520556818512) (lf 3408249) (lf 1369155863667154960)) (node (lf 4362575925) (lf 139104396091621) (lf 131954281152576) (lf 4362575925))) (node (node (lf 927820697673220230) (lf 1495254455284219916) (lf 16712130791) (lf 104463134605326)) (node (lf 156134677839884) (lf 1777815) (lf 3326245) (lf 101166881374256)) (node (lf 33538661834773) (lf 7047258149) (lf 3473791) (lf 33538661834773)) (node (lf 8523358271) (lf 140203773485263) (lf 131955623329876) (lf 8523358271)))) (node (node (node (lf 13221568645) (lf 869298094524989600) (lf 132507192107185) (lf 131955623329876)) (node (lf 114910844559503) (lf 53331750412305) (lf 16980599027) (lf 9002857866071852417044)) (node (lf 15906250917) (lf 2040025) (lf 3457359) (lf 134153170223166)) (node (lf 134702591025317) (lf 15503777959) (lf 9297969740255699828752) (lf 134702591025317))) (node (node (lf 1122313) (lf 57729259970569) (lf 66528305913909) (lf 1071979318672736304)) (node (lf 14295408773) (lf 123709085524113) (lf 1139548161054572732) (lf 11946688562)) (node (lf 4228210727) (lf 16980386013) (lf 3539297) (lf 4228210727)) (node (lf 12819341491) (lf 15906726059) (lf 105565196386356) (lf 12819341491))) (node (node (lf 1155085) (lf 8560262142083443753096) (lf 134705544077493) (lf 6789194529629104635916)) (node (lf 972878685320429716) (lf 134704470204565) (lf 3227913) (lf 9002857874867945439268)) (node (lf 132504104607889) (lf 1013431976714764448) (lf 3539321) (lf 132504104607889)) (node (lf 1581245) (lf 1135039063399416036) (lf 116561655005256) (lf 1581245))) (node (node (lf 1187857) (lf 100949364644900102929465414) (lf 2039929) (lf 828750302298963988)) (node (lf 123708011454609) (lf 9076798002143725928598) (lf 3359031) (lf 134152230699056)) (node (lf 64324987412501) (lf 15638241477) (lf 98965710602256) (lf 64324987412501)) (node (lf 1581121) (lf 1144046262788374734) (lf 131956428636256) (lf 1581121))))))
set_option maxRecDepth 524288 in
private def p13125 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12f22adc37f0459156619e830d06b5154e24e84d08aa3098c13f44dd87ca07e42674003800613721afc33d06bd0e161c2822c8a9310d4258401b8036007c1714035806a0bfa2a1c0b305cd144e139827f0a36144a29ec31f0fc514c61a287368a5f06cc3e54347868a1e8a140c34705010b6e16582da85af0b2c16b42dd85960b721abc34506ad132e1a484ca899b0d2426644c986921322142c347050909fe1a3827e85070d1c14144ed8a7a13b226fc55309bd0d962b183648007158c00145178aa2145a272c55109c90bc62ad82f08a5b156c2ac43278ace0c9a28ac5670a291406280854889c314c427043658a860d92193c52f064d0bc629682f086a30d141a84353868a0d4a057c431015e05a2267c349099d0b861a082e08ea70d3c3a94401869e1002219c2cf086502c616880b086c30d2c1b0435f86960d7a1aec34b06b90d6e1a5835a85c70b3417142e7859a0b9a146c34d05190d8e1a5836285170d34145428f869a0a3a26cc34f09b113461a784d089ab0d3c26a44d3869e134a26bc34f09ad168624e85a08f1711e43c547eb818e03723f4c31b0fcf0eb424645558aaa1212170c2cd08b20b823a9c47b0ea51d8622087608a3314f428c4761859607743b047e587020ec23b0c4b301721d823f1c4750376124424984470ea10d561a283548fc311bc242451183f21e8220ac48d09760e841e584148a1f156c28844ef8a1e13ba2b8c33f0f6115be2b883490ade132a3a5c34b0e950b9618982e485b30b2c16c47df80c203ca3eec4e90a091f6e1dd87b28123018404844e38a36138a255c0fb09551e6618887988fb3124c1cb82fe88bb11d424842e588ba0b923ebc69101a61bda273c50f09cd146e2b8851a8fab128c0f28453097d15361a4846d07ca1064267876f0a991f4e246878b0ea11f4619280f08f330b343cc47cf85960c1405c843f05b51f360308299011d1f2e0fa82048a9f15442a7474985ee1d223e4c47707521232170c22705c10f4625e83d109211e66228879885cb0b341a082e487a30f5c1e887908f8f0b3417247c58ec614123dbc7b709091da61a487688e6b125c0ee843b0e691f0e03080ee8f8311241b947bf83ae08123d0c345092e1e822b6c4ed0a7a15b2291c49708da0b2c18284390a451eae1a787aa8f7b0cbc19881ce8f730d2c3dc47bb851201e23dcc31906bd155e3a282068a53014c39e452385b6148c29485670a7a155c2b9856d0902132420384b08f6f1ce42ab404b809e012c00847b582be087a39ac34506121cd227fc57109fd15563b785548f6711e423d83728f630d2c15e831506b51ebe0ba86a88a1b143c28647ad8aee147e2a8851e8f57127426947a988ba0d0425f47a783e608120f5c1eb036e087a3d2c1fb03c208723d1c30906a91e86265877106a90b9606082e48f3f0c2c1d1848686a30c1c15583508f3b0b3c19d478f83c21e3a3cdc3d1094212ea3ccc34105c91e5e1f2841889b70b3426d41898d821b140c486aa8f2b014c1d84793867212fa3c8c47708e60dca3c7c4a3097d1d6e0fa875b0ed51d163a2856e8f1b129c25283728f170b3c25284328f130b341724787859a0b8229dc53d0a751e1619f84be8f07053c103475187561d42086c39306f604323c0c0610cc11dfe38286e10d4205bc069870c8efb0544104477b88ea0d3c221844f093a13443bcc3ed07e20dca2b2c3490ac91dde10287758a7614f4285477386360eb424947718a661dbe2b8856e8edb125c3b5c34908e207d4265476989961d6e2b785710a0608122b2c5610eb6159417585670a6a0d523b3c47103ea1d6a3b2c4710eb51d561a587548ec7159c2b247618ad20b6c292c55b0a491d7e03080f68ebb0b2c18082db0e761cb23adc349092e158426585650ace15ca3acc4a908ea1d5e1a781fb09a51d5618b874a8ea70e4c268473589660d5439a85648ea311d41a783a906e6129c1f684d087830f041b9474f886a12ca3a6c443089e0dca274c56709d11d2e19f835e8e930bf424847478a7614f42ae47458ae2140a2d0c34f08ea134a2b0c4970965152e1a585a089f311d422b831109210e7e1cf839d05fd00ee1cf803a89e30dec1d7433789f213c2179c2f305ea0cda2a0c39307f5136e19e82e4898b001403a4495886205a21dcc4070771123e11b8010821b106c1d8403b8076043216fc02905bd0f3e24782f5092903a607480e70021000e26d800287730ee41c783cf06ca152c2b08540897b12f419784c48e870e4c1d8472587260eba391c037021513e62b184f8805700ac1c681048b5300ac1c6822c89e7154c27945a1867a0c341ae407b870a12ea03cc079001601ea2cec59d0b4211042d447218e421c8c20387248e8311b4243873f84120d662ac855b0a0d0cde1a5835909a20cdc14543b7876e16ba255c34b062a0afc1ae43b78b720e8c2db43b5876e0d9c1da424f86960c5c1af4247849e091c17f43c3878a0ff212fc4ad09560dca12cc25f05e6096216fc2df071208ba1e0c3c307820cea39ec31d01c51cee29a87398ace148a39bc0ef06a613a439ac5670a691cce11a834b05620a32200c4a909a90ffe25184c2839b06f42dc40e588020db41ff40db81ca0bdc06d41cb839a0ce40e5473182aa0aa4030808e8e5f0f541ee83728e5b0d1418083548e570a9c13a4729815a05a2393c02100cd) (q (ReplayFast.packedGroup 6 0x1212259c439096520c624e883090cb008c42b436d86ce0db2431c03100e920d6029883490c31074268419d833a217e013810490bb094c1da454d874615321cfc107021200e41cf485b8946074c08e84c090b31dbc26e455b841e1b2a2a6c1530a990656125855a815b02b40ca81688fc70e1c082446186fa11841d7436d86da0f7a3d4c4970f521f8a13fc263052a0fac13f84ce81530a541a9407380e602a2087c10f03a1215e1c5810490ab08443634853893a1302387c2130e1d10060fd84009087063435744b182b608621e9c3d306e50b1e0fd8218851f096c163825884d701a41474071846a01c2023c7630e720c1421c82d7008e09ac258483b86d220ea419c54f0a111a660a8846d07ca07dc34c47eb87ce20ca3e2c7c5040d0c9e002800700e90b2e1e684b682cb018c0328010817b0c4c05e87ea8163059406380b0807b032401e4237846e00f2024c03100320152023c2cb064d000602380010091120e24182eb0911209e1f187ad899e1eb4419481d8192013406e447988f205a23f8c31505620d7226ec47109b91f6e18087f08f1b0c5c22e45238692148a31ac30d0c691d2e18c874a861f0cfc3f942e1861e0b823c5c1670f15135623d84790f1a1de426a451384c6144a3d5c45309791ea62b9876309611a96186833d0f0d1a760ac81e9043d0ce619c84c0867707b40ac821e838f071c19d463f89461302146c3db03de12f2133c453063e06ec22e407180e2099c146463b87c20e842144635867a0b8a03ec07d0c7618fc0a386348d3308243a284ce8d07027403c463d8736042231cc399021118de01b8106806700cc085434d8066041a03ec07d069918ce0fb85bc869b18f4098863680fb0d340998139027a18e4319803700ae01f232ec1f90b7919561a6834f08360392328c30106a5188e23883010f410bbe26f84fa83570c7c24941a983560bbc0d4438f802a040a17dc38f06ee0bec310c0170205187600c8093108518561dd83de8c230c441a084510f0d08e61f982390515031618180c48acf0dec1c1848c87730dd41dc427f8aee15e428f853b04fe0ba41a9404f8626013c05f80dc845b0c1c155856e803f007c1bf82510459131608b883c88b318541d1861080b312740f088570b4213543d5847908f6159c10c84590ca21884311849d03c20da410c821d0f5611ec17c82f509aa16841c1845b0712130441387db065a035c12d861d07fa0b241468127025a016426280668ca31d1c3bc881c8c4311ec23c86210c471cbc25e46218716067c232461f8012019a22cc1e1093a0d043d484588c3b0fd4162842e8acf214c0f087ab08f611e417a849d10ae01ec42a815b0e5e056425e845b07120e2c0f084bd086a1274260833f06621eac23c846b0b42073c39485670c2a164c30b861300c2194432e81a70cc5159e2b3861d01721a3c30f86a504e2195230fc69d03021a6410b86828c3b188430e81b10ca1159e2ca86230c3e0a9c05c856690ab215c1ee811503c2127442a485783c21eac24e84d50f660eec1e28855907a1302429c7ab08f60422328c309054a1942428c7bd0981159e1808566909f139c29f474b81fa1d2a40ec747075d1f6e07c821c88b307843d582f5093a13542d0881d09821f6c03dc34108b201ec3c3484d801e030a010c0210185212e1cd8722909300a4008484786820f5c22c84ba908b0a941a94025804a210e02b8066908311bc2e544d988f60e6c26c483f864209fa41ec32f066207423abc4a90ead0bee1d3850109ed0bde17b82fb04b520ee1b88464907311c43d0483788821d7241ac2c10155158e18082a700c20d4c29885350646145439c82770ac60b6a2a3c3a7008613842a3483384c60a0a3ffc3050ffd20c61ed84c0904f0cfc40ec7ab093a11e425f881d09811ede18a82bf06c51dc61ed84bc818b088c0624397899e1dc41a94395872e0e5417f474786fa209a2b7c56f06a5199e182843f0f6d167e21f859e8aab125c2aa84ca8ca312143a3835286c30adc1b046498ca219240438666905f0abc1ab482d88b612f22b7c56f0a651cee39d87ce904b0a9c412482b887212122b1c4350ac51e5e0a987969053114c1e7482786f612f2412c0610a61208e24b8760845f007c117451188e21442410c39306fa0dca40fc46d090920761c184648a4f0e0c1fcc3bb06e50fde191827685e30fe41fb8372848b1e243c384bb017e0e1211dc23b05fd031616b852704f500fe296850f05e2121c12280c5035a00fa40dc4410172077434f4819867e1f52230c36f08c1205e1c4822a902b14ec1aa40e38192015201fc03f01c5204e11a828a8fc306c43f047a389d21d8c3d147ef864209da3f6c53b06ad1546119855085430c0415082230fd9130e3f782da83cb128c0f284c290231274407c47509a1203611182d89017147c29c42c7846a0b1a1afc30d06bd202618a82bd06c5201e11084350f0d1ede3db82da900b088405982e289d709dc28b84ea900712a42694801864609d23ffc7cf087e1eda3fec32109911fee23684c88ff311b426547f787d6133a3fac46d0f411fce18b835a8fe310e4396873b05ad1fbe39c853506a9149e28b85268fdb0b6439c853506a51f8e23687cb892e132a3d1c7d1096511a61c4822c88c711a41b584628e6f0c5c1b1433782060cdc0ab456786a61cec16d45638796) (ReplayFast.packedGroup 6 0x65212ec3ad063e06ac17c83cf04aa0974228844f045d0196218806488ef11dc1d48492885b11dc239842f0a4e10b2346c6b90f5e1b02294c0f90f6906a602985290352036c06388488d170fb41e446718dca19c40a086ec8d1303ec3f546678566204a32bc2bd0ab1098e0a7806f0466098a325c06f04c50bce17983f50c4f0cbc407404189be01021acc35910cd00de01b80768127189c049422787d6089c328462b88ea1f4a2b7c30908da0c842b74555860a10e42368554898710e426146278a42146c149462188ea200a2cfc0ff06bd02fe18c833f06b611443088799017e11840ca83ce8b3b03ec3aa45318e5e1eaa271c31f03760382235c46b0ff9136607d817a83a311dc239872e8397115c3e340e7839607440738494894b0dfc246448f86ce0e4c233848c88f30c6c12e438b851203920d1c38b03450a063ab821b036e11e2131c26309c60a02243c46d099d11a626c810882871c6c37781430dcd11861af80d309110fde03083f70a6110fe0d9875a821f08a408743ff8b82088c2e242498452172a087c10f0b9908a6114860b088217e2114c43b087e17ea040c6570102192a087c4390b8900d6064803480b3167402c858681d3092402a40598872167a028c423045101360fd805880230134028801101d2043a1efc3d710590efe1f7881281b3108411440cf81b2033c17f439f86f2188211fc33f047d0db6152835685ef07b425842eb835e1efa170c8590a650b7e1ed87aa857f0c243fa40bb8176081a15ac2eb102908fe11f830e852f06cc3d3429583660bb212dc47103ea11a211fc49d08ea21843bd84ba846f11d443942298ea212944074227850a14ca0d4c0c9009a1cf20c9c33f03230f6c0c5c4a303ce130200dc01b05c505fe1bd83ce82fb05f434086c503161b020bec17d0cfe0614342417d83060644361417b86320d8a01cc03b021600e417f40e384a2038a005c00b000e01520b2c17d02ca05ec0c781750d2905f60be81930dbe05fc36b419382ee064436c417d8d121a2c0bc868c82f70594349817d0d3d05960c9818d02f61c0a071c37f0765037e07d87b8817b04e40d440a781fa1ee203ec0df01c6036a039c073030e05ec38040738d3605bc34b40698c9e08fc3894065832e1ca201ec00700c900ae07c87b70b6a00ac07c805302b200f406380c902ca201c05380ab00d20a4415a80730c0a17bc2fc83010c5501ce18480f900a6056401e80c9018e059405582b50522029c40383530a66146c2db8069052e16c2032c05b0fc5013e2dd83cd0b6d00f607c8529036e014c18e80dd005602cc0d6803d08de16cc33385aa807b03e4027402b81f2014c05e82cd02b20c74015806500c60594247881d00e607b41708341007a0b7c1ff83db023a089c01b807c844f0d0407c80c9103a030402980bd059a0c7411b809704ba13c41b7839502d20ccc42d407d873e18f403e4073844e014c07c8159017a00ac0b28073103a03040328063091e017c3cf82290b6a0a542d8422980a601cc0648529035a0c7411482c104ba0e842da85bb06120d4c29b852d090e120c21d884080e70ad403942298b6a16ec11482630b6108a618483530a6a14dc28a852d04ee0f3441585c8844f014c07c80bd0056059407c80c9009f0734294402b81f2014c05e8159063a201c05382bf0c4e06dc02781df0fc6016c247802b025a0efc1ef822706da13c412d402b805604141c0825a809f014c18e8229009e02fc173846105ed189e07c81590c4d18ae40582968c4f077c10f42bf80a603e40ac80ab056a0afc14880a7100e01a43d288270c4e18942bc862a904f11bc2de85b70b6207e4413403d80a60c7412b825b0582025c1d783990079023e3e6884f011d1d3e3a7848890ef0074423c38102091f061a088470f8212ea0d1c1a310bd1f1e18987c6850b146c3b7828490d302cc434486d88ee11cc1b9874d10d921d61fa8810877b0efc1de81d08ffb0c7c248419f833e215a3c2c49d0f091eae0f787aa8f9b0a9c1ab428384c60a64037828309c7138c3e6477d8682127425d42ed83e61df2142c28505060bb43fe424f88ea093c39b832f084a1342439c4a909a115e62bc84dc901b0d04228878e8fd70b0c39b4303835e080214bc2970fd50b5e18082d681270c0c40640498126012240ec31d103900fe185803e848b0d0412241d9892e0764438c1af0eb51f8e09587e3024921be29983568af31fb42bc486d87560f3a038c2b500e11e7618e82f701c10b1e0ad82c684bf0dcc12f879c836306c43ffc46f0ffd1cee39d872c9017202c1a944d581da09ea269c4d509a511a63b4886b04090b8e17184690f1102ee40a850a816302ec058486b8a0a13a43e84869886a122241ac0ed0cb520ae21d87e08adb15b425a455d8aba14ec1a347dd860a20aa079c2070fba03ca058c0e7016113ae18c84ea8aa30554103428b85e60fd415b832d065e0a2c17c84d085270a4c2a8479f857e152a139c4b5064209ca121c3a3061614b412182ed0f3d13ae161836284d7018427587de84c3098413548339066080a403c15d10691cfe21a850e88b7116c2258372862b0c54158835a8a1f1cfc24243c7878e09a226dc1550415122618684da86c30c943fd42438a5a143c244880704850bce1fa82b706c20bcc1ad467987ce19e2399c26100d21cca433c46f0366))) (q (ReplayFast.packedGroup 6 0x17b212ac47506d212a426883e10b1603ec12a87b70b9217b42f080b901250da606d858a832f065c1eb42038796062a0ccc5670405065e0cb815500fe11d40ff8199063e0ea43c684930ac60da419f84430e5e062a1b4c1550c4207c423a84a909a2100c10385090a9e0da21d4c1ad02c21adc3eb8371817216aa1b4c3e108ea124c1d0841884070cfc22784ba832f11d40ff81990952134416983690406065c0a883a90b1e0dc412a836f08c90ea62ce87550afe058406983c886e30c7c23a858f08ce123c07d85170f6e0ec20cbc62108ea12a42688369063e065c2ce857f03ae06bc1e042038c4211d425484d106d20f840f884af03b6065c0d68151038e080a0cbc4750952134418f878d0926119c2b1837107fa09540cb436986ce0da41fe82550af9066613381bb0aea1e3422383a90331106615484188753055423a887307c218840f883a905e2105614185f0875305541f084148333036c133819788ea21cc1f0862103e2163c0ed81510751036e23a831f0376124c2ba878d01f6136406f82b9065e0cc426887530f2a036c0cc81970786074a250c2eb0afd0f5e2db85b506020d5429c854f0a7e143418f8475100621cc0f883e102a208240d6849307420f5a1e0c80f08ea0d3c24884930e1a1904221844f0ea612e40e183c0893f02e422087a30a0a104a105c0b9035e110410587a30a0912562da85bb0b5611a605c8836882b076c1d441a1861e0a4440883e10b4207c419f849d062e11d43c68415035a20ca0ccc1a103321e32232c37107f911261808355085b14fc286841382a207cc103440383ae076c2e643d782a20a9420c43c981721a421d7c2a5082d0ea610381c7879a141428487630a9e0b2c0e38412870b05441e6857686731ecc08884a684cb09941e442c181f213aa15dc1df09610ab60ef821c811f0184047426b879a0aa413542a38df6084c3884281855a153212ec7ed0a15086e1708346841b10b41e741eb837a14a20e3c4350742145a02ec05d038d07a60118846831b1d3425e418587b6078425e815f01f207ac29481bd03d20d0441d818d085e0aec0c28429009a100a0f4c15f01f207ac0f08529037a063421782bb030a10a426088530942100a0c2c4bd06ce0dbc0c28464831b078425e8529037a03e40af81e903d61d1c1d98185031907a6160802b037a0972014c3d70c221e4401487e90709063e01783910a8d06361b783a908c906260dc882881530f842ef80a90bd1061e1a0849f089212fa0c2c3410307078431f4181826e1b8a0bec31f08ee1d3443687fc8187003400280c282f31e4424841778546088c13d41738776106c2a0407380e615ec347416f800e2132044c75903f60ebc392847b09ad0026044800903d2086c0fd85bd02b616dc0b7815b07ca1b54252874b0c2a013c369416f82b215f42de815b0b6e16d40a4c2af0af104862ca85870a46166a004c149041a02242d5816f02e6061c0be80090929003e2518121022a12f419c81d3092a003c30f417382de1ca4032836b10be06220b8c35f018505be0bb816f0d76060c0c081850d4e068c35e416f82de05cc0b681710d8a1aac0d1868082ef1b0435c868d02ee05e433f81a30d85060e35c86bb030619f20c3c17d10ae063436086ab030e1a020c6c18f0d52063433f418f8302060c33d418983120a040c781850d510a0636181810d59085618487e083930dac08241498112077c10d40898ab606dc107821502b21b1c32e84a908d20224358813f02921acc335811303921abc140814b82ea1afa044c1590b26083c10a86c70d961ac409f814b02921acc36a866b022a196c076868701aa193404487bb0d99158e254875289a712a426943238ef61a4a077c2d5064603ba28cc2a70ca202e429a84e90ac513b603084ed0a3220043ef4693863611d43f3407780620a2404d805b00ed040e1bb81028867110c219468b867e1fc2341c31b04ad191e22f87888af71b740b886da86fb0c441be845509191576184843b0aba1f821bec37f06fa1e1a2bbc7c5096915d623a83170f1a0df4249456d90961b9a15ac2050ed20ad4285404182ae010427d456b859e2082293c2cf0a4d0fe61c982cf06f60fe22abc02d010a010a252c36706d20fea04ec2130d0602742528101051607f2252c09d042605820e4c00d001e01d20e3c1c9038d025e00980890085015e1158817094900de02b8097051200da01ec0570079129e253868a8a2f11d42ab43c7812e00921dfc265077d017602e83c6848b0c4c122408f854e023a135c26b06460c842b687de84d7018413b826b0a2e0c942b584b4871f1a4403286f086f30de41c7451d81f613aa14dc51d0aea0a6a28dc1db0ecd0a4e0fa81db0eda15ec2868782850b0a1443740a9860e0a4c28d80a88ac7158c03081d501ed130e0fa87f6815314cc054439588ae0e5223cc30909850e56189847886530ca4195839486730cc419c43d9894621421e9c3d907a5155e18b848c8a97087c04c88628a3f020c32344cd8daa18f4358436382a20d8a13fc47103f209fa1f1c5770a3e0a4a14dc23305360f8c41f87fa850f0a1c07244898586152a23cc0c105cd10fe28284e90ebd0e2624b843e86c7155c26642f9856e0d8a117c3170f620af41d68773067a0f3c17c822e84ab0ae426c422f84aa11e41c4822e832b156424486a50052) (q (ReplayFast.packedGroup 6 0x21a416540bb8a0a0c94274876301761d3a062c3ef02220992054c29f07d60a12014c0070b71007e0f782ec800f001c01480a90b66007c06c8451086a146c2dd401f81b211442ac82b705220cf43d8801f0d120364222845501b603142f382630be5036e06281ba81b3065423083ce818b1de411b40a9805202a419e81cb01b2031405f820a818b0cf423a84a9018a0df406f84d1088a0da42c540d981b2036c05f833d0396183c201816681b7036419e81cb095e070406f81ba81b303142228475067a12a426883e1021a037c1be80d90b1e0bc40aa841481b31564148833d039618840f8810d0806037c18b81290a0a154425040c588c21e32054c0290152001c2ce85870bee055406285fd03ea20642e281d710e20c9403080f2818b16742c38155062e11d4408849d04ce06641f085c503ae068422182f1050617a2054c029000e17dc2fd81db0152059c2fe40a98bee076c23a80c50b8a12a431081af09a207c410283e103b602a2062c5f703b6036c1358586815305440e34029823e0314054845106221f241a0879b0f3200a425187c08153047c062800705be17d42e281af03ae02a42fe847103ea06ac10285870a06142c3b7853b099e0d5c1f0829102ba0f6c21540a9902221d419180a8818b047c00381c303b207a40628799016603642d540c5821a173c30482a503e603120f4c10d0f3202cc2e380d90c050436308879908a20c44166834f08ea20443be845d091a0334123810c83b3070c0f485f50bfa07d40ec41e9838616840f885f503b317dc2e282a50189070e17285b2837716442c781d90afd047e0f481c3023e06ec11584030b7a18cc2dd85ab092e06bc15a422b8b8e18040ec8602837706ec31081f1046e0fc41f684030b6a16ac0d782050a1614ec1aa83070b5e1a4c222845506e506ee0dd84f8823f07a408f85b48417172430481d90c0d047e08f85b6818b03141ab41ef8a1614ec1b6411f8806047a0f4c1c3003f115c0dd8749003d070e00385b28383076c13541bf8a0a0c9427487de803f115c06083950376138c00f83ce83571ddc3e6419781ca01bc33c412989d214543b182cb086a0f3425a82730fa208842a1411f854a09742094101879a0eba062c77505d502ee05980f680430cc43c94007800e16e2007c2b3077e08e422d4007800e003c01040638222018a010c1290b55003e003800f017600840ed82df0b75008616f85bb037608bc169851b086a0f3c2d783ab044608ac01040bb801e001c16f80bb03b616ea05dc1f705be16ec0dd85b5060215943d0843508d5001e00385bc8043078c389400f800e00840cb800f1032182409485c8801f00840cb8007023e02ec40c811f07ca040425181f7067e0c3c0ff81fd001e1c740ea80e5097e130413e843507960312080c59d0201047e2ce811f0b21065e2db85b50e5a14cc3b7800709ba16f20b3c4dd0e8a104a062c2910b86018406282b10b81003e0aa807f03ce1bec0078780823f206408f81d70b9d047e251815510320cfc3aa85cf0172079c0c584bf0df61a8408f84430e521dfa080c591025215fa06bc4a308e6059c2194021804216ea05dc0b901ad008601080070176162c14986088043040405d80070b2200840ed81970b9d008600381ff03fa076c0f9802081af075c06b41a58fa21322041c0b90105065e0aa820a81af05440fb80d710d6081a094c0b901b3075c09440bb81b202ea080c49703b6035a06cc00701f607fc0fe81f30d9502ee00380bb03b6183c300872d0a661dbc26e80d8817702ec05c8101025306bc12d4101820211a4396842d0c610406316849f0c5d02ee08085cf0b8e172418080ba820303640ff81fd020207d401041018892180a06cc5ff0c12181c0fa8622817705440fb80ba81af0f940fb83628127079c3b8408388821e8a03ec2d504f1014602881ef10620f6c1ef832d0ef20ce443940578446178a003c0070b710146225878a8043078c38840198aa60f543d94007832e001c29e84a9101e0fc41f082f30a3a11d41a780210a2e06ac00c83cb0a4e218439b80d7019e08c40288259044215f42d882990a2500660cb80070a7a12a4407802108ea06ac28b82f3047e0f8400c814d049e109406b805680e715fc14185c280af11d40d581ad086a18840f8805104b2088420182010a0a1ce41b882dc8033001c0cb853d0952008440782f307c210bc15e805080170064005806680a316ac05c85b1012616ba010c2f301b20d3c23a831f05a614f4254880f07e20eb43a882cf0476015c0288255047e1474310807d0c7a1e3421881010382008443281a300e606bc2d5407380f201cc2d580b90ca61994041857c80e7197c37982710de900861698129004201cc2d541018806040438281a50dcd0406385870704da1c22003c1970a7a0c7c23a800700fa12343bd849480fb12a440786210916106c211862b037e0714031c12703d204aa003c53d05a612a4407847507ea0fc41f68621069e05f420181ab0846106c1d587730ffa0c7c0ff817d0ad6018c08086c703860d0c12f8269000e05bc03e423b801a031c11d40638686017418181c304be09a40038063020a04a2181c12710ca04aa12ac4270836189c3f9419787ae065c1d4862103e209542e480b903ae053c21f8302875306ec3c6857504aa111c23a887306d30f84178814f0506) (ReplayFast.packedGroup 6 0xbc09c871b08421c54046815709f613cc1bc86e103160554330809f8232043a04ac0e301b100960988670802f00943738661012a039438c80170dc2044c37781410cea027c0774017800a005c1cf84f502b2138430d8619014a193c05180ee814b01fc017804305560292072c0950dce058407980090e22085c0b14095804a1984002815d02b602ea012c115004a1b9c377809501c9009601286e70dde03cc0a84025822a050c21287190dce1bbc38a826d02821c4c0ae80250ce906061c08724826304c4337812f0cd904c6098818083170e4c1c083b282cf023419b4163834e1c320aac23d09be09c404b871304961c520a8c13f0e21053e08b8142825318dc33a409981321b1a04dc031013502f612980bc823f01dc086410f825e1bba086c1370ce902f6210810a806f1bec08c86ef00a21bec08c86ef025e1b9c01b80bc8137026c02a410b87261f92052c0a50e29040e09e871a81f7051c38d40a5814a1b1a07bc0bd0ddd03ce0b08213001103c61388713049a03be137871481cb050433a40df8e2a03661368712819716a438940bf85120f0a02bc0570bf1027604e8674803304bc0988133003102f6099871a817701842c0408385461b1a03ec0f9043d01ee38688550e2101ce0d4825680a304c433a4029842e1b1a00fc01f005216d201fc3eb053201bc3d64029800a0d2c19f8029062e1d543a585bf017e175405c84a303ce062c25f86450d420f741ea80d301961e443ec874c80531d2c00285bf0e9600142ee85d908da064c2eb83e50052175405c87cf0a4214ac3b784ef034900a6002874b0326175c0f385dd0bb20c6419f805106ba0a4401485d30d160ae42e8858103f20a02014c5dd0bae0f9418c827d01ca190c01f85d10f3e00a42c0403f88da0d241d1829b046600fa028c0050e9603ec2ee85d70b02054c0fe81f902c21be2014c27d00de01e40728672803f16d4014801f000a176c2ee85bf0bb211c40fc87cb0ae61d8c04185610baa10d406c401f803e00a60ef80fd0d8d007e00285db0bba16fc21d81f90ec9006638d856d0ce9001e15f85bc800b001c00280290366007c2db40078032131c0038005017614fc28685370a5a14cc3b784ff00520c240ff81f7036607f410282bf090e207c0ea85bb086a0f6c0f287bd02c606cc05e8208803316f400c800703b601442dd40078032075c00280bb0a7e143429b852d00520c2400381b308062104242843501260a542e440198032001600285b4803302ec29f850d052e00a2002c0290366001408f8018800b0c6400c802908da01ec19f8073000a12ac07d85e106ba0ae408685ec800b01cc00c858b025200142d9807b095e053c03e4073832601ea00cc07b067e037c03d80190326053c0a8858a803307cc03d81e700520064182807301de166a039c07b03ce00a400c830500e603be3c2843508de06cc287407380e6006403d819300520c1419f846f0366143c10484350a0a0794274851507960184078827701de09ea078c2a90c1101ce03d81e7005200641828073000e03c43c2884103661cfa078c0730b9d01f603081f500520c14236850f0e82082421b85030a0a1dbc27485150ed6121c1928321077201f43e1407b8b76076c00c802908720c140ca4073805206d400287ff0b6500662d9800580320014172833d00e6075c06f857e80e700640148005036603dc186833d06b6037c14881510826141c28482430a9e160c18a858507ce080c20b401981ee00a400282e503660cf418680190d3203ca00cc0f702aa01fc00284a305ca0c3419e807b01e207540eb84c1030e00641f082f100e503c6186833d005206cc07840f381e6173a07bc00505ca03dc2b885c903ae0cf4255858b005206cc18680f1829e0d6c0f9829101e103de00284a3048a10d408182e503e603da081c193000903de01485c90bc20bac185835880bb017412440db802a040a060c2b3077d02ee1a38028800f11fc003408180b6152a02ec47f021d0016002835e8037192404080850a3d001600d80db01ee163c02e80c10c6a0cf43e384350036001401481b3029e07dc110802908da082428185050a0e1dbc28a852d0ff2133c2418321093201841dc827880bb006c06d80f70b1e006c2e684030052001443881bf0a5d0016002860f0037036c07b800502ce02ec0144005800a036c2ac82c30522195c145858f0be2098c2f2400581b6068419e87c708be1134186865701820b8c3bc801b0356076c166800505160d2c02e887305fa11ec070810b0336050a0d5c30d067a191c26941a181b6195c2ac82c30052076c18681a103660a4419e814f03e603c20d0c0290afe160c21d830b10ce157c28681f30941066633a81370df5036e06d86070052036c07d858b0177076c0a781f3052e018405d419590ce157c286829681e7075c079416783b600a41c4859081b703ec06d81670b1e0554060863504420cf43e38435005211bc0d981950bca0aa403081f305da143c282850905d21454272864b04ea1cc439985f0832b06cc2378155086a0c2c0f9850e82cf03ec014858f067a0c3420181b301e504a60d98028823f1a6401440f180c203c4100410d87d60f8c26140db83e6076c06d40f781f61222079c0610552136c078c5050a1613a4276880501ed02ee05d80f281b705441c28207064a1414274876301e2)))) (q (q (ReplayFast.packedGroup 6 0x542d7405187421e72023c5b3060200841aa85350a72153c28a804702a6017c028814900d208d402d406980fe01e40cb85f280bf00842d9830106aa14d402385150029016e1578061079a0404047827707c20982028c5e702921782024c2b300d5011e2888608806305242de40258c0e052430740218b6601b401880210afe1cec2c64021806216cc036857f0eb21644234858f004202e415081bd0b0605f4060827f0b0900862d9806d006215fc05c87590b220c042c588230b1e078418f81bd08e2011c3ae8435097a008424883bd004a1e42023c30103e20122018c06d0b660c040288047030a118c02e8069006202e40ee876105b60c9429587390a4a13bc29a856901ea0d4c13784b680630614034815f0062173c0fd871f08021bfc31e81350dd500c601885ca808f01442d9805b00be06c402686050c1a00ac02385e280bf16cc02d80b900da014407c830108c6017416d852b0e7213bc29a8353052201a43b0832503ba03d40ef81590d3e017c10f80d5015501a6034860a80b701b42d5405180a2077c0f5405180a2014e0de805a80a31d6403685b30602014430485cf0c1e02e422082db0e7214d44224051837a0c7c02885cd0c0e02e4238830107ca07e426e83970ae60a4414e82ab0e7217c42f282d900a608d4110868280a303e41808823092e172423883e503f201441cb4031892e00c2036c57d01f206dc34e406b8ee60eb410640698362173202dc0f906750156112843d05ad0146148822d053a17042e18053046a01c4039404b83f21fe2024c2a507ca0e5a023c2e106a1011614f806f044d010e03780a8807310d41e84037906a1a1a018c3470a6a1d8c01884b2802f005c2d9402f87e60fbc0c6400382a6023c017806d00d6000c0224031868e14d41a2847901d6011a014c001069a1b9c3888135005100be1538090805300a437d402d895a031200cc2d10475005e1808510800b00142d6401580c20f340bb40138a2a1d8c1394001802a05340098001022e1bbc00b884b00321c6a00bc001002a045c377867501f618f40094015802604a400b86fb0c9e040c042802d080a0014000841d08361c5400a8716802f1bec32780170e2e004c000802f10961c6c20580310e2a090409986ef0236047437082fb0cc100c6009802f0df6193c00b8717006201fc0438661078e0b2418e828e80631bec000884b0e36102c00281330dde046c01886e0805f1bec33a81030df619d4009800107760e6c09d804907f5005e0098399005e1c8c38d80170ce900be01c800080270004009802f083e053a017c6e70df600dc373864f00261bec0218717080a00bc0028001083a1c54046824102ae04bc27d86ef09be047402540438002106c01b40138dce010c0a68001022e004c37740438dce1bec01b86e70332193c37d802f000a010c38b80510e2a023420880158482055c177801480a304d4024838a808700041bd808902e5005600080970086198400a81230dc1012e04b8660809307ec3884039873213c41bd83b106360eec1fc86550f2200e2020c74d02f100c61bb8015066d00961c1817e802f04f437d4001802e1bec000863d0e3604f40944017800218f400b87190e3600940188717080e056c08a866100c205642ca40318c720002012c71b0002005c38c8025000a186c08a815d01761982012c4070c721c5a00cc009028a0a8a00bc6ef0002005c37d80191096014200cc01701ee1bea00bc0010c7a1bbc38d86c7028a051c04e8710802704fc0414001802e1c6437386fb0032000438b8013004a00740188661008204dc33a80f10135010637d86610e32103438a808b026e165404c867480631bec38b80190026027c012c6fb025a04dc30e867480271bec38c840d000a186c1ba83910c9e009409c871b013e1984095808700260f1409b818f0cea09040348715071a0e2c3d98756804b193c38c83750df6103400286e1014600540b387148003005c37380190df61c6400280410002193c01888770092186c0dc8025025602040864025823218740124049881e102438a80bd0e3500c6000864f0e321bec09680310e2a094c050800a8063012412880d88003006437d87190062000438a81390e36042c1258713013e09c43304001800a103c046813902ae1c6c27d810b09be08f400040318e321bec0938031047a04e438d83930e860dfc389826d0e2a02fc08640418e320ed4020864f10ba094406f4041876a08f437d8031030200de09c871a806300bc37d87190dc2049c00a837909ea138409c80430aae1c6c0468675072602fc38a40198df61c64202803708fe00c438b842f08520e441ba8137074a19d428084fd003201dc08740198df60e44002864f0146006437781190cc2021c0ab40318df61c6400283ad0082193c04a812d0256007443b81370cea00c402d80550162012a04ac6fb009301240864041875a101409c871b08421c54046815709f613cc1bc826d01961b8201bc6fb012a10bc2148041014a00dc08f812a814b1bec08f81268083101404a8717085e0e4437d80a30c9e00bc00280a50cc2021c0098040814b027c37d40a38c9e1c641ba86fb000a1b8400a80db066e13dc09680850a0219d41d383c700d1025637d8719000a028c32780a508421c5438c83930129029637d842b04a604dc33a809b0092007409640a3880a) (q (ReplayFast.packedGroup 5 0xbfa005c029063201441af84630b66083c0fd81f103be004c40482f900f2002c02a816f0e4e006c0968059079616642cb87a90b35015623185ab103616ea005c0d5001604940e281650b55004e1af8013016603540b780c30e4e011c00d85990242165a009c0130b55014600482ac808f00f403a4045839205a2006c109020e0dbc0068168805300a40db8045005206dc0e685bd0b561cd42dd4045808e007a014c1b7008a1d640fd81df0c52185c0ee8028809706c430940478b8e07743004045836e16ec2d5855d0b6900ce09b86fc80431a1436280ed0cb1005e36380130d5e02b40a540138d8e210c343401188b2185a007c061054e14541fb87630a2a1fbc2a4851501660b9c11084d50025000e00785b3060200841aa85350e721454299876f0022000c00b804d00661f3c23785cf008607e415380610b861fe4267856f0fde0f8439583cb07fe060c1968666806714642e5400f801e004402685bc801f06dc0088003001e11b42d9830106aa14dc29685330ede0a341ed82f702b610d40f884810c76133a007c011002e013430680110006078c2d9830100420d5429a85150a661dbc00b804308e207e415380610bde132c19087ef0e560f2c02b8183097a0cb400740038b660c040108017002201341aa85330ede000c01986050c122094192804a806700842d983010006005c008804d007200cc2de40038b660c040108017002201341aa85350e7214dc29685150a661dbc00186050c1211bc0fc82a700c201543fc84cf0ade126c24c83e90e560d9416a82230a8a0e9c2404003802201342d9830100420d5400b80b5016e14e42a7853f09ce00e400185bc80730524306403386aa14cc3b783e506c22092001c2af0f2e0e8c0014017802216cc00b81e1063e06f401c80b9006500e600b8011037a0b7c02680210b660c041aa85350e72024c0ad843505ae173c1ff80450092170a019c0390eb900963fe81d10979005e00885b3004214640108011009a005c00ac0150b91005e0de831f01ae114c0c487d50e920ca429840118b6600440b580b9002e01743ae4017802e16cc00880b902d61d7421a831f037a11dc24883cf08e60eac1e9837302b6077c03140178b66004405c802108d21d7411487590049004600885cd0b660c041aa85370a5a004400b85cf03f61d6423185cb00ba21043ab84790fba1c7c17a82fd08f602cc0d681a701c200cc37540158292173a008c5bb036e078c00882c70b660c0428885bc802316dc2d98301008e0d5429b852d002a1d6425481fb016206dc0f18301002216e423c84390fb611bc059822100a2120200ac0210b660c041aa85350a2a) (ReplayFast.packedGroup 4 0x4638786f6801b0004163400b83be0026004821f0003006c005800d03be06dc3a580f9002221940cf81a3003a00dc0004011837a002c00681850e9603e401581b703be00640c383b50da2005c008401b80161e3c1a0833f001a014c0db80198b66000c0258624801b06dc005800d041e004c0ef84a301ce045c10b8013094601340ef84c107b20d0441e8065022a000c01b801e8027077c3c784c5097900360ef800d007a002c02681ad064e1974431807b00ce1f8c009811b003208440e2864d0d6e196c35786bf010e05d42c94019843a198c06980ed0d45003600581df0946013400682110d6e19ac09e81370999003632e8019021218f401d800d073a073c19a8333019e19a435a813d0d91006632e867700661ba2009c4bd033e04b2005c1bd0052002c07f859f036e00ac160846300ba0edc1da86ce801700a407e81bd036e00a4028835f0b66083c0fd81f10696077c0d684630632029c0bd832b0016004c01080cd02de030c393819d004e011c00d836706d60e1c1c0817100b211f417f802310120be400c4023850e1c842d385a50aaa168a010c029069601440fd831902f6029c195800b00260cc4197835f08c6083c0ef80dd0192031c02380210232008c02281d28043006c02c80208027034400e810506ce0dac23e803501d2))) (q (ReplayFast.packedGroup 3 0xe3a009c31f094607b400082190026039c2278111022e1e44020818307b2124c05783288023001c3a5800d00321622007c1f902a60042006c00f000e0034001834105ca064400d80030682064400b80150f1e1f3421a85370a5a085200dc58d0b16086c2c84019800e07b4000802508a2000a007c0070e9616d2004c00703da0022006c04d000d002e0fc803e800f16ec00580fd001e001c006815b000216d42be82bb03e216f441c8043060e16c402485ae800f003c00685b50cba001c2dc400f8b76002c07e85b50afa16dc01887590b6a15f42db85b9000620bc18483130a6a013c007400d83be003200bc0390c09) (q (ReplayFast.packedGroup 2 0xc0ac800100f9000e003874b001a001c4068759002207b4000800902b60f6c001800f0c0611c4017800b0bd5003e1ed842b08520eb4162802d02f9002600680070012114c003800d03da00040124009801a001c40685b30eb2004400481ed0002004c10980030bfe009430185c7003e054c00780b902da) (ReplayFast.packedGroup 0 0x503be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13125 : (runProg 6 (evenMask 217) (s13125,get4 s13125 0) p13125).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h22 h23 h27 h38 h64 h76 h78 h79 h84 h87 h93 h102 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4189 u15 15) u20 20) u79 79) u84 84)
  have u81 := (R (R (R (R Z4190 u15 15) u20 20) u79 79) u84 84)
  have u33 := (R (R (R (R Z4191 u15 15) u20 20) u79 79) u84 84)
  have u97 := (R (R (R (R Z4192 u15 15) u20 20) u79 79) u84 84)
  have u14 := (R (R (R (R (R Z5057 u15 15) u20 20) u78 78) u79 79) u84 84)
  have u86 := (R (R (R (R (R Z5193 u15 15) u20 20) u22 22) u79 79) u84 84)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s13125 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1646 u16 16),(R Z2838 u87 87),(R (R Z5305 u15 15) u79 79)⟩,⟨Z354,Z2018,(R Z3073 u64 64),(R Z7179 u16 16)⟩,⟨(R (R Z827 u78 78) u79 79),(R u43 Z2243 43),Z3613,(R (R Z7696 u64 64) u128 128)⟩,⟨Z1318,(R u113 Z2552 113),(R (R Z4774 u15 15) u79 79),Z1318⟩⟩,⟨⟨(R u65 Z66 65),Z1731,Z2872,(R (R Z5405 u20 20) u84 84)⟩,⟨Z392,(R u38 Z2060 38),(R u109 Z3139 109),(R (R Z7264 u64 64) u128 128)⟩,⟨(R u86 Z1137 86),(R u45 Z2309 45),Z3707,(R (R Z7848 u64 64) u128 128)⟩,⟨Z1352,Z2628,Z4891,Z1352⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1856,Z2965,(R (R Z6566 u64 64) u128 128)⟩,⟨(R u76 Z501 76),Z2094,(R Z3208 u128 128),(R Z7353 u16 16)⟩,⟨(R u23 Z1160 23),(R u109 Z2361 109),Z3765,(R u23 Z1160 23)⟩,⟨(R u93 Z1494 93),(R u113 Z2718 113),(R (R Z5238 u15 15) u79 79),(R u93 Z1494 93)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z1890,Z2994,(R (R Z7008 u64 64) u128 128)⟩,⟨(R u76 Z615 76),Z2202,Z3357,(R (R Z7460 u64 64) u128 128)⟩,⟨(R (R Z1252 u84 84) u87 87),(R Z2485 u128 128),Z3866,(R (R Z1252 u84 84) u87 87)⟩,⟨(R u93 Z1549 93),Z2787,(R (R Z5281 u15 15) u79 79),(R u93 Z1549 93)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1650 u16 16) u64 64),Z2844,(R (R Z5309 u15 15) u79 79)⟩,⟨Z366,Z2032,(R Z3078 u64 64),Z7191⟩,⟨(R (R (R (R Z984 u81 81) u84 84) u87 87) u91 91),(R u43 Z2248 43),Z3617,Z7735⟩,⟨Z1322,(R u113 Z2556 113),(R (R Z4779 u15 15) u79 79),Z1322⟩⟩,⟨⟨(R u65 Z70 65),Z1772,(R Z2888 u128 128),(R (R Z5415 u20 20) u84 84)⟩,⟨Z404,(R u38 Z2065 38),(R u109 (R u93 Z3147 93) 109),(R Z7297 u16 16)⟩,⟨(R u86 Z1144 86),(R u109 Z2313 109),Z3713,(R u86 Z1144 86)⟩,⟨(R u27 Z1381 27),Z2659,Z4901,(R u27 Z1381 27)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z1870,Z2978,(R Z6732 u16 16)⟩,⟨(R u107 (R u76 Z547 76) 107),(R Z2101 u102 102),(R Z3232 u64 64),(R Z7374 u16 16)⟩,⟨(R u23 Z1165 23),(R u45 (R u43 Z2394 43) 45),Z3800,(R u23 Z1165 23)⟩,⟨(R u93 Z1507 93),Z2731,(R (R Z5243 u15 15) u79 79),(R u93 Z1507 93)⟩⟩,⟨⟨Z300,(R (R Z1939 u97 97) u102 102),Z2998,(R Z7060 u16 16)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u43 Z2212 43),Z3452,(R (R Z7545 u64 64) u128 128)⟩,⟨(R (R Z1304 u81 81) u91 91),(R u113 Z2507 113),Z3876,(R (R Z1304 u81 81) u91 91)⟩,⟨(R u86 Z1556 86),(R u23 Z2805 23),(R (R Z5292 u15 15) u79 79),(R u86 Z1556 86)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1657,Z2859,(R (R Z5343 u20 20) u84 84)⟩,⟨(R Z379 u16 16),Z2049,(R Z3101 u128 128),(R (R Z7237 u64 64) u128 128)⟩,⟨(R u93 (R u86 Z1077 86) 93),(R u107 Z2271 107),Z3654,(R (R Z7775 u64 64) u128 128)⟩,⟨Z1326,(R u49 Z2579 49),(R (R Z4783 u15 15) u79 79),Z1326⟩⟩,⟨⟨(R u65 Z115 65),Z1784,(R u113 Z2928 113),Z5871⟩,⟨Z455,Z2080,(R (R Z3179 u46 46) u64 64),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1151 23),(R u109 Z2317 109),Z3756,(R u23 Z1151 23)⟩,⟨(R u27 Z1417 27),(R Z2677 u84 84),(R (R (R (R Z5201 u15 15) u20 20) u79 79) u84 84),(R u27 Z1417 27)⟩⟩,⟨⟨(R u76 Z182 76),Z1879,Z2984,(R Z6885 u16 16)⟩,⟨(R u76 Z599 76),(R u109 (R u107 Z2141 107) 109),(R Z3258 u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1210 23),(R (R Z2456 u46 46) u64 64),Z3830,(R u23 Z1210 23)⟩,⟨(R u93 Z1516 93),Z2762,(R (R Z5268 u15 15) u79 79),(R u93 Z1516 93)⟩⟩,⟨⟨Z330,(R u38 Z1962 38),(R u43 (R u27 Z3018 27) 43),Z7109⟩,⟨(R (R (R u14 Z694 14) u16 16) u46 46),(R u43 Z2225 43),Z3489,(R (R Z7642 u64 64) u128 128)⟩,⟨Z1310,(R u113 Z2515 113),Z3881,Z1310⟩,⟨Z1572,Z2818,(R (R Z5296 u15 15) u79 79),Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1673 u128 128),(R Z2865 u64 64),(R (R Z5377 u20 20) u84 84)⟩,⟨Z384,(R u38 Z2053 38),(R u45 Z3117 45),Z7253⟩,⟨(R u86 Z1127 86),(R u107 (R u76 Z2275 76) 107),Z3677,(R (R Z7793 u64 64) u128 128)⟩,⟨Z1345,(R u113 Z2605 113),(R (R Z4797 u20 20) u84 84),Z1345⟩⟩,⟨⟨(R u65 Z128 65),(R u107 Z1827 107),Z2958,Z6352⟩,⟨(R u14 Z478 14),Z2084,Z3203,(R Z7343 u16 16)⟩,⟨(R u23 Z1155 23),(R u109 Z2327 109),Z3761,(R u23 Z1155 23)⟩,⟨Z1452,(R u49 Z2682 49),(R (R (R (R Z5205 u15 15) u20 20) u79 79) u84 84),Z1452⟩⟩,⟨⟨(R u65 Z226 65),Z1886,Z2989,(R Z6930 u16 16)⟩,⟨(R u76 Z610 76),(R Z2177 u46 46),Z3263,Z7442⟩,⟨(R u86 Z1241 86),Z2479,Z3860,(R u86 Z1241 86)⟩,⟨Z1532,(R u86 Z2773 86),(R (R Z5274 u15 15) u79 79),Z1532⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R u38 Z1968 38) u46 46),(R u107 Z3037 107),(R (R Z7171 u64 64) u128 128)⟩,⟨(R u76 Z820 76),(R u107 Z2238 107),Z3546,Z7652⟩,⟨Z1314,(R u49 Z2529 49),Z3885,Z1314⟩,⟨(R u27 (R u23 Z1590 23) 27),Z2830,(R (R Z5300 u15 15) u79 79),(R u27 (R u23 Z1590 23) 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z1647 u64 64),(R Z2839 u87 87),(R (R Z5306 u15 15) u79 79)⟩,⟨Z356,Z2020,(R Z3074 u64 64),(R Z7184 u16 16)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R u43 Z2244 43),Z3614,Z7703⟩,⟨Z1319,(R u113 Z2553 113),(R (R Z4775 u15 15) u79 79),Z1319⟩⟩,⟨⟨(R u65 Z67 65),(R u38 Z1742 38),Z2873,(R (R Z5408 u20 20) u84 84)⟩,⟨Z398,(R u38 Z2061 38),(R u109 (R u93 Z3141 93) 109),(R (R Z7271 u64 64) u128 128)⟩,⟨(R u86 Z1140 86),(R u45 Z2310 45),Z3708,(R (R Z7851 u64 64) u128 128)⟩,⟨Z1353,Z2645,Z4898,Z1353⟩⟩,⟨⟨(R Z164 u20 20),Z1858,Z2973,Z6589⟩,⟨(R Z510 u78 78),Z2095,Z3209,(R Z7360 u16 16)⟩,⟨(R u23 Z1161 23),(R (R Z2381 u78 78) u102 102),Z3767,(R u23 Z1161 23)⟩,⟨(R u93 Z1495 93),(R u113 Z2719 113),(R (R Z5240 u15 15) u79 79),(R u93 Z1495 93)⟩⟩,⟨⟨(R u86 Z276 86),(R u45 (R u38 Z1892 38) 45),Z2995,(R (R Z7015 u64 64) u128 128)⟩,⟨(R u76 Z616 76),Z2203,Z3392,Z7492⟩,⟨Z1254,(R Z2486 u128 128),Z3868,Z1254⟩,⟨(R u93 (R u86 Z1550 86) 93),Z2795,(R (R Z5282 u15 15) u79 79),(R u93 (R u86 Z1550 86) 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z1651 u16 16) u64 64),Z2847,(R (R Z5310 u15 15) u79 79)⟩,⟨Z369,Z2043,Z3093,Z7193⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R u43 Z2250 43),Z3618,Z7737⟩,⟨Z1323,(R u113 Z2557 113),(R (R Z4780 u15 15) u79 79),Z1323⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1778 u97 97) u102 102),(R Z2890 u128 128),(R (R Z5416 u20 20) u84 84)⟩,⟨Z405,Z2066,(R u109 (R u93 Z3150 93) 109),(R Z7298 u16 16)⟩,⟨(R u86 Z1145 86),(R u109 Z2314 109),Z3715,(R u86 Z1145 86)⟩,⟨(R u27 Z1382 27),Z2665,(R (R (R (R Z5195 u15 15) u20 20) u79 79) u84 84),(R u27 Z1382 27)⟩⟩,⟨⟨(R u76 Z172 76),Z1875,Z2979,(R Z6767 u16 16)⟩,⟨(R u76 Z592 76),(R u45 (R u43 Z2103 43) 45),(R Z3234 u64 64),(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1166 23),(R u109 (R u107 Z2409 107) 109),Z3810,(R u23 Z1166 23)⟩,⟨(R u93 Z1513 93),Z2734,(R (R Z5244 u15 15) u79 79),(R u93 Z1513 93)⟩⟩,⟨⟨(R u23 Z303 23),(R u38 Z1949 38),Z2999,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R u14 Z677 14),(R u43 Z2213 43),Z3455,(R (R Z7566 u64 64) u128 128)⟩,⟨Z1307,(R u113 Z2508 113),Z3877,Z1307⟩,⟨Z1558,(R u23 Z2807 23),(R (R Z5293 u15 15) u79 79),Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1659,(R Z2862 u64 64),(R (R Z5347 u20 20) u84 84)⟩,⟨Z380,(R u38 Z2050 38),(R Z3103 u128 128),Z7239⟩,⟨(R u86 Z1122 86),(R u107 (R u76 Z2272 76) 107),Z3671,(R (R Z7781 u64 64) u128 128)⟩,⟨Z1327,(R u113 Z2602 113),(R (R Z4786 u20 20) u84 84),Z1327⟩⟩,⟨⟨(R u65 Z117 65),(R u43 Z1789 43),Z2942,Z6120⟩,⟨Z459,Z2081,(R (R Z3181 u46 46) u64 64),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1152 23),(R u109 Z2321 109),Z3758,(R u23 Z1152 23)⟩,⟨(R u27 Z1420 27),(R Z2678 u84 84),(R (R (R (R Z5202 u15 15) u20 20) u79 79) u84 84),(R u27 Z1420 27)⟩⟩,⟨⟨(R u76 Z185 76),Z1882,Z2985,Z6907⟩,⟨(R u76 Z603 76),Z2155,(R Z3260 u128 128),(R (R (R Z7394 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1211 23),(R (R Z2457 u16 16) u46 46),Z3854,(R u23 Z1211 23)⟩,⟨(R u93 Z1517 93),(R u86 Z2764 86),(R (R Z5270 u15 15) u79 79),(R u93 Z1517 93)⟩⟩,⟨⟨Z333,(R (R u38 Z1964 38) u46 46),(R u107 Z3028 107),Z7142⟩,⟨(R (R (R u14 Z695 14) u16 16) u46 46),(R u107 Z2228 107),Z3491,Z7645⟩,⟨Z1311,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3882,Z1311⟩,⟨(R u27 (R u23 Z1577 23) 27),Z2819,(R (R Z5297 u15 15) u79 79),(R u27 (R u23 Z1577 23) 27)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1674 u128 128),Z2867,(R (R Z5378 u20 20) u84 84)⟩,⟨Z386,Z2055,(R u45 Z3119 45),(R (R Z7256 u64 64) u128 128)⟩,⟨(R u86 Z1128 86),(R u107 Z2276 107),Z3680,(R (R Z7795 u64 64) u128 128)⟩,⟨Z1346,(R u113 Z2614 113),(R (R Z4798 u20 20) u84 84),Z1346⟩⟩,⟨⟨(R u65 Z130 65),(R Z1833 u97 97),Z2959,Z6404⟩,⟨(R u76 Z488 76),Z2085,(R Z3205 u128 128),(R Z7344 u16 16)⟩,⟨(R u23 Z1156 23),(R u109 Z2328 109),Z3762,(R u23 Z1156 23)⟩,⟨(R u76 Z1455 76),(R u113 Z2708 113),(R (R (R (R Z5206 u15 15) u20 20) u79 79) u84 84),(R u76 Z1455 76)⟩⟩,⟨⟨(R u65 Z232 65),Z1887,Z2990,(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R u76 Z612 76),(R Z2178 u46 46),Z3319,(R (R Z7443 u64 64) u128 128)⟩,⟨(R u86 Z1242 86),(R Z2482 u128 128),Z3861,(R u86 Z1242 86)⟩,⟨(R u14 Z1535 14),(R u86 Z2775 86),(R (R Z5275 u15 15) u79 79),(R u14 Z1535 14)⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R u38 Z1969 38) u46 46),(R u107 Z3042 107),(R Z7173 u16 16)⟩,⟨(R u76 Z821 76),(R u107 Z2239 107),Z3547,(R (R Z7659 u64 64) u128 128)⟩,⟨Z1315,(R u113 Z2549 113),Z3886,Z1315⟩,⟨(R u93 Z1602 93),(R Z2835 u87 87),(R (R Z5301 u15 15) u79 79),(R u93 Z1602 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1648 u16 16) u64 64),Z2840,(R (R Z5307 u15 15) u79 79)⟩,⟨Z359,Z2021,(R Z3075 u64 64),(R Z7186 u16 16)⟩,⟨(R (R Z933 u81 81) u84 84),(R u43 Z2245 43),Z3615,(R (R Z7704 u64 64) u128 128)⟩,⟨Z1320,(R u113 Z2554 113),(R (R Z4777 u15 15) u79 79),Z1320⟩⟩,⟨⟨(R u65 Z68 65),(R u38 Z1748 38),Z2876,(R (R Z5409 u20 20) u84 84)⟩,⟨Z399,(R u38 Z2063 38),(R u109 Z3143 109),(R (R Z7277 u64 64) u128 128)⟩,⟨(R u86 Z1142 86),(R u45 Z2311 45),Z3710,(R (R Z7852 u64 64) u128 128)⟩,⟨(R u27 Z1362 27),(R Z2650 u20 20),Z4899,(R u27 Z1362 27)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1862,Z2975,(R (R Z6598 u64 64) u128 128)⟩,⟨Z512,(R Z2097 u102 102),(R Z3210 u128 128),(R Z7368 u16 16)⟩,⟨(R u23 Z1163 23),(R u45 (R u43 Z2383 43) 45),Z3794,(R u23 Z1163 23)⟩,⟨(R u93 Z1503 93),(R u113 Z2720 113),(R (R Z5241 u15 15) u79 79),(R u93 Z1503 93)⟩⟩,⟨⟨(R u86 Z285 86),(R u109 Z1930 109),Z2996,Z7043⟩,⟨(R u76 Z617 76),Z2204,Z3395,Z7503⟩,⟨(R u93 Z1286 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3874,(R u93 Z1286 93)⟩,⟨(R u93 Z1552 93),(R u23 Z2796 23),(R (R Z5283 u15 15) u79 79),(R u93 Z1552 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1653,Z2853,(R (R Z5311 u15 15) u79 79)⟩,⟨Z372,Z2044,(R Z3099 u128 128),Z7200⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),(R u107 Z2269 107),Z3619,(R (R Z7740 u64 64) u128 128)⟩,⟨Z1324,(R u113 Z2558 113),(R (R Z4781 u15 15) u79 79),Z1324⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1780 u97 97) u102 102),(R Z2891 u128 128),Z5865⟩,⟨(R u65 Z440 65),Z2068,(R u109 (R u93 Z3151 93) 109),(R Z7305 u16 16)⟩,⟨(R u86 Z1147 86),(R u109 Z2315 109),Z3719,(R u86 Z1147 86)⟩,⟨Z1413,Z2671,(R (R (R (R Z5198 u15 15) u20 20) u79 79) u84 84),Z1413⟩⟩,⟨⟨(R u76 Z176 76),Z1876,Z2982,(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u76 Z594 76),(R u109 (R u107 Z2129 107) 109),(R Z3235 u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128)⟩,⟨Z1201,(R u109 (R u107 Z2419 107) 109),Z3826,Z1201⟩,⟨(R u93 Z1514 93),(R u38 Z2748 38),(R (R Z5245 u15 15) u79 79),(R u93 Z1514 93)⟩⟩,⟨⟨(R u23 Z306 23),(R u38 Z1955 38),(R u43 Z3005 43),Z7086⟩,⟨(R u14 Z688 14),(R u43 Z2222 43),Z3456,Z7569⟩,⟨Z1308,(R u113 Z2511 113),Z3878,Z1308⟩,⟨(R u86 Z1560 86),Z2815,(R (R Z5294 u15 15) u79 79),(R u86 Z1560 86)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1662,Z2863,(R (R Z5348 u20 20) u84 84)⟩,⟨Z382,(R u38 Z2051 38),(R Z3104 u128 128),Z7246⟩,⟨(R u86 Z1124 86),(R u107 Z2273 107),Z3672,(R (R Z7786 u64 64) u128 128)⟩,⟨Z1336,(R u113 Z2603 113),(R (R Z4795 u20 20) u84 84),Z1336⟩⟩,⟨⟨(R u65 Z118 65),(R u107 Z1815 107),Z2946,Z6124⟩,⟨(R u14 Z466 14),Z2082,(R (R Z3182 u46 46) u64 64),(R Z7335 u16 16)⟩,⟨(R u23 Z1153 23),(R u109 Z2324 109),Z3759,(R u23 Z1153 23)⟩,⟨Z1426,(R Z2679 u84 84),(R (R (R (R Z5203 u15 15) u20 20) u79 79) u84 84),Z1426⟩⟩,⟨⟨(R Z190 u84 84),Z1884,Z2986,(R (R Z6916 u64 64) u128 128)⟩,⟨(R u76 Z605 76),Z2175,(R Z3261 u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128)⟩,⟨Z1221,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3858,Z1221⟩,⟨Z1519,(R u86 Z2769 86),(R (R Z5271 u15 15) u79 79),Z1519⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R u38 Z1965 38) u46 46),(R u107 Z3031 107),(R (R Z7144 u64 64) u128 128)⟩,⟨(R (R u14 Z696 14) u46 46),(R u107 Z2229 107),Z3495,Z7648⟩,⟨Z1312,(R u49 Z2523 49),Z3883,Z1312⟩,⟨(R u27 Z1579 27),Z2821,(R (R Z5298 u15 15) u79 79),(R u27 Z1579 27)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1675 u128 128),Z2869,(R (R Z5403 u20 20) u84 84)⟩,⟨Z387,Z2057,(R u109 Z3134 109),Z7261⟩,⟨(R u86 Z1131 86),(R u107 (R u76 Z2277 76) 107),Z3683,(R (R Z7816 u64 64) u128 128)⟩,⟨Z1347,(R u113 Z2616 113),Z4835,Z1347⟩⟩,⟨⟨Z139,Z1837,Z2960,Z6440⟩,⟨(R u76 Z489 76),Z2092,(R Z3206 u128 128),(R Z7351 u16 16)⟩,⟨(R u23 Z1158 23),(R u109 Z2356 109),Z3763,(R u23 Z1158 23)⟩,⟨(R u76 Z1458 76),(R u113 Z2712 113),(R (R (R (R Z5207 u15 15) u20 20) u79 79) u84 84),(R u76 Z1458 76)⟩⟩,⟨⟨(R u65 Z239 65),Z1888,Z2991,(R (R Z6958 u64 64) u128 128)⟩,⟨(R u76 Z613 76),(R Z2180 u46 46),Z3352,(R (R Z7452 u64 64) u128 128)⟩,⟨(R u86 Z1243 86),Z2483,Z3863,(R u86 Z1243 86)⟩,⟨(R u14 Z1538 14),(R u86 Z2778 86),(R (R Z5276 u15 15) u79 79),(R u14 Z1538 14)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z1996,(R Z3047 u91 91),(R Z7177 u16 16)⟩,⟨(R u76 Z822 76),(R u107 Z2240 107),Z3551,(R (R Z7666 u64 64) u128 128)⟩,⟨Z1316,(R u113 Z2550 113),(R (R (R (R Z4768 u15 15) u20 20) u79 79) u84 84),Z1316⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R Z2836 u87 87),(R (R Z5302 u15 15) u79 79),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z1649 u16 16) u64 64),Z2841,(R (R Z5308 u15 15) u79 79)⟩,⟨Z365,Z2028,(R Z3077 u64 64),(R (R (R Z7187 u16 16) u64 64) u128 128)⟩,⟨(R (R (R (R Z983 u81 81) u84 84) u87 87) u91 91),(R u43 Z2247 43),Z3616,Z7734⟩,⟨Z1321,(R u113 Z2555 113),(R (R Z4778 u15 15) u79 79),Z1321⟩⟩,⟨⟨(R u65 Z69 65),Z1771,Z2878,(R (R Z5412 u20 20) u84 84)⟩,⟨Z400,(R u38 Z2064 38),(R u109 Z3145 109),(R Z7296 u16 16)⟩,⟨(R u86 Z1143 86),(R (R u45 Z2312 45) u46 46),Z3712,(R u86 Z1143 86)⟩,⟨(R u27 Z1365 27),(R Z2651 u20 20),Z4900,(R u27 Z1365 27)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z1866,Z2976,(R Z6715 u16 16)⟩,⟨(R u107 (R u76 Z542 76) 107),(R Z2099 u102 102),Z3211,(R (R (R Z7369 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1164 23),(R u45 (R u43 Z2393 43) 45),Z3799,(R u23 Z1164 23)⟩,⟨(R u93 Z1506 93),(R u113 Z2726 113),(R (R Z5242 u15 15) u79 79),(R u93 Z1506 93)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R u109 Z1931 109),Z2997,(R Z7056 u16 16)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2205,Z3399,(R (R Z7538 u64 64) u128 128)⟩,⟨(R u93 Z1287 93),(R u113 Z2506 113),Z3875,(R u93 Z1287 93)⟩,⟨(R u93 (R u86 Z1554 86) 93),(R u23 Z2797 23),(R (R Z5284 u15 15) u79 79),(R u93 (R u86 Z1554 86) 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1656,Z2856,(R (R Z5312 u15 15) u79 79)⟩,⟨(R Z377 u16 16),Z2048,(R Z3100 u128 128),(R (R Z7201 u64 64) u128 128)⟩,⟨(R u93 (R u86 Z1076 86) 93),(R u107 Z2270 107),Z3620,(R (R Z7747 u64 64) u128 128)⟩,⟨Z1325,(R u49 Z2576 49),(R (R Z4782 u15 15) u79 79),Z1325⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1782 u97 97) u102 102),(R Z2892 u128 128),Z5868⟩,⟨(R u65 Z446 65),Z2069,Z3158,(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1149 23),(R u109 Z2316 109),Z3735,(R u23 Z1149 23)⟩,⟨(R u27 Z1414 27),(R Z2676 u84 84),(R (R (R (R Z5199 u15 15) u20 20) u79 79) u84 84),(R u27 Z1414 27)⟩⟩,⟨⟨(R u76 Z178 76),Z1877,Z2983,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u76 Z597 76),(R u109 (R u107 Z2140 107) 109),(R Z3236 u64 64),(R Z7390 u16 16)⟩,⟨(R u23 Z1209 23),(R u109 (R u107 Z2420 107) 109),Z3829,(R u23 Z1209 23)⟩,⟨(R u93 Z1515 93),(R Z2756 u22 22),(R (R Z5246 u15 15) u79 79),(R u93 Z1515 93)⟩⟩,⟨⟨(R u23 Z310 23),(R u38 Z1959 38),(R u43 (R u27 Z3009 27) 43),Z7098⟩,⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R u43 Z2224 43),Z3458,(R (R Z7604 u64 64) u128 128)⟩,⟨Z1309,(R u113 Z2512 113),Z3880,Z1309⟩,⟨(R u86 Z1563 86),Z2816,(R (R Z5295 u15 15) u79 79),(R u86 Z1563 86)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1668,(R Z2864 u64 64),(R (R Z5349 u20 20) u84 84)⟩,⟨Z383,(R u38 Z2052 38),(R u45 Z3108 45),(R (R Z7247 u64 64) u128 128)⟩,⟨(R u86 Z1125 86),(R u107 Z2274 107),Z3675,(R (R Z7790 u64 64) u128 128)⟩,⟨Z1343,(R u113 Z2604 113),(R (R Z4796 u20 20) u84 84),Z1343⟩⟩,⟨⟨(R u65 Z126 65),(R u107 Z1819 107),Z2949,Z6160⟩,⟨(R u14 Z477 14),Z2083,(R (R Z3184 u46 46) u64 64),(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1154 23),(R u109 Z2325 109),Z3760,(R u23 Z1154 23)⟩,⟨(R u76 Z1451 76),(R Z2680 u84 84),(R (R (R (R Z5204 u15 15) u20 20) u79 79) u84 84),(R u76 Z1451 76)⟩⟩,⟨⟨(R u65 Z221 65),Z1885,Z2988,(R Z6920 u16 16)⟩,⟨(R u76 Z608 76),(R Z2176 u46 46),(R Z3262 u128 128),Z7435⟩,⟨(R (R Z1227 u20 20) u22 22),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3859,(R (R Z1227 u20 20) u22 22)⟩,⟨(R u14 Z1531 14),Z2771,(R (R Z5273 u15 15) u79 79),(R u14 Z1531 14)⟩⟩,⟨⟨(R Z349 u87 87),(R (R u38 Z1967 38) u46 46),(R u107 Z3033 107),(R (R Z7151 u64 64) u128 128)⟩,⟨(R (R (R u14 Z697 14) u16 16) u46 46),(R u107 Z2230 107),Z3496,(R (R Z7651 u64 64) u128 128)⟩,⟨Z1313,(R u49 Z2526 49),Z3884,Z1313⟩,⟨(R u23 Z1581 23),Z2827,(R (R Z5299 u15 15) u79 79),(R u23 Z1581 23)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1677 u128 128),Z2870,(R (R Z5404 u20 20) u84 84)⟩,⟨Z389,Z2058,(R u109 Z3137 109),Z7263⟩,⟨(R u86 Z1134 86),(R u107 (R u76 Z2278 76) 107),Z3684,(R (R Z7817 u64 64) u128 128)⟩,⟨Z1348,(R u113 Z2617 113),Z4836,Z1348⟩⟩,⟨⟨Z141,Z1853,Z2962,Z6484⟩,⟨(R u76 Z500 76),Z2093,(R Z3207 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨(R u23 Z1159 23),(R u109 Z2358 109),Z3764,(R u23 Z1159 23)⟩,⟨(R u93 Z1493 93),(R u113 Z2714 113),(R (R Z5237 u15 15) u79 79),(R u93 Z1493 93)⟩⟩,⟨⟨Z247,Z1889,Z2992,Z6972⟩,⟨(R u76 Z614 76),Z2201,Z3353,Z7459⟩,⟨Z1247,(R Z2484 u128 128),Z3864,Z1247⟩,⟨(R u93 (R u86 Z1547 86) 93),(R Z2781 u102 102),(R (R Z5279 u15 15) u79 79),(R u93 (R u86 Z1547 86) 93)⟩⟩,⟨⟨Z353,Z2017,Z3052,(R Z7178 u16 16)⟩,⟨Z823,(R u107 Z2241 107),Z3572,(R (R Z7687 u64 64) u128 128)⟩,⟨Z1317,(R u113 Z2551 113),(R (R Z4771 u15 15) u79 79),Z1317⟩,⟨Z1625,(R Z2837 u87 87),(R (R Z5303 u15 15) u79 79),Z1625⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13125 ok13125)
