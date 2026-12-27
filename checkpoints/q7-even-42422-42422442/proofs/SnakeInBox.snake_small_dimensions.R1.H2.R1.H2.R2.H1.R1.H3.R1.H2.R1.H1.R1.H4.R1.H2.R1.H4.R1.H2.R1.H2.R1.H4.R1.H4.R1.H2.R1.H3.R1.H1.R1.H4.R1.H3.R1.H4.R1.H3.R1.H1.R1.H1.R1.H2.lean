import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s23038 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080947480969150488) (lf 57349) (lf 57349)) (node (lf 12819193999) (lf 140750105501756) (lf 12819193999) (lf 12819193999)) (node (lf 2056403) (lf 127555160834104) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 109961364447364) (lf 918844280247222302) (lf 109961364447364) (lf 109961364447364)) (node (lf 8389140541) (lf 1044909887320424456) (lf 8389140541) (lf 8389140541)) (lf 7315693605) (lf 3522881)) (node (node (lf 3691192343) (lf 1080973873275338824) (lf 3691192343) (lf 3691192343)) (node (lf 1646665) (lf 936852086116024334) (lf 1646665) (lf 1646665)) (lf 139104127393965) (lf 3187075)) (node (node (lf 1315073083908046852) (lf 9298240000213807661152) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 131405666967751) (lf 140753327358060) (lf 131405666967751) (lf 131405666967751)) (lf 16443662549) (lf 107214598930486))) (node (node (node (lf 1597579) (lf 7379562404179991855128) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1152998479547695112) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 140753059053672) (lf 1843421) (lf 1843421)) (lf 3408145)) (node (node (lf 1207006482449645572) (lf 1135039055815114782) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1581247) (lf 1098992667415445512) (lf 1581247) (lf 1581247)) (lf 7047274535) (lf 3440975)) (node (node (lf 10330573028832560988168) (lf 7822284278442500816950) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 128107132035209) (lf 1153024868632461332) (lf 128107132035209) (lf 128107132035209)) (lf 1974511) (lf 864780748853870616)) (node (node (lf 1035927981061849222) (lf 1098994316951322636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132506252353737) (lf 140748494667812) (lf 132506252353737) (lf 132506252353737)) (lf 2097396) (lf 1008913531129298998))) (node (node (node (lf 13221568645) (lf 8855446045267516456984) (lf 13221568645) (lf 13221568645)) (node (lf 134153036513428) (lf 140748226887688) (lf 134153036513428) (lf 134153036513428)) (node (lf 141302345375905) (lf 129756331606072) (lf 141302345375905) (lf 141302345375905)) (lf 3473695)) (node (node (lf 18253725708) (lf 1135007169977434152) (lf 18253725708) (lf 18253725708)) (node (lf 1153027620096835744) (lf 882802293383659532) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 15638241481) (lf 3473761)) (node (node (lf 10403094669) (lf 9298239977124063477814) (lf 10403094669) (lf 10403094669)) (node (lf 8634004080183119200394) (lf 882798996190953514) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507192107241) (lf 13087637534)) (node (node (lf 1053936882281627786) (lf 950367284655325222) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632852) (lf 1153019372282200102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020088513050675216444) (lf 1080971125838446656))) (node (node (node (lf 11208351879) (lf 116559775957022) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558553) (lf 1153014972222357512) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 9003074060844199149628) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 117108257235091) (lf 918834391085056054) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111478853765) (lf 792714907807285262) (lf 117111478853765) (lf 117111478853765)) (lf 15772246187) (lf 3162479)) (node (node (lf 10551960982613777399822) (lf 8855446067257749012544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130306960629957) (lf 855781796473192498) (lf 130306960629957) (lf 130306960629957)) (lf 141303419117745) (lf 138549404860446)) (node (node (lf 8707655931444491223180) (lf 116011631509572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510288981) (lf 1153019372550635562) (lf 6510288981) (lf 6510288981)) (lf 17181917374) (lf 1080987066810892384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814493675225112) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040583335) (lf 116012436930622) (lf 16040583335) (lf 16040583335)) (node (lf 2056347) (lf 140750106263612) (lf 2056347) (lf 2056347)) (lf 3252619)) (node (node (lf 2885804043) (lf 1080973869248479262) (lf 2885804043) (lf 2885804043)) (node (lf 12953559213) (lf 140746615619592) (lf 12953559213) (lf 12953559213)) (lf 15906709733) (lf 3227973)) (node (node (lf 10268893331) (lf 954876382243618894) (lf 10268893331) (lf 10268893331)) (node (lf 12101532535098123534404) (lf 1153025967741452302) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 11611185285) (lf 74773166489608) (lf 11611185285) (lf 11611185285)) (node (lf 1071971074416656526) (lf 936839992964333604) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16443662549) (lf 116559776604244))) (node (node (node (lf 872488965) (lf 8265006119719660945432) (lf 872488965) (lf 872488965)) (node (lf 16308920467) (lf 792714907404632072) (lf 16308920467) (lf 16308920467)) (node (lf 16980353229) (lf 8707709977384637136946) (lf 16980353229) (lf 16980353229)) (lf 3522833)) (node (node (lf 13758472325) (lf 112161729380392) (lf 13758472325) (lf 13758472325)) (node (lf 1441187619047702584) (lf 936826797213990924) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257831) (lf 3391829)) (node (node (lf 88520954929289) (lf 8265042165009354391606) (lf 88520954929289) (lf 88520954929289)) (node (lf 1044949476249747592) (lf 96768030408740) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040943823) (lf 918841536568459288)) (node (node (lf 31338833174537) (lf 950352989795991572) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080987069898670280) (lf 936853187104063524) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2056315) (lf 900825489529700416))) (node (node (node (lf 11074183301) (lf 100059182333982) (lf 11074183301) (lf 11074183301)) (node (lf 31339772796967) (lf 936838891573641224) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1153025970828460092) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 3422724115) (lf 1008911876090232872) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 936846588423585804) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 3162467)) (node (node (lf 14832377997) (lf 9298059838636526469184) (lf 14832377997) (lf 14832377997)) (node (lf 59929625468997) (lf 1071950180540858410) (lf 59929625468997) (lf 59929625468997)) (lf 132507192074449) (lf 107215269134366)) (node (node (lf 95119232770189) (lf 950357389318963242) (lf 95119232770189) (lf 95119232770189)) (node (lf 1098999269653364884) (lf 8707709970787567370278) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304224719085) (lf 1008916278633300040))) (node (node (node (lf 7305658333200028598407) (lf 864791188308672542) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228358195) (lf 114361021562888) (lf 4228358195) (lf 4228358195)) (node (lf 1925315) (lf 936856487383826494) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 1253525) (lf 1080963977670688822) (lf 1253525) (lf 1253525)) (node (lf 7822338331541218279556) (lf 846764700405825550) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727060930661) (lf 3375473)) (node (node (lf 15100813465) (lf 8265069196502723313736) (lf 15100813465) (lf 15100813465)) (node (lf 8117504253868195217548) (lf 17181179960) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7852679219) (lf 107214597963816)) (node (node (lf 11879669927) (lf 134154580000884) (lf 11879669927) (lf 11879669927)) (node (lf 6510288921) (lf 936853187506716714) (lf 6510288921) (lf 6510288921)) (lf 17249050849) (lf 83565568311320)))) (node (node (node (node (lf 1335429) (lf 1008900884732313624) (lf 1335429) (lf 1335429)) (node (lf 1071953479747289230) (lf 129756533751916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 6510321741) (lf 1071961176730878014) (lf 6510321741) (lf 6510321741)) (lf 3449251)) (node (node (lf 13624254603) (lf 1080976068271767582) (lf 13624254603) (lf 13624254603)) (node (lf 16980091053) (lf 1153024867827154952) (lf 16980091053) (lf 16980091053)) (lf 16443613413) (lf 3408201)) (node (node (lf 12282159239) (lf 1080980470345105492) (lf 12282159239) (lf 12282159239)) (node (lf 114912455614661) (lf 1062963870799069198) (lf 114912455614661) (lf 114912455614661)) (lf 1648379043718709350) (lf 3383707)) (node (node (lf 10846928731713944436742) (lf 114358336872456) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 123709085573325) (lf 1153014974101405732) (lf 123709085573325) (lf 123709085573325)) (lf 16443547861) (lf 131954482970736))) (node (node (node (lf 2483134469) (lf 7822320290746845429784) (lf 2483134469) (lf 2483134469)) (node (lf 12013838485) (lf 747685508200841224) (lf 12013838485) (lf 12013838485)) (node (lf 778319) (lf 1153029268692303922) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 2080497675) (lf 131952938975272) (lf 2080497675) (lf 2080497675)) (node (lf 175926223011896) (lf 87970325921804) (lf 175926223011896) (lf 175926223011896)) (lf 62129453998121) (lf 3391835)) (node (node (lf 84122707067016) (lf 8265060179407863906358) (lf 84122707067016) (lf 84122707067016)) (node (lf 7181279307) (lf 96768164626470) (lf 7181279307) (lf 7181279307)) (lf 1958095) (lf 1008913529116033048)) (node (node (lf 57728185999397) (lf 14161674400) (lf 57728185999397) (lf 57728185999397)) (node (lf 1745107) (lf 1071971071530221604) (lf 1745107) (lf 1745107)) (lf 2072827) (lf 918841539252813888))) (node (node (node (lf 1006706695) (lf 116553870016542) (lf 1006706695) (lf 1006706695)) (node (lf 34638307680295) (lf 747672308692598792) (lf 34638307680295) (lf 34638307680295)) (node (lf 942187) (lf 1044949475376562236) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 7748434236364146507923) (lf 1135017065582231592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734143692805) (lf 8707709956493916209164) (lf 46734143692805) (lf 46734143692805)) (lf 7181262891) (lf 3228009)) (node (node (lf 846764701211852940) (lf 9298077853035035983936) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12249052438445024641036) (lf 103365905481788) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 141303419347177) (lf 112163272884254)) (node (node (lf 97318390243469) (lf 950367284923760682) (lf 97318390243469) (lf 97318390243469)) (node (lf 680007) (lf 1062963872409681958) (lf 680007) (lf 680007)) (lf 9445872513899808129212) (lf 1008918477656555596))) (node (node (node (lf 4899282953) (lf 1135007169977434142) (lf 4899282953) (lf 4899282953)) (node (lf 4093992987) (lf 801715504221143048) (lf 4093992987) (lf 4093992987)) (node (lf 1597603) (lf 1071971073275052094) (lf 1597603) (lf 1597603)) (lf 3359035)) (node (node (lf 14295441557) (lf 927847087897952320) (lf 14295441557) (lf 14295441557)) (node (lf 1630279) (lf 936839991487938574) (lf 1630279) (lf 1630279)) (lf 132507057873069) (lf 3506545)) (node (node (lf 319523) (lf 9298239987019668127816) (lf 319523) (lf 319523)) (node (lf 8707854109071898083468) (lf 140750106132540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1126034063570387122) (lf 112161125400616)) (node (node (lf 12819243175) (lf 1098994319501459506) (lf 12819243175) (lf 12819243175)) (node (lf 614427) (lf 1153029268155433002) (lf 614427) (lf 614427)) (lf 2105537) (lf 918817891967811608)))) (node (node (node (node (lf 1335431) (lf 7527091320773662916632) (lf 1335431) (lf 1335431)) (node (lf 12953460909) (lf 1099005866588143720) (lf 12953460909) (lf 12953460909)) (node (lf 8389369933) (lf 129756332163180) (lf 8389369933) (lf 8389369933)) (lf 3244301)) (node (node (lf 7453250302387237781643) (lf 1080980466318344222) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35738356211743) (lf 1153029265873731592) (lf 35738356211743) (lf 35738356211743)) (lf 16443547813) (lf 3244363)) (node (node (lf 10330428896601853558792) (lf 1135039059036438640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 128106595147913) (lf 936838892378947604) (lf 128106595147913) (lf 128106595147913)) (lf 1648378493627318350) (lf 94568939978776)) (node (node (lf 10847144912192639614982) (lf 116010289037324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353743) (lf 140749300858916) (lf 132506252353743) (lf 132506252353743)) (lf 16980549861) (lf 878307492667850806))) (node (node (node (lf 4630814725) (lf 8265060162915189489688) (lf 4630814725) (lf 4630814725)) (node (lf 16443220133) (lf 855771899257929736) (lf 16443220133) (lf 16443220133)) (node (lf 1585320401457348696) (lf 140750105313336) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522841)) (node (node (lf 13892706439) (lf 918834384642424872) (lf 13892706439) (lf 13892706439)) (node (lf 141300197630113) (lf 140748226920460) (lf 141300197630113) (lf 141300197630113)) (lf 13282128667113555558440) (lf 3318163)) (node (node (lf 1269907) (lf 9298086854736732602422) (lf 1269907) (lf 1269907)) (node (lf 15772262603) (lf 96768433061930) (lf 15772262603) (lf 15772262603)) (lf 1657386792662171752) (lf 1135014318682636312)) (node (node (lf 1400875) (lf 114360215822372) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 96768163774502) (lf 1744981) (lf 1744981)) (lf 2056427) (lf 954870336271843392))) (node (node (node (lf 10134560903) (lf 100067101294622) (lf 10134560903) (lf 10134560903)) (node (lf 104465887019158) (lf 1153012773199069192) (lf 104465887019158) (lf 104465887019158)) (node (lf 1925349) (lf 140751448539196) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 10182981044251920580612) (lf 1008922871206674472) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 117111747322053) (lf 1044949472155336716) (lf 117111747322053) (lf 117111747322053)) (lf 15906726059) (lf 3195245)) (node (node (lf 990895282450497676) (lf 9298086860234290741312) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 121510062301381) (lf 129754184548460) (lf 121510062301381) (lf 121510062301381)) (lf 141303419347121) (lf 123156241842206)) (node (node (lf 130304007577741) (lf 1098994318964588586) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728711) (lf 114361021841450) (lf 1728711) (lf 1728711)) (lf 17249034431) (lf 1135020368882270286))) (node (node (node (lf 83572078723204) (lf 954868679756480542) (lf 83572078723204) (lf 83572078723204)) (node (lf 11585104751533024952346) (lf 846751500763332616) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 7047258181) (lf 140753059315816) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 14295408773) (lf 1135012670757371968) (lf 14295408773) (lf 14295408773)) (node (lf 13490512007) (lf 1098975075632054286) (lf 13490512007) (lf 13490512007)) (lf 139104396091565) (lf 3277173)) (node (node (lf 1368227) (lf 9298113889528636407886) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 129756332032108) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1675407238955417700) (lf 123158389325864)) (node (node (lf 16040583345) (lf 116012436914236) (lf 16040583345) (lf 16040583345)) (node (lf 1810635) (lf 140751448391722) (lf 1810635) (lf 1810635)) (lf 17248952545) (lf 819738698689347608))))) (node (node (node (node (node (lf 90119) (lf 1134990677302902808) (lf 90119) (lf 90119)) (node (lf 16040583339) (lf 140751649865788) (lf 16040583339) (lf 16040583339)) (node (lf 1728667) (lf 855787295105073212) (lf 1728667) (lf 1728667)) (lf 3195139)) (node (node (lf 1138699) (lf 927851479636181022) (lf 1138699) (lf 1138699)) (node (lf 173731159212093) (lf 1062924286098341896) (lf 173731159212093) (lf 173731159212093)) (lf 7852564549) (lf 3547567)) (node (node (lf 2080563219) (lf 954875282731991116) (lf 2080563219) (lf 2080563219)) (node (lf 57729259987013) (lf 8707709957593427836942) (lf 57729259987013) (lf 57729259987013)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 1315106069458231330) (lf 14161674335) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 131405666967695) (lf 140753461575790) (lf 131405666967695) (lf 131405666967695)) (lf 2007283) (lf 105564660326464))) (node (node (node (lf 1597587) (lf 7527136356769936703512) (lf 1597587) (lf 1597587)) (node (lf 11289920813158002606098) (lf 639585917635510280) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832804045) (lf 140753327489132) (lf 14832804045) (lf 14832804045)) (lf 3440913)) (node (node (lf 11610988683) (lf 100067101294632) (lf 11610988683) (lf 11610988683)) (node (lf 1564855) (lf 140751448113160) (lf 1564855) (lf 1564855)) (lf 7449927719) (lf 3457359)) (node (node (lf 10330573028832560971784) (lf 8265006136212335362102) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1044949476249747652) (lf 936853186030321684) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16175194319) (lf 878307490654584856)) (node (node (lf 31338833174565) (lf 140751649472524) (lf 31338833174565) (lf 31338833174565)) (node (lf 1008921229322191048) (lf 936852087592419364) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1999080) (lf 1080963977066709046))) (node (node (node (lf 10000375941) (lf 9298167903037351002136) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675118133396) (lf 6125057697579801018376) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 140752589652176) (lf 17181573176) (lf 140752589652176) (lf 140752589652176)) (lf 3490079)) (node (node (lf 18253725704) (lf 900825483422728232) (lf 18253725704) (lf 18253725704)) (node (lf 565315) (lf 114361021595660) (lf 565315) (lf 565315)) (lf 16175145161) (lf 3490145)) (node (node (lf 10805747853) (lf 7527172407557188288576) (lf 10805747853) (lf 10805747853)) (node (lf 1679437) (lf 114360619106346) (lf 1679437) (lf 1679437)) (lf 132507192107217) (lf 100066497314846)) (node (node (lf 97318390292645) (lf 1062965521677123622) (lf 97318390292645) (lf 97318390292645)) (node (lf 134704470204565) (lf 114360349818918) (lf 134704470204565) (lf 134704470204565)) (lf 14020088513050138345532) (lf 1135014321366990912))) (node (node (node (lf 13355835527) (lf 123156845821982) (lf 13355835527) (lf 13355835527)) (node (lf 31339772715033) (lf 96766150508552) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990887) (lf 1153051259596275772) (lf 1990887) (lf 1990887)) (lf 3195179)) (node (node (lf 1220755) (lf 927841590339813430) (lf 1220755) (lf 1220755)) (node (lf 125907571875973) (lf 738678309348737038) (lf 125907571875973) (lf 125907571875973)) (lf 1941613) (lf 3211631)) (node (node (lf 10551960982613777367054) (lf 9298167925027583557696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130305886822541) (lf 114361155977266) (lf 130305886822541) (lf 130305886822541)) (lf 9445818464107210014896) (lf 138551552344094)) (node (node (lf 8707709976289488486540) (lf 13960085587) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973385289) (lf 936852087995072554) (lf 5973385289) (lf 5973385289)) (lf 17181819070) (lf 1080987068958376032)))) (node (node (node (node (lf 1106053) (lf 918828892184739864) (lf 1106053) (lf 1106053)) (node (lf 16040583311) (lf 116012436979780) (lf 16040583311) (lf 16040583311)) (node (lf 1126020867216195738) (lf 114361961414718) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3285391)) (node (node (lf 9597722763) (lf 1135017065582231582) (lf 9597722763) (lf 9597722763)) (node (lf 1548461) (lf 936852085713371144) (lf 1548461) (lf 1548461)) (lf 16443580645) (lf 3260741)) (node (node (lf 10268893319) (lf 1008919577772163150) (lf 10268893319) (lf 10268893319)) (node (lf 12101532526851584983048) (lf 936856484162600974) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 9298226494919463764140) (lf 3473789)) (node (node (lf 15369347237) (lf 950362884595482632) (lf 15369347237) (lf 15369347237)) (node (lf 1071971074416623758) (lf 8560036937906308562980) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16980549861) (lf 123156846370912))) (node (node (node (lf 2483101701) (lf 8855301930079440338968) (lf 2483101701) (lf 2483101701)) (node (lf 1089971177395601554) (lf 666607515399782408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810637) (lf 1153024870645727282) (lf 1810637) (lf 1810637)) (lf 3178773)) (node (node (lf 13758734477) (lf 113261241024552) (lf 13758734477) (lf 13758734477)) (node (lf 1441187619047702584) (lf 792714907673067532) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15503777959) (lf 3359063)) (node (node (lf 88520954912905) (lf 8855337975369133785142) (lf 88520954912905) (lf 88520954912905)) (node (lf 1044949476249731208) (lf 114360216453156) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 16040911055) (lf 927831143637172248)) (node (node (lf 57728185999399) (lf 116010289102868) (lf 57728185999399) (lf 57728185999399)) (node (lf 1080987069898653896) (lf 936856485638996004) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1024123) (lf 900827140743299136))) (node (node (node (lf 13221666949) (lf 105557411561502) (lf 13221666949) (lf 13221666949)) (node (lf 34638441930791) (lf 8560027915313891016712) (lf 34638441930791) (lf 34638441930791)) (node (lf 876645) (lf 936856487249608764) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 10134659219) (lf 1080969471201902632) (lf 10134659219) (lf 10134659219)) (node (lf 1663171) (lf 1153019370537369612) (lf 1663171) (lf 1663171)) (lf 7315742795) (lf 3342691)) (node (node (lf 14832607393) (lf 7600977398250670227520) (lf 14832607393) (lf 14832607393)) (node (lf 51132458639373) (lf 140748898172970) (lf 51132458639373) (lf 51132458639373)) (lf 132507192074417) (lf 109962102112286)) (node (node (lf 130303739125925) (lf 116009885696042) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 1153024869840420902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445872513900345131228) (lf 1008916280780783688))) (node (node (node (lf 1122313) (lf 900819985864507422) (lf 1122313) (lf 1122313)) (node (lf 4228358187) (lf 1044931879700856840) (lf 4228358187) (lf 4228358187)) (node (lf 1925283) (lf 1153029269497610302) (lf 1925283) (lf 1925283)) (lf 3227955)) (node (node (lf 14295441557) (lf 1135007173199233078) (lf 14295441557) (lf 14295441557)) (node (lf 8412634141899923931268) (lf 855771899660582926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727060930637) (lf 3441009)) (node (node (lf 15101075617) (lf 9298086864632337252424) (lf 15101075617) (lf 15101075617)) (node (lf 8707800064226900869260) (lf 855787294031331388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846332147) (lf 105564055535656)) (node (node (lf 12819243179) (lf 950362887414054962) (lf 12819243179) (lf 12819243179)) (node (lf 5973286937) (lf 8707718980185845383210) (lf 5973286937) (lf 5973286937)) (lf 17249050817) (lf 94568200781848)))) (node (node (node (node (lf 1597573) (lf 1135001674298916888) (lf 1597573) (lf 1597573)) (node (lf 1071961176731369614) (lf 17181573203) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8389402717) (lf 114362364067908) (lf 8389402717) (lf 8389402717)) (lf 3547567)) (node (node (lf 11476787339) (lf 1135019264605519902) (lf 11476787339) (lf 11476787339)) (node (lf 1564735) (lf 936853185225015304) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3424585)) (node (node (lf 819738705199775878) (lf 1135023665873649748) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 128106595147973) (lf 1071971070053826574) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995278) (lf 89620398456856)) (node (node (lf 10847144912192706764834) (lf 1098994316682887176) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 132505178595533) (lf 96768029556772) (lf 132505178595533) (lf 132505178595533)) (lf 2007269) (lf 138550009159804))) (node (node (node (lf 4630618117) (lf 8265042148516679974936) (lf 4630618117) (lf 4630618117)) (node (lf 16443138213) (lf 96767761776648) (lf 16443138213) (lf 16443138213)) (node (lf 778271) (lf 1153052358436831282) (lf 778271) (lf 778271)) (lf 3375385)) (node (node (lf 2080497671) (lf 138550008840232) (lf 2080497671) (lf 2080497671)) (node (lf 141300197744817) (lf 846764700271607820) (lf 141300197744817) (lf 141300197744817)) (lf 13282160193960349040712) (lf 3473755)) (node (node (lf 87971199090824) (lf 8855355989767643299894) (lf 87971199090824) (lf 87971199090824)) (node (lf 5302214667) (lf 114360350670886) (lf 5302214667) (lf 5302214667)) (lf 1974385) (lf 1080953530968047640)) (node (node (lf 57727112224777) (lf 129756533358700) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 140751448342564) (lf 1728707) (lf 1728707)) (lf 16980599027) (lf 927847087293972544))) (node (node (node (lf 2617319431) (lf 123151745089566) (lf 2617319431) (lf 2617319431)) (node (lf 105015642841255) (lf 7231871349203642138632) (lf 105015642841255) (lf 105015642841255)) (node (lf 876611) (lf 1062963873886076988) (lf 876611) (lf 876611)) (lf 3162407)) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 1153024868095590412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040960235) (lf 3309929)) (node (node (lf 990879889287708812) (lf 7822347334334842257472) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 114912724082829) (lf 104465417109566) (lf 114912724082829) (lf 114912724082829)) (lf 132507057856721) (lf 113260637044766)) (node (node (lf 130304007577765) (lf 1044951123436044330) (lf 130304007577765) (lf 130304007577765)) (node (lf 679959) (lf 1071971071664439334) (lf 679959) (lf 679959)) (lf 9335178535360133824700) (lf 954876383787122766))) (node (node (node (lf 40134926082057) (lf 900825483422728222) (lf 40134926082057) (lf 40134926082057)) (node (lf 8254890027) (lf 936846588155150344) (lf 8254890027) (lf 8254890027)) (node (lf 8929278100447367282850) (lf 140751448555582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391803)) (node (node (lf 1220741) (lf 954868685662224448) (lf 1220741) (lf 1220741)) (node (lf 5302198343) (lf 936842190511226894) (lf 5302198343) (lf 5302198343)) (lf 139104127639725) (lf 3539313)) (node (node (lf 352291) (lf 8265096220299510841420) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 114361961283646) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 112163272884264)) (node (node (lf 11879637135) (lf 116011093688376) (lf 11879637135) (lf 11879637135)) (node (lf 1007643) (lf 1044949474168602666) (lf 1007643) (lf 1007643)) (lf 17248952545) (lf 1080947480969068568)))) (node (node (node (node (lf 1597575) (lf 7600878297068635340824) (lf 1597575) (lf 1597575)) (node (lf 16174686381) (lf 140753327775852) (lf 16174686381) (lf 16174686381)) (node (lf 15101305045) (lf 130855843790958) (lf 15101305045) (lf 15101305045)) (lf 3293453)) (node (node (lf 1155085) (lf 1135023662652096542) (lf 1155085) (lf 1155085)) (node (lf 4228309023) (lf 1044949471886901256) (lf 4228309023) (lf 4228309023)) (lf 15369543845) (lf 3293515)) (node (node (lf 10330573011789929414664) (lf 7379562420672666271798) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 128107132035269) (lf 936842190913880084) (lf 128107132035269) (lf 128107132035269)) (lf 16175194347) (lf 94568201084952)) (node (node (lf 12282290311) (lf 950357387305697292) (lf 12282290311) (lf 12282290311)) (node (lf 123709085556937) (lf 1153019372147982372) (lf 123709085556937) (lf 123709085556937)) (lf 16980549845) (lf 900819991971561526))) (node (node (node (lf 9463472261) (lf 9298077831044803428376) (lf 9463472261) (lf 9463472261)) (node (lf 16443023509) (lf 114359947821064) (lf 16443023509) (lf 16443023509)) (node (lf 1585320401457348696) (lf 114361960480824) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359007)) (node (node (lf 113259295359110) (lf 927841584031383592) (lf 113259295359110) (lf 113259295359110)) (node (lf 1153027620231151792) (lf 936839991353720844) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 16175145191) (lf 3375457)) (node (node (lf 1269899) (lf 8855392018564662329398) (lf 1269899) (lf 1269899)) (node (lf 13758980235) (lf 801734202898137130) (lf 13758980235) (lf 13758980235)) (lf 202317723713644) (lf 10939072542)) (node (node (lf 1342130965958639626) (lf 116012436717604) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 64327135043605) (lf 114361021808678) (lf 64327135043605) (lf 64327135043605)) (lf 2072701) (lf 1008911880586788928))) (node (node (node (lf 11208302727) (lf 105564659515422) (lf 11208302727) (lf 11208302727)) (node (lf 100617260679318) (lf 765686707202113544) (lf 100617260679318) (lf 100617260679318)) (node (lf 1990885) (lf 8707908141265799938108) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 1243039678253408260) (lf 1080980466318344232) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 125907840344261) (lf 1062963870664851468) (lf 125907840344261) (lf 125907840344261)) (lf 16846282987) (lf 3244397)) (node (node (lf 990895282853150860) (lf 8265096213702441074752) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 130306155323589) (lf 130853696176238) (lf 130306155323589) (lf 130306155323589)) (lf 132507057660081) (lf 123158389325854)) (node (node (lf 130303739076749) (lf 116010423550002) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728663) (lf 140749300908074) (lf 1728663) (lf 1728663)) (lf 17248936127) (lf 1008922877850550356))) (node (node (node (lf 900803497552822404) (lf 1008911876090232862) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11585104750432842235930) (lf 855758700152291336) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 7047258149) (lf 140753327751276) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 1237015) (lf 927851485944463432) (lf 1237015) (lf 1237015)) (node (lf 15503843527) (lf 140749300678670) (lf 15503843527) (lf 15503843527)) (lf 132507057627309) (lf 3342709)) (node (node (lf 1400995) (lf 8855446074954330406990) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 130855843659886) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1675403390463279188) (lf 138549404860456)) (node (node (lf 16040468623) (lf 1044951124644003900) (lf 16040468623) (lf 16040468623)) (node (lf 2056413) (lf 114361156108338) (lf 2056413) (lf 2056413)) (lf 17248952513) (lf 864774695634141208))))) (node (node (node (node (node (lf 155655) (lf 819749700382408728) (lf 155655) (lf 155655)) (node (lf 16040419471) (lf 140750105600060) (lf 16040419471) (lf 16040419471)) (node (lf 2056395) (lf 114361827196988) (lf 2056395) (lf 2056395)) (lf 3219847)) (node (node (lf 1006739467) (lf 954873077803057182) (lf 1006739467) (lf 1006739467)) (node (lf 12953559213) (lf 1071931485487300616) (lf 12953559213) (lf 12953559213)) (lf 7852564517) (lf 3178821)) (node (node (lf 2080563207) (lf 1008918478260535372) (lf 2080563207) (lf 2080563207)) (node (lf 57730333745221) (lf 1153024868229808142) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167084) (lf 3375485)) (node (node (lf 10773348921001831055364) (lf 950352988990685192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1071971074416656582) (lf 792724804888477732) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 139104664576213) (lf 107215270019136))) (node (node (node (lf 7158066364012550996100) (lf 7600923333064909127704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 936826796945555464) (lf 12282388627) (lf 12282388627)) (node (lf 16980353237) (lf 140753461706862) (lf 16980353237) (lf 16980353237)) (lf 3457297)) (node (node (lf 13758472331) (lf 105564659515432) (lf 13758472331) (lf 13758472331)) (node (lf 1581121) (lf 1153049057083326472) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3539279)) (node (node (lf 88520954929301) (lf 8855301946572114755638) (lf 88520954929301) (lf 88520954929301)) (node (lf 936859236700815496) (lf 936856484565254164) (lf 936859236700815496) (lf 936859236700815496)) (lf 16040943823) (lf 900809545872900120)) (node (node (lf 22542605918217) (lf 950352989393338382) (lf 22542605918217) (lf 22542605918217)) (node (lf 1080978823360118984) (lf 8707709969688055742500) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2097384) (lf 1080971125167358006))) (node (node (node (lf 11074117765) (lf 9298239960631389061144) (lf 11074117765) (lf 11074117765)) (node (lf 134153036398740) (lf 792723703497785352) (lf 134153036398740) (lf 134153036398740)) (node (lf 123709823778976) (lf 936853188714676284) (lf 123709823778976) (lf 123709823778976)) (lf 3522847)) (node (node (lf 18253709320) (lf 918839882200645672) (lf 18253709320) (lf 18253709320)) (node (lf 614467) (lf 1098975075497836556) (lf 614467) (lf 614467)) (lf 1080992019110461640) (lf 3514795)) (node (node (lf 14832378005) (lf 7600959383852160712768) (lf 14832378005) (lf 14832378005)) (node (lf 59928551710789) (lf 1044928582776586282) (lf 59928551710789) (lf 59928551710789)) (lf 132507192107185) (lf 107214597963806)) (node (node (lf 97318390292621) (lf 1098994318696153126) (lf 97318390292621) (lf 97318390292621)) (node (lf 1098999269653364932) (lf 1044926379994841126) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 114852565098911132447113276) (lf 918844288233209928))) (node (node (node (lf 11208417415) (lf 131952938975262) (lf 11208417415) (lf 11208417415)) (node (lf 35737953443865) (lf 846773496096194568) (lf 35737953443865) (lf 35737953443865)) (node (lf 1892547) (lf 1153052359107919932) (lf 1892547) (lf 1892547)) (lf 3244331)) (node (node (lf 14295408787) (lf 954863188104085558) (lf 14295408787) (lf 14295408787)) (node (lf 125908377247941) (lf 96767761825806) (lf 125908377247941) (lf 125908377247941)) (lf 68727060930667) (lf 3244399)) (node (node (lf 86441664369572064459407374) (lf 9298239982621621616704) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 130306960629901) (lf 103364830920760) (lf 130306960629901) (lf 130306960629901)) (lf 8892402629997261095088) (lf 11544059944)) (node (node (lf 8707709974640019669132) (lf 14161674416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5973385241) (lf 8707709972986590625834) (lf 5973385241) (lf 5973385241)) (lf 16779165886) (lf 1135030262339436640)))) (node (node (node (node (lf 1138821) (lf 927836091439497240) (lf 1138821) (lf 1138821)) (node (lf 855780697633505422) (lf 1098994320709419076) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1810525) (lf 1044939578966605886) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 10403029131) (lf 954875276826345502) (lf 10403029131) (lf 10403029131)) (node (lf 16980091053) (lf 8560136001704948105224) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3293509)) (node (node (lf 12282175639) (lf 1135020367338766414) (lf 12282175639) (lf 12282175639)) (node (lf 12101532535098123534344) (lf 1153029266276384782) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 9298240007367613317292) (lf 3506557)) (node (node (lf 1026915284114751620) (lf 114358336774152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071970524325265550) (lf 1153012775078117412) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549845) (lf 123158389948512))) (node (node (node (lf 4630585349) (lf 9298023787849274884120) (lf 4630585349) (lf 4630585349)) (node (lf 12685041829) (lf 936830095480487944) (lf 12685041829) (lf 12685041829)) (node (lf 2072797) (lf 8707718984583891894322) (lf 2072797) (lf 2072797)) (lf 3195157)) (node (node (lf 918828891447050372) (lf 116559775957032) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 175926223028284) (lf 738678309214519308) (lf 175926223028284) (lf 175926223028284)) (lf 1071984270166769830) (lf 3424599)) (node (node (lf 720660063086346376) (lf 9298059833138968330294) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663051) (lf 1044925284241702948) (lf 1663051) (lf 1663051)) (lf 1958119) (lf 927848735823216664)) (node (node (lf 57727112241161) (lf 116009886548010) (lf 57727112241161) (lf 57727112241161)) (node (lf 1728595) (lf 1044949473765949476) (lf 1728595) (lf 1728595)) (lf 1007731) (lf 918839888039215168))) (node (node (node (lf 13221798021) (lf 109955994943518) (lf 13221798021) (lf 13221798021)) (node (lf 31339772698647) (lf 1153011673687425032) (lf 31339772698647) (lf 31339772698647)) (node (lf 876647) (lf 8707746011679214305340) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 12013707411) (lf 1135012667535654952) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 114358604988428) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3178857)) (node (node (lf 12684796045) (lf 7822338327135587500096) (lf 12684796045) (lf 12684796045)) (node (lf 59928551661581) (lf 97868347342898) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363537) (lf 109964249595934)) (node (node (lf 130303739125901) (lf 950362886877184042) (lf 130303739125901) (lf 130303739125901)) (node (lf 729159) (lf 936853187238281254) (lf 729159) (lf 729159)) (lf 9445872513900345131196) (lf 1135017068199903304))) (node (node (node (lf 2751668233) (lf 918834384642424862) (lf 2751668233) (lf 2751668233)) (node (lf 4094058539) (lf 1098975075229401096) (lf 4094058539) (lf 4094058539)) (node (lf 1990851) (lf 1044949475510779966) (lf 1990851) (lf 1990851)) (lf 3178809)) (node (node (lf 10268876933) (lf 900825490133680192) (lf 10268876933) (lf 10268876933)) (node (lf 8412670170696942895236) (lf 114359947870222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429734148749317144652) (lf 3457393)) (node (node (lf 123158188531864) (lf 9298113886230101524552) (lf 123158188531864) (lf 123158188531864)) (node (lf 8707854109071898132620) (lf 114361827065916) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662515) (lf 107215269134376)) (node (node (lf 11879669903) (lf 950367285460631602) (lf 11879669903) (lf 11879669903)) (node (lf 761931) (lf 1153025969620500522) (lf 761931) (lf 761931)) (lf 2105585) (lf 864774695634059288)))) (node (node (node (node (lf 1138823) (lf 7084369463003828371480) (lf 1138823) (lf 1138823)) (node (lf 1071961176731336846) (lf 17181573215) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 6241820749) (lf 140750643134532) (lf 6241820749) (lf 6241820749)) (lf 3383707)) (node (node (lf 13624270987) (lf 1135020364117164062) (lf 13624270987) (lf 13624270987)) (node (lf 4362592311) (lf 1153025967338799112) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3457353)) (node (node (lf 1253401) (lf 1080987067414872160) (lf 1253401) (lf 1253401)) (node (lf 110514274869385) (lf 140751448162318) (lf 110514274869385) (lf 110514274869385)) (lf 1648379043718709326) (lf 107212584501272)) (node (node (lf 10847144904496058220550) (lf 140746615939080) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 123709085573321) (lf 114361021792292) (lf 123709085573321) (lf 123709085573321)) (lf 2007253) (lf 138551552737404))) (node (node (node (lf 2483200005) (lf 9298059816646293913624) (lf 2483200005) (lf 2483200005)) (node (lf 16443138197) (lf 87970057486344) (lf 16443138197) (lf 16443138197)) (node (lf 1843297) (lf 114361826246712) (lf 1843297) (lf 1843297)) (lf 3424537)) (node (node (lf 5301854223) (lf 864791188308672552) (lf 5301854223) (lf 5301854223)) (node (lf 106115557105825) (lf 855771899526365196) (lf 106115557105825) (lf 106115557105825)) (lf 13282160193960349040680) (lf 3490139)) (node (node (lf 1269787) (lf 9298077847537477845046) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 1044926383753330726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 62129856946281) (lf 1080971123154092056)) (node (node (lf 57728185999369) (lf 17181179987) (lf 57728185999369) (lf 57728185999369)) (node (lf 1990867) (lf 1153049058962374692) (lf 1990867) (lf 1990867)) (lf 16980599019) (lf 927848738507571264))) (node (node (node (lf 2617368583) (lf 131948911853598) (lf 2617368583) (lf 2617368583)) (node (lf 105015642742935) (lf 936839991085285384) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 1071971073140834364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 46730922074131) (lf 1135019264605519912) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115941660810297348) (lf 936853185493450764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846266603) (lf 3342697)) (node (node (lf 990895282853200020) (lf 8265069192104676802624) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 130305886871749) (lf 13960085664) (lf 130305886871749) (lf 130305886871749)) (lf 132507057856689) (lf 113262784528414)) (node (node (lf 103915728511117) (lf 1062965521945559082) (lf 103915728511117) (lf 103915728511117)) (node (lf 581655) (lf 140751448358950) (lf 581655) (lf 581655)) (lf 9445872510601273245884) (lf 1008919579315667022))) (node (node (node (lf 110511187370119) (lf 918839882200645662) (lf 110511187370119) (lf 110511187370119)) (node (lf 4228276267) (lf 8560090965708674318344) (lf 4228276267) (lf 4228276267)) (node (lf 7315726437) (lf 1062963874422947908) (lf 7315726437) (lf 7315726437)) (lf 3195197)) (node (node (lf 14295408773) (lf 1008911881190768704) (lf 14295408773) (lf 14295408773)) (node (lf 13893181639) (lf 882802293517877262) (lf 13893181639) (lf 13893181639)) (lf 130307900154029) (lf 3178869)) (node (node (lf 417827) (lf 9298113888429124780108) (lf 417827) (lf 417827)) (node (lf 12322920488879339946054) (lf 114362363936836) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 68727329415253) (lf 116561319460904)) (node (node (lf 16040468647) (lf 116011630624824) (lf 16040468647) (lf 16040468647)) (node (lf 104576584825608356753915930) (lf 1062963872678117418) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17249050865) (lf 1134990677302820888)))) (node (node (node (node (lf 1204363) (lf 8855256894083166552088) (lf 1204363) (lf 1204363)) (node (lf 16174817457) (lf 630578718380752904) (lf 16174817457) (lf 16174817457)) (node (lf 15101305037) (lf 134154378674292) (lf 15101305037) (lf 15101305037)) (lf 3326221)) (node (node (lf 5167489035) (lf 1080987063388209182) (lf 5167489035) (lf 5167489035)) (node (lf 12953575607) (lf 1062963870396416008) (lf 12953575607) (lf 12953575607)) (lf 1892455) (lf 3391821)) (node (node (lf 10330573028832560988180) (lf 7527136373262611120182) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 114912455598217) (lf 114361021661204) (lf 114912455598217) (lf 114912455598217)) (lf 16175194343) (lf 107213927677976)) (node (node (lf 15503646887) (lf 950362884863918092) (lf 15503646887) (lf 15503646887)) (node (lf 132505178579145) (lf 114360215601188) (lf 132505178579145) (lf 132505178579145)) (lf 17248985321) (lf 927841589735833654))) (node (node (node (lf 10000343173) (lf 8855392002071987912728) (lf 10000343173) (lf 10000343173)) (node (lf 103366039732372) (lf 1044923083607834632) (lf 103366039732372) (lf 103366039732372)) (node (lf 193520556818524) (lf 114362363183160) (lf 193520556818524) (lf 193520556818524)) (lf 3408159)) (node (node (lf 1006739465) (lf 1008906378532012072) (lf 1006739465) (lf 1006739465)) (node (lf 1153027620231151776) (lf 936842190377009164) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 15638257865) (lf 3408225)) (node (node (lf 10805797013) (lf 8855446061760190873654) (lf 10805797013) (lf 10805797013)) (node (lf 15772278987) (lf 846770199171924010) (lf 15772278987) (lf 15772278987)) (lf 202317723713640) (lf 13086556190)) (node (node (lf 11611234443) (lf 950352991003951142) (lf 11611234443) (lf 11611234443)) (node (lf 102762974726248130400632900) (lf 1044931881714122790) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329366077) (lf 1008913531800387648))) (node (node (node (lf 13355786375) (lf 109962706092062) (lf 13355786375) (lf 13355786375)) (node (lf 104465886920854) (lf 936842190108573704) (lf 104465886920854) (lf 104465886920854)) (node (lf 1876163) (lf 1153049060572987452) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 10268876947) (lf 1135030259721961512) (lf 10268876947) (lf 10268876947)) (node (lf 112713432342661) (lf 1071971069919608844) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819) (lf 3309933)) (node (node (lf 10551960965571011592206) (lf 8855392024062220468288) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724033677) (lf 17181311136) (lf 114912724033677) (lf 114912724033677)) (lf 141303419314353) (lf 131952334995486)) (node (node (lf 6936768500368374268044) (lf 14161412152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1630359) (lf 936846590436851754) (lf 1630359) (lf 1630359)) (lf 16846282943) (lf 1080980471888609364))) (node (node (node (lf 109960357789828) (lf 1080969471201902622) (lf 109960357789828) (lf 109960357789828)) (node (lf 11585104751532353863706) (lf 882780298319167496) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 7852630117) (lf 3440961)) (node (node (lf 2080579607) (lf 954873083708735560) (lf 2080579607) (lf 2080579607)) (node (lf 13893165191) (lf 936846588557803534) (lf 13893165191) (lf 13893165191)) (lf 139104127590573) (lf 3252619)) (node (node (lf 1466531) (lf 9298167932724164952142) (lf 1466531) (lf 1466531)) (node (lf 131405666967755) (lf 134154378543220) (lf 131405666967755) (lf 131405666967755)) (lf 1675407238955302996) (lf 138551552344104)) (node (node (lf 12819194023) (lf 1062965523153518652) (lf 12819194023) (lf 12819194023)) (node (lf 1810587) (lf 140749435174962) (lf 1810587) (lf 1810587)) (lf 17248821441) (lf 954846689523728408))))) (node (node (node (node (node (lf 155659) (lf 864785696656195608) (lf 155659) (lf 155659)) (node (lf 12819161231) (lf 114361960652862) (lf 12819161231) (lf 12819161231)) (node (lf 1663131) (lf 1062952877964492860) (lf 1663131) (lf 1663131)) (lf 3227907)) (node (node (lf 2885787659) (lf 1008916274136809502) (lf 2885787659) (lf 2885787659)) (node (lf 1581245) (lf 1098953083654176776) (lf 1581245) (lf 1581245)) (lf 6778560549) (lf 3195205)) (node (node (lf 3691241495) (lf 1135019267827138636) (lf 3691241495) (lf 3691241495)) (node (lf 57729259970569) (lf 936853185627668494) (lf 57729259970569) (lf 57729259970569)) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 74772361183240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 936862535504150670) (lf 747687701855387684) (lf 936862535504150670) (lf 936862535504150670)) (lf 16980549875) (lf 113262785298510))) (node (node (node (lf 1089541) (lf 7822284261949826400280) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 1152999579059339272) (lf 16308953267) (lf 16308953267)) (node (lf 1810645) (lf 936852088531943474) (lf 1810645) (lf 1810645)) (lf 3490065)) (node (node (lf 11610988677) (lf 109962706092072) (lf 11610988677) (lf 11610988677)) (node (lf 35738356260921) (lf 1153051256106614792) (lf 35738356260921) (lf 35738356260921)) (lf 15638257863) (lf 3375445)) (node (node (lf 84122774184073) (lf 9298023804341949300790) (lf 84122774184073) (lf 84122774184073)) (node (lf 1044945627757707400) (lf 747687708834709540) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1958123) (lf 900827138058944536)) (node (node (lf 57727112241189) (lf 116010289053710) (lf 57727112241189) (lf 57727112241189)) (node (lf 1080987069898670284) (lf 1153024869706203172) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17181868264) (lf 1135014320695902262))) (node (node (node (lf 13221601413) (lf 11543052318) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 738665109437841416) (lf 1499191) (lf 1499191)) (node (lf 140752589652128) (lf 8707718990081450033212) (lf 140752589652128) (lf 140752589652128)) (lf 3178789)) (node (node (lf 1204243) (lf 927847081589604392) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 140749300662284) (lf 1614019) (lf 1614019)) (lf 1925227) (lf 3539297)) (node (node (lf 12684894349) (lf 8265042170506912530496) (lf 12684894349) (lf 12684894349)) (node (lf 42336231399437) (lf 1062942981286101034) (lf 42336231399437) (lf 42336231399437)) (lf 141303419363561) (lf 105564055535646)) (node (node (lf 130304007577771) (lf 116010289283114) (lf 130304007577771) (lf 130304007577771)) (node (lf 990909030104334484) (lf 140748628885542) (lf 990909030104334484) (lf 990909030104334484)) (lf 141304224768237) (lf 954873085252239432))) (node (node (node (lf 13356032135) (lf 138550008840222) (lf 13356032135) (lf 13356032135)) (node (lf 1405154423445192728) (lf 882802293115224072) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1990891) (lf 1153055657642852412) (lf 1990891) (lf 1990891)) (lf 3309867)) (node (node (lf 10268876933) (lf 1008906383632629814) (lf 10268876933) (lf 10268876933)) (node (lf 8412670172896167502018) (lf 87970460139534) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129722712141) (lf 3285391)) (node (node (lf 12953329817) (lf 7822347338732888768584) (lf 12953329817) (lf 12953329817)) (node (lf 8707854109071898132676) (lf 13959954488) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1990771) (lf 13087637544)) (node (node (lf 8707709976289488437388) (lf 129756533489772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510288969) (lf 1153024870108856362) (lf 6510288969) (lf 6510288969)) (lf 2105597) (lf 1135030264486920288)))) (node (node (node (node (lf 1204357) (lf 954857689203769368) (lf 1204357) (lf 1204357)) (node (lf 1071961176731369638) (lf 140751649931332) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 6510321749) (lf 1062953977476120638) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 11476770955) (lf 1008918473160097822) (lf 11476770955) (lf 11476770955)) (node (lf 2072765) (lf 8707709954294892953608) (lf 2072765) (lf 2072765)) (lf 15638241445) (lf 3342661)) (node (node (lf 12282159251) (lf 1008922876307046484) (lf 12282159251) (lf 12282159251)) (node (lf 12101532535098123517960) (lf 1044949472289554446) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1957999) (lf 3539325)) (node (node (lf 1368103) (lf 116012436488200) (lf 1368103) (lf 1368103)) (node (lf 114912858317001) (lf 936842191987621924) (lf 114912858317001) (lf 114912858317001)) (lf 2072821) (lf 131952939393136))) (node (node (node (lf 1409392645) (lf 7600959361861928157208) (lf 1409392645) (lf 1409392645)) (node (lf 16443220147) (lf 738678308946083848) (lf 16443220147) (lf 16443220147)) (node (lf 794719) (lf 1153025970157371442) (lf 794719) (lf 794719)) (lf 3227925)) (node (node (lf 1171471) (lf 123156845821992) (lf 1171471) (lf 1171471)) (node (lf 175926223028280) (lf 96767761809420) (lf 175926223028280) (lf 175926223028280)) (lf 1908841) (lf 3359067)) (node (node (lf 87971199107220) (lf 7822338321638029361206) (lf 87971199107220) (lf 87971199107220)) (node (lf 5302231115) (lf 140748495519780) (lf 5302231115) (lf 5302231115)) (lf 16040911055) (lf 954870333587488792)) (node (node (lf 31338833158153) (lf 14161412256) (lf 31338833158153) (lf 31338833158153)) (node (lf 696403) (lf 1062963872275464228) (lf 696403) (lf 696403)) (lf 1007723) (lf 918839882200670272))) (node (node (node (lf 7231862348606289805445) (lf 112155286634526) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424767508519) (lf 792724803009429512) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 1153029269363392572) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 12013723795) (lf 927851479636181032) (lf 12013723795) (lf 12013723795)) (node (lf 46734412161093) (lf 936852085981806604) (lf 46734412161093) (lf 46734412161093)) (lf 7449960491) (lf 3211625)) (node (node (lf 14832279693) (lf 8265060184905422045248) (lf 14832279693) (lf 14832279693)) (node (lf 12249124504285601153092) (lf 11812470840) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 132507191877809) (lf 112161125400606)) (node (node (lf 103915728511141) (lf 950363986388828202) (lf 103915728511141) (lf 103915728511141)) (node (lf 729111) (lf 1044949473900167206) (lf 729111) (lf 729111)) (lf 9445872513900345000124) (lf 1135017070347386952))) (node (node (node (lf 4899151881) (lf 1080963973643681822) (lf 4899151881) (lf 4899151881)) (node (lf 8254890035) (lf 140749300629512) (lf 8254890035) (lf 8254890035)) (node (lf 1990819) (lf 1062963874020294718) (lf 1990819) (lf 1990819)) (lf 3277113)) (node (node (lf 117108257235077) (lf 918839888643194944) (lf 117108257235077) (lf 117108257235077)) (node (lf 8412670172895966150788) (lf 140748226936846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13429788191944845590604) (lf 3482023)) (node (node (lf 303139) (lf 9298167929425630068808) (lf 303139) (lf 303139)) (node (lf 8707854107422429315212) (lf 1062952876890751036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16846315699) (lf 109964249595944)) (node (node (lf 16040468651) (lf 1062965522482430002) (lf 16040468651) (lf 16040468651)) (node (lf 761883) (lf 936856486041649194) (lf 761883) (lf 761883)) (lf 2105569) (lf 900803493189894168)))) (node (node (node (node (lf 1204359) (lf 7379517368183718068248) (lf 1204359) (lf 1204359)) (node (lf 1071961176328683662) (lf 1062977069569114216) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8389369941) (lf 127557308907624) (lf 8389369941) (lf 8389369941)) (lf 3178765)) (node (node (lf 13624500363) (lf 1008922871206674462) (lf 13624500363) (lf 13624500363)) (node (lf 4362592287) (lf 936856483759947784) (lf 4362592287) (lf 4362592287)) (lf 16443547845) (lf 3539273)) (node (node (lf 31337759285257) (lf 1135030262943416416) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912455614601) (lf 114359947919380) (lf 114912455614601) (lf 114912455614601)) (lf 1648379043718676558) (lf 89620398538776)) (node (node (lf 88859811120682653817520134) (lf 950352989259120652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 132505178595529) (lf 1044931881579905060) (lf 132505178595529) (lf 132505178595529)) (lf 139104664461525) (lf 864791194952532022))) (node (node (node (lf 4630683653) (lf 7822338305145354944536) (lf 4630683653) (lf 4630683653)) (node (lf 12684927125) (lf 846764700003172360) (lf 12684927125) (lf 12684927125)) (node (lf 1585320401457348696) (lf 1062952873400696888) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3473689)) (node (node (lf 13892706443) (lf 900819985864507432) (lf 13892706443) (lf 13892706443)) (node (lf 141300197728433) (lf 114359947853836) (lf 141300197728433) (lf 141300197728433)) (lf 108807456308923179341512744) (lf 3539291)) (node (node (lf 253979) (lf 8855364996966898057270) (lf 253979) (lf 253979)) (node (lf 13893214411) (lf 140748629737510) (lf 13893214411) (lf 13893214411)) (lf 1657386792662171752) (lf 1134996726496591896)) (node (node (lf 10920940888539839889416) (lf 950352990869733412) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1728659) (lf 1153014974235623462) (lf 1728659) (lf 1728659)) (lf 2056435) (lf 954868679756480547))) (node (node (node (lf 9597689991) (lf 138546786926622) (lf 9597689991) (lf 9597689991)) (node (lf 104465887019174) (lf 8560036922513145774088) (lf 104465887019174) (lf 104465887019174)) (node (lf 1892581) (lf 1098992670905106492) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 1243006692703223812) (lf 1135020364117164072) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97926681115943859833552900) (lf 1153025967607234572) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726091) (lf 3178861)) (node (node (lf 990895282853200012) (lf 8855365002464456196160) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 130305886871693) (lf 127555161292904) (lf 130305886871693) (lf 130305886871693)) (lf 141303419347153) (lf 116561319460894)) (node (node (lf 130304812916909) (lf 1071972721200316458) (lf 130304812916909) (lf 130304812916909)) (node (lf 103367511432038938879508502) (lf 1153049059096592422) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17249034479) (lf 1135020366734786638))) (node (node (node (lf 110511187370117) (lf 927847081589604382) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104751533025017882) (lf 1153019370268934152) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 7852597349) (lf 140751448604740) (lf 7852597349) (lf 7852597349)) (lf 3350935)) (node (node (lf 1745045) (lf 1080969475228827712) (lf 1745045) (lf 1745045)) (node (lf 15503794375) (lf 114361021612046) (lf 15503794375) (lf 15503794375)) (lf 132507057823917) (lf 3195253)) (node (node (lf 1351843) (lf 9298167931624653324364) (lf 1351843) (lf 1351843)) (node (lf 12322848423038629232654) (lf 127557308776552) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 68727329300565) (lf 123156241842216)) (node (node (lf 12819243151) (lf 950367286131720252) (lf 12819243151) (lf 12819243151)) (node (lf 1810643) (lf 1071971071932874794) (lf 1810643) (lf 1810643)) (lf 17249050849) (lf 94568200863768)))) (node (node (node (node (lf 1335435) (lf 9297978751853001097240) (lf 1335435) (lf 1335435)) (node (lf 131954281685164) (lf 936825697433911304) (lf 131954281685164) (lf 131954281685164)) (node (lf 16980386013) (lf 17181573296) (lf 16980386013) (lf 16980386013)) (lf 3375377)) (node (node (lf 5167489029) (lf 1135030259721961502) (lf 5167489029) (lf 5167489029)) (node (lf 12953575607) (lf 1071971069651173384) (lf 12953575607) (lf 12953575607)) (lf 7449944167) (lf 3359055)) (node (node (lf 84628054252196339615170568) (lf 7600923349557583544374) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 128106595131529) (lf 8707709960891962720276) (lf 128106595131529) (lf 128106595131529)) (lf 16175194319) (lf 878301993096364056)) (node (node (lf 15503515783) (lf 116012436520972) (lf 15503515783) (lf 15503515783)) (node (lf 132506252353741) (lf 1044925280483213348) (lf 132506252353741) (lf 132506252353741)) (lf 17181868264) (lf 927848737836482614))) (node (node (node (lf 11074084997) (lf 9298113859841822457880) (lf 11074084997) (lf 11074084997)) (node (lf 134153036513444) (lf 1062937482117349384) (lf 134153036513444) (lf 134153036513444)) (node (lf 193520556818520) (lf 127557308317752) (lf 193520556818520) (lf 193520556818520)) (lf 3440927)) (node (node (lf 149534520999944) (lf 1080963973643681832) (lf 149534520999944) (lf 149534520999944)) (node (lf 9445602264933595480224) (lf 1153014972490792972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16175145189) (lf 3440993)) (node (node (lf 10805797005) (lf 9298167919530025418806) (lf 10805797005) (lf 10805797005)) (node (lf 13893197963) (lf 855777398426681386) (lf 13893197963) (lf 13893197963)) (lf 202317723697256) (lf 11544059934)) (node (node (lf 15772000427) (lf 950362886608748582) (lf 15772000427) (lf 15772000427)) (node (lf 102762089264516544363790356) (lf 140749300875302) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 14020088513050675347548) (lf 1080969474624847936))) (node (node (node (lf 10134610055) (lf 112161729380382) (lf 10134610055) (lf 10134610055)) (node (lf 35737953558569) (lf 8560054936911655288840) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 8781713131959281877052) (lf 1876131) (lf 1876131)) (lf 3424553)) (node (node (lf 10268876947) (lf 864791195556511798) (lf 10268876947) (lf 10268876947)) (node (lf 125908377215173) (lf 140751448145932) (lf 125908377215173) (lf 125908377215173)) (lf 16040943787) (lf 3342701)) (node (node (lf 10551960982613777399830) (lf 9298113881832055013440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130306155323533) (lf 846774597218435122) (lf 130306155323533) (lf 130306155323533)) (lf 132506789224625) (lf 131954482479134)) (node (node (lf 8707709976289488486564) (lf 116011094638652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14094483606) (lf 8707664936990316838954) (lf 14094483606) (lf 14094483606)) (lf 17181917422) (lf 1135023667417153620))) (node (node (node (lf 109961364447366) (lf 1135012667535654942) (lf 109961364447366) (lf 109961364447366)) (node (lf 1548349) (lf 114358336552968) (lf 1548349) (lf 1548349)) (lf 7315693637) (lf 3506497)) (node (node (lf 1677910023) (lf 1008916279237279816) (lf 1677910023) (lf 1677910023)) (node (lf 15503777927) (lf 7231970431693979353102) (lf 15503777927) (lf 15503777927)) (lf 130307497500845) (lf 3449251)) (node (node (lf 1351717) (lf 9298239993616737894484) (lf 1351717) (lf 1351717)) (node (lf 114912858300559) (lf 17181573280) (lf 114912858300559) (lf 114912858300559)) (lf 16980549875) (lf 100067102187574)) (node (node (lf 11476983951) (lf 1071972722408276028) (lf 11476983951) (lf 11476983951)) (node (lf 1728715) (lf 13960085560) (lf 1728715) (lf 1728715)) (lf 3162371) (lf 1008889885857480728))))))
set_option maxRecDepth 524288 in
private def p23038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29fa0eac1d514fe0934524816f03ae241c52e41d794fe0934524866b03ae2952335ca8b03e219aa367c4cf131d009e1268a4902de009a0eac6cf14aa263452e81f103a91b3e4c68a5d14fe093452481d78346075c0fb8663944a180602a816f0c020654224844d03061bec4c7460182de194c32a87010e06191c33181830896263a0ebca9303aa1b3a013c1830dbe06042408aa1004e2a720eac24d149205bc0eb81d5153a180450f499180be0f7a4c7c0890375263653f824d149205bc483c1c7038a2a7450f84810062061c32387010ca6195e1268a4903d207ac52a8a930346195a37dccd90c8d1a3635c868c8da31434323436582de061a1abc35706ca102a300c4cd010e180436846f9894212e237bc4cd09dd0bbe16183bb05a905360188a2d029a287a013c491049a29240138039006a00c454b8a2d143e0b1c1e182ee8dbf05bc24281828cc32a7c25184cf0cc11b6629985028da3191c1268a4900622a4c0b7818709022a7453481d70d9f09ac54546cb891613122a0c54109891ab60b7847b030d019e03381a08d57012c653460f8c1e1bea33ac6fd0da119860b986530cc2065400181ba8cd709ac54946698cca10dc65a45ff8bfe0022301c6030011064e0b88193032a094402a8a930402289232bc1710496064c0c884a300aa2a7c1028a248c730b1c177c36305dd0b5e161848307760b5a1b0c36106aa102a30bc7010cd1184e09086130c71175633586fd0cc917362e683fb0ba9185603183de8c230b1c177460b894a1312304c68b0c0b1b9c37c424d849a29a2300c6010cc206ea28cc60f0dbd14363808652896b0d0c05044378c12195a1ebc4550c1e1b2a1e5c50306e3135426b840a86071954159c7030cc509361268ccd049a0a0c135827514e608b4545428383d22972126c24d15420acc1818a93049a2a841348282860709345508239151607ac52e823319910ace11c8a8a850708cc539424d94aa0dc45168ccb14fe05dc2b9850d04962a4c1268a9b091e33040c68a97008a0eec66e855515460acc10f424f99b2185a126cccb19aa29cc53f824b152608b45458171094206ac12685bb0b7a2a7455184950ab2141426384d914ba07dc5128089196a195430286630375093653f81ab094211dc1b88a2d050612e418086750afa1bd4300865314fe11dc1b88a2d0356128414184b9060219d42be86f90c161a2c25a824f049a15cc367830506062a5a182c2c7009a126c175430386e228b41808675199629fc0d584770ae626444c6898f05860b3401b830506060b5c1eb86ab0d5a185430886bb0d420f2c28c8a9d069210dc4898aa30bee243a28cc6e10a6612844c884950a0e131c26984d9153e297465a8519065e0dda367c371145a0d0c3678a97058600dc16b46cf86e2263c163804d09361a14176467587720eec54b862d858e013424d82ec850711dc66a8a7306e228b436686cf0c021814329862d0cea1b6437b857d0af20ee41dd8451152e0b1c026849b05de0d0c116828309de2a72141ca8b06c6287c141802f14fe06ac250817104c2035c00281948a1b143452a468588460f22286c371145a332c53f8cc1152e0b0c24180370776143454d84a10356241c2be85bb19ae194c30086850d9a0b5c25a83430a6613ac2848a9c99af29fc0d584a1198f05c40c94907835612840b886f50c02194c0c9450d86e228b46658cc1152e0eec2418cd514e615cc0bb848f031a0034022822d143e241c66e8cd719b629742dd80870a1a0d0c6634cdd943e2a5c4c78a9d06d60d3448183cb884e0f2a66dcccb19822a5c1b88a2d0776123c66a8a7302ee08b40c68045143e241c006848302e2335c52e8087198e0d0c28384c70afa06ec37a8cd98e02198266bc4d90381241e5458a1f152e15cc2aa855d153a0dac2de834d120e240c21385d499ab05c41b88a2d199629fc06485690492088c33486010dea330454b8483077615ea1b8cccb02ee01241b88a9d092a0632666c1f115250dc61b88a1f028628ea1b8c37114ba01246658cc10136138c6658177152e0dac1a6818d199629fc2478a9b115206ac0f48a5486e3333411b8a8a86d70dc41fc836a99a332940ac4ccb99962a5c24d81d3153a073c54581d1143e070c52e8189199a09b45398233154211f455085bd145a00bc04384cd131e3344669c4ef01421b7430dc6b90c353346163834305de333e21383c8999b08c46644ccb83a2287c0e18a5d010e074c54e81cf151611fc1a68cc7199309b45394cc780660b0c1188233145a2a841dd80a105ae331630c86898dfa1a22661c087014133060bb804d0936063265fc6db197b1bf43254cbb890200d40c34cb98c2e028265bc41b0889142628484590a1932d60b98055032932ce30f8cb18e2218ea657cc4318b20a9c6394cad80a612840ca415382fa329401280cd02a532ae145818901e6091234ac6ef0d2932a61d883de994f0b1c1e1849705dd136e26e84db0815329609c813b0049328e35e8ca18e121aa264fc7090d79327619f838c993703c40984c9985ea0cdc1c78386992f0e6c64ac41d0885324e5278a63035629aa648c1210c761c443194c8f893e133c2894c8d89e613f42394c8b85323212644c42f07c2103c21d4c87882210f2642c10702bd320e21783e9087d32062178c7f87d210da046c08d0122102a63ec16f0309) (q (ReplayFast.packedGroup 6 0x343612f82ae9a171694684c4a707bd341e03580c29a0b3264478460d80121ae43064c9f8866327a455c59b1155340e2448472990b0ebc06983c08d2b0bd464246378d2a18da680c6830c51048e0a5807f024629ba67fc7110d3d33f601e80789013052c03f8a63024701b403888088233048c1e7811899f7333433e46ed8dde1bb267cc5e70bc122ae1d884251155324e5de81b519250ad614b80fd05560ad4516470787e619ea07cc0f90e0d33be19b840a8bd717ac6774cf78b360f2267ac337075533ce14082aa99e3057c15a82ae8ce71c243394a9f875e0b3c1de4a73884e2a7a4c6c29914e62632667c3b1199d0e861d0844294e718ec1408a728d031a0c34046a38dde1a8a677c5b10bc133b6037812099d712a42624ce9876222aa673c08d00493396074865299c703a4097439f883a0e7c2214ce187aa046a21cc3e70871337e13b822104b115fe33c867f0e221b1431d86c30afe057a322c6830c89336e20485ce99ab1afc666c6ff0c6922962108a548e0f0394012414b82961c1c4528ca38be2168264fc0fd02be2bfc63f4c858a3e0e1257fccd50c752a5e2dc85b708e5190e3218ca305591a161d8868494ab0ec41e4498d820e28b2459c413116310bc35d843c878b0ec41e248af8d8a1b0a456c42d0b9522ae07583c8908f03f451647078e0e211a25fc5210bc5020617c83de80ff01fc0058080897712fc25d48a999061aec453c7110c7628b2451ca2d0c761c4433c85c48a83129424485408e0f052c38388b30fef179c2d0470788661c1c2f788af082610f436186c50cfe0a0414b82ac8ecb143c29e47078b42052e0a588468aff0f3c21d414b8afe16c44598a55114a0a042d4814b0fee10cc14b81370e0e19e4388863b0ce2321413b88a304420a8c14147078afe16c44598a55114a171614082ac8aff295445285730afe179c2f788b3115e10bc2098cdf087915fe2ef850f0eca22b40a587f7193e17140b488af19121af436187090d8a1c1c378857f116214f43b3c4af0b491d963b287670b021644285c5270a5a11ca0a5ca970b1e22cc4c688af0bde2954452814b0eca1d9c1dc8ccd0842160c2c98443108e1aa425d839f07420e642f185df1152229c17388ab0b720b3c05a850b0502158c0fb8afe999b163c459898d115e17bc52a88a50296087c1408c08931b26342078413199926361f4842f08761af43848707131a2954452857319b9162e2c1859308e515fe52a88a50ae61d943b385ed0afe22cc2c58cd78a42177a2c5c5a919b515fe2f6857f0b1616c466b4a558b8a17c452a85e30bbe0a4c14f85b1108e228c4598433026e321431d85fd02ce1c4445787f70d76338252ac8470b8a17f40b388af0fee03f452a863b0e221aec6414ce1882631fa52ac1370866057405a85311155171652a85c5108e338414b88a499c31714149814b0be20af22e2c5c5108d337e35e87090e0e33762d58cdb850217022e2ca97026e171266bc5df0d53146c28e84728b8b0f842e283af085e15cc64486bb0d7a1c44384863b0d52057c1e080fb01fa034c09787f699ab1c4435d4ccd915a16344594ccb807e0632664c2ab194f1b0c651c6c50cfd0ade0b482b6993f103c2e28169115d2a8626185a4953f03ac0aa45fd82d617f20a5c14b152f16544564a738e2219e41554a5d81ce037401245c5882e103c45982b7115d052e0a585730b8a29564578a498842111e2f78446943f1084223414b8296211a353c2f506511716207827f051e287a1f9c7090e0d052e143814b0fee05a445783f31319052e219814b028e0a1c45283af04fe15cc1f280fd026e28b431d863d0e221c2435387050d620a3c45984170b560ef42e283f5059a138c196834506de22a2516c433052e04dc0af45fd884217f42234a25861e1a4635487090d21287e45985ab0b82198c644498d8b1e22ca483c3af07c20f046518c888cd712942ef4663993e1c1a25dc4bb08e616e428d85de8ca7043409743f384fe104c4238573114a0fcc451810d0ca61c2438386618b56170232bc0b50185194e21986bd191210ec45683e70762229c075813103ae0c541ef43f3882610cc2b98595115a322435d86bd0e221c2431d870719160fcc2e0464b8afe162c23942b7883e17dc22342b58c761c4433c4283821a0962117c5950b41061601c818483af109c1e341d589560f7a033c1790956019a0c9c1bf08e5061e2448506804f29a40c38a93029a29cc0c987030c9209d452e81e914aa29fc1268a490346009a0c9c65514fe061c549814d14e6195c13a8a5c830f29a40c3824d149205bc0c98a5503fa08241038a5d153e289436786650dfa192c0134193832629741268a49004e18043238a250e02082c3304193829a29cc1018a9f0946064c3358652829b053453441cd89b2023c0e681c0829b05340f58a5d03aa093452481f103ee198c52a41d5829a061e53f824d1492068c0f88a54829b2a4c0eb814d15160a0c0c3414d94fe093452481b1153607540a68a9d0aaa08bc2d082b7043d075e54981d714ba09ac54581d514760ad455185ed043d19ae3808647004d0a0e51d82b91545075e01386470e02194c0eb418794fe0754153824d149222940d1826b050629520a6c24d1492120453f816f034629540f98a2503d2297426680890376199437e864b030e32ec0a641d78cae) (ReplayFast.packedGroup 6 0x14c41c646e190b623cc47a83e10dc223b447b840f1a421afc68c86c71a021b04376806b029612c4187830d018614f416782f105e602bc28788ef11e2356e19b838c90b7048c09888f511e60f842078d210d7632c442d4d5789361842370cd570dc13566084812e9aaf17b45504d558d461b02693c3d506ed237e074813290b7048c08688df10b6341614d88f9826e201a21dc10b08751b8637088f2915b13ac69346e191ea0f842078d210d7632c442d86e111f21e0c3c285e70b6222b46a885de91f3341447c4d4f86f60de41ea83f102b923e631d8293026e0582370c8f511ee0f842078d210d821bb435e83f311f21b8447784eb1a0e353c6934d5385ea0e9a6a7c5730b45341e257853e8dc323d41f0840f1a421b1c680885b1a0a341c42d8d051a9e23d41f0840f1a421aec65881230f061e1437081310b4a03ec26084bd02c62a5c14985e08dc323d41f0840f1a421af465081230dc223d447b83e1081e348436086ed0d7632c409187830f0a168c09884af098212f407d8a9702c614f4149850f0bc91b862ce86e10261354629685270c9522b62f385b1115a167c2ef848909a6141a6a7c0e9024528961678415144a0efa350c0fd016a046c66686a09a9b10840ab4d3b872e34ea6a5c2f3016a1a8468c830c99c30c3c18683bb19c11b861ee83270dc2168a6a4c40506dd351e020807a8d9302d43644d458bc2177c149850f02c60de46a1c6a30c81020602f8080990b15cc6424d2387e20d422b8c2270ae1107e20f8d228bd317a42d882a30bc1341605780b51a09350601e807a8d231a441de4225821e0892699c0a51a6534fe09b815c8d4318fc35086c89a3f04dc68f4d3d89c614ea69dc2f5070d1b862b986e09a670cec1b44d2b85e60dda693c5ab0b7d1b8616683bc822304443704d238bee110a689ccb102c533e61df8ca10d7a348267ac4eb0a75335614d815e999712bc2d14225844a034265dc49705d532b619b838499170bcc1bd4c87884211124cac3f106ed263e23d8c7c829b0534126823e920f123417547118bfe18aa384ccb10d76088a381c32f06e91c0617a83228dff098c66a46fd807a01041e346ef80ba0f7a373c2e507891b8608780248dab17b469346c9886234ca362c42f190d15fe217857e897717b425d46b9881e241a34ac3970d29061624381848d6f05c44c746b5835a32b221fc16f197505862198160832305c40c84223885e10fa0bac175044506560b88194833305c40cc41bb82e606ea169c2c305a50b5616182d4830705bc0c1437788620dda1e0c3af07810ef61d783bc887b10bc21e4165886605920aec43302b9058e219816286f710c41bd437588620dd21bcc43106f106060b781808d5f1b1435746278d8a189a004c6fd001118be37e862e8c071c0c30146878e061a1a324c7030c91189637786248cbf1bfc32f46998e121a6234ec7090d391a6e388869a8ce31c4433846778cee1b52347c6770d1d0cd635c83348cdf1b9c33746318dce18c222ac70108a917fe38085fe8d671c0437044558d9211521fac6b707e91ac635983f48d5f1ad41fa469b8d5e0fd234cc6b107e90cd634d83348c0f1a6419a40098c0e0022404c4a1032f05c40cb4439885e10e2403c10702bf10cc0af46cf8866322a361c16919c9075e1d881d685af00dc16b469f82e61b3a173c2c705cd0bb616382ec8ae30ed42b840d1876e03420c6c177031906860bc81a0878f0ec41e3434185960d02174c2c705d10bae16382ea838305ec0e0422b82fa08aa31dc5b119f117e614f85ea839b05ec0e6443b804a2974084812c824710ec21088070296048c2fc839f0742110c47788ed00fe0e6442d806d132a23c4179832f016a0ddc34f87110c3e030a091c421043e18ec403814b00da048c2218a6f0d270c842d2463b8296201c036821f0c7601fc519844114d118ee2fb88f911ee087c31d8d2b1a4518ee0a5880700da087c3c184410c76237c5ff83c911e629a44f286930b3a0c6418f8c1d07be304c1dd811119fa2c72349c5a3182e164c0d88ccb17291a0e02083688c77098c5ff46358b7216dc28e84bb0b16169a21dc80711ea10ec1e488f319121aec38885ed0c76216a314c09b018910ee403814b0876098c46f806d11ea320c36386830c52030c31a88f5100e320c36386830c521afc37f86930d861b14378814b043e01b403f8a691a2633d41d4463590b602bc05a88f105460bd429885f5871a10142f2443b900e052c03688f5101210ec5448aa100fd10ee47a8809100e052c03683e9085e17d447c841308761afc37f8635024203f442d4809900e052c03683e9043e320c35f880917fe298c4ee86ff062e18d40908d3981f60f7a31dc63b026e347c14984be8793109c1d880f7079134de2758c7a9a6b01b40a54d3382ba0fc41bb43c98b2a0f2266ac10118ff0fa4217812119aa31fa67bc427076203dc67b4d3185ea0f7a697c6730c7934b618c83de9a5710741cd84449a53123c2624d278b4216942c184ba9a4b15cc2d04d2391de14242758b589a4310bc21d45cb8b3e172c25784e30a71347e21980fd02bd347666681209a3716d42d984729a331bfc3494d178bea16c466b4d158b1e1682689c8f7086a23b41d483e700e212c418680c30a7a0bc4057850f071934461db83de877f0ebc1df4cf1886633c2687c2f30619))) (q (ReplayFast.packedGroup 6 0x372e0df81bd1bb6372c0d04ddf825633f26eec32100f9376e232819f0049376602d80789baf016c02b82108e3706f438d4dd58d3e1bec1b245d58baa05d26e9c4a900b606826e8c4cd03751bfe26786fe89db13242764dcf807a01f26e6c6d11b7915a624285690af1372e00d84729b93014c6dd4dc7811206ea6e2c053032d370e1af8d1c9b83133c0dd4dbf893e12da6dec0551b77128c0ca4db98a66367a6dbc4f508e536d618083a29b6703a40984db180ae02ea6d7c031030136b637d81ba9b5706cc5314da9824e1e3a6d3c02b18f932fe2408da5197e13b26bcc49f08f635e46d2c03118f9368e18e83049b43059c0a84d9f89a6140a6a0c059024e35022c6c4250b1a0f126cec31f091a01041764d9b891212442cf4d8d87ce360a5e2c3e704452e2e21580ab02b12cd6020848d063e0baa52bc0eb078d292e52b8b9f171606a45254a57966a068c0d78a56966b2a040d28bc4965b1bb436045cd8926125c2e64a4f965a06cc0d38a4e965b36345224a3d947a2cd40d28b2c9b3309146cbc0cd0455365624a818c97db09b45f64d939a021b1a6c8c3910885363e0bb817b172136360d68b849b170de41f68d209b1310446904d87809201341e34d85884e0f126c1c4131a4135fe19f80249afb135c1a0415b8086011c1e3415182a20ff40ad4d79896e19dc3284d75969a2d441368b38900f13a44034d3f95fe320269ac52b05a534761c183a692230cbc1bc490189d616ac2e148ff82720d0420546a98d52059247ec50f11f70a842f146af8d5e1c32350c2f30d41238e2dc85e491c332f430c479189f2079a3c7c0cb02251e3602586108d4301bc350478b870e082c1c24719871e0da207ac2e101ea075a37fccd9037518d62f086350bc5024e04980248573048c0b582b88d53350c1bd42b982460ef40918d750572203c40886a90fd51b2e03880c28d531c6465886bb11fd18fe16683688c531b1c68080c28bf717ec55042b9824635d415c85f10c7e0a7c2f186cb0c52148443246298be2178c3148521122118a62f885e10b6e178c354862911fd1aa63c689150f161aa425d85930b4d18a607e85e30d761afc3638cb1199a340409b815d016a1bfc037811b01a618a237fc9010a3e23ea365c5f115421e3c3c886ca8c7f048c6ba82b911c218fc431886110b22174207806f0dfe052a31fc63f1226243c47e88e50826238c682463f824617c431f88e91a0f08741508cd5850e0aea47fc40f1a4118fe07e8d050c7e32c466686bb191223fc0378d810241238e65886bb087123862f88d7511c22a8443248e18be2238455088e891c303f4682814b0c7e01b41318d1c89d32bfc64442b9824605ac27481231aea204415c88ff10c62384473878b0f1a1b2a470c06f024603f42f88d050c7e190466686250236034c1508629850e17841fd84090c520562456c2a10f0314c42f146cb8be21b2a3bfc5a50c0f178430385e28e3b129454b44e982460ae4274880f0fd6322435d8cb10e311c6e0cd80248e331c7438c85f11a0a2014365c29f0d2717842f18ca30b4a181e2dc85b70bd71294245847289d3048c274829f0a6617c42d285a10bc6129436544e98246320c35d8cb109d2218468288e489d317c420785a10b4a238c24585f101fa04dc0af8293053617842f1877f0f0214b454b442f952e177a15cc12305720ef615085ea8573048c1de880f10c203f44878c830d7a0fcc35d8cb11226104c15c85ab026e16fc0ae84eb015e02d44818c9912110ae6143890f19061b0437689131afe0a1c4878c830d821bb448982b911590ef609183bd1026245c64486bb1962219c20785f109d203f414f85e3026e057405a842e89d32384475442f8a6224321dec417075e048c6ba83010d261c6c4088287085e32243f586bd0d8e32846808c7f100a35f46928137077a0f0401b80d307e60a7c2f083fb0b5210240ac85bf0d32026c27584e909ca030416980b1016a1a243034c7f820e322435d8cb1026e3352349c69318fe35f43c5878d0246169425e84c11af132e6006842b014a334263fc4171aea322435e86c70d82328468086ed1afa34941de83c1006e0c042d28d0709d613a4169868f0c3a052c03680c3018a02140504a658bfe32e2456c5730b46052c683806d0b7a29941908c048d2735f445688e70296098c6218d350d262a22456c417115a238e42c88e19b0231fa456cd7d02460a1c07e8c890d821bb435e83f30d7632c420b8d7f18fe360445688e111c634fa6c0c263029531fe63f814a9aff15cc2d38d07029616f40368c5906422a42471c0af016a32644714d7d8be2048a63fc06d18fe1bfc07e88589af702d40ae4d79853e35de54b85e09aeb35d440783e9121d35d61f283e1102135b603686fe8dc30d94295c68f0ca11496295852508e5048e09186e11ada287a6b9c0b51a5535c600580ba9adf16ac34d4d6d8bde1b82091c6e102d2048a6b5ccb119fe349e693815c9ad317bc2d04d67915e34826b2c10b00f91c3e680870e9ac70bd41c24d618e1a22bc21e46e187921b826afc10b0261357602382e89a93101c1b648f785e61c0a47ac40f07c20b3c67c48f385da124c1b648f1885632940aa46c985e61b223c2cd490ba51e0e2f685a48dc31b843c187850da923be2f385b10bbd23b61ee81308dc3048c07486e08ecb02bc3b2838c90b7) (q (ReplayFast.packedGroup 6 0x338231ac5ed0c69350e20c8e0299ab335465886bb086a05b42f883e91a8634846448413079225e26a1c0b511fa362a66ac43502da17c468f829319aa0a9410c8d0787920ae2638c5f11a0d17fe05885fe98db31c4637853518d934f6060809b1a790fbe05a8f0704460fbc1f683cd02c2350c72f4ebb879e0de26aac3ef08790de605a8ebb06f1353e7848ea912f125fe1e4897e9a8b02d4783843d05261aec2f28cb119fe1aa62878d4e87e3178414980b51aaa0f3c1e68d4507e21aa2759ceb30d8d3c265e2896a9e0f10f44ca86ba8a5f14bc1c64f05897a1692781c2cb058e0dba780c8af1b053bfe19b8e4c9dfb130c195499599fe32c405a816302c20f544ca4efb81fa058a77cc3e91b053bde65382229deb0edc1154e4f808a393a54ac0bd1529299606080c300522992779c33b01313bc621580ab09fe0db41b782db07513bbe28081e49ddb104c2e144d189a20cd619a866703753bae52b82d912913ba61b7836b066e0ea271ac17d1c693b9e1458b8a9dcb16ac2098d830cc6170a345c6310d153b8e1db83b504553b8608a816c9c9302dc7244edf8856101c09f836e8c7f034c13d43bf8856034c0a1863f077d3b7605a8d4e9db7044412e422581c6089269ec337071e3b5c1b6850f1a793b660c581e6861b01c41864ed7866e0e3c6b14d558bbe178428782931b1605841f783f11a4235541bc4ed5853e178a693c32f016a349a769c0b51da305746c5c64119621a8c35d8d8a9cf339e41b44ecf81ee333a54dca9b175a06945e74ecd8546389c12e4ce787b6042c6734ecb85f60f7a764c4930c213b1e0158ec5890231f265dc57f05590f1e1e38cbb14a91c0e1798bc50d7633fc3814d679ace19fa596cb2d0a793b0e1538b509d8338045b54ebf83ee179275ec061034118de24984910789047e08f86371a1d3aee352864502b93ae614d8c9e9d6f03a41438da08d0710ac203868319492646203815680c7018c4c84c9f8826327a697cd2f04f13ad602b8024903f03f4083881e91e723cc1b44cb399660582759c68105593ac624383649d5f02d409b829705023832756c08d0681190e321815e87330e6428f83fb0bbd3aae2858e829d530b6452b4ea7882e3372752c0b51c193a8e21580ab02ad3a8627d80ab06d93a7e2908e8287030e041ef4e9d8a623a0a74dc0fd02b93a6614b8e9785462daa74ac10705e638ba749c5210a6225ea57dcac714de02f457d4e2f816a0cbc7174e4f8392393a720ccb1020e04dc14d8d6f02ca0cb47204e918dfa04c2747c41919b93a3608681309d17041c6784e89872a110a717ce2f02c538c61518e3089c313841a045ff816617fa743c0b5065e10642198137052e16ac0b083d10c7a0f4c34c4d73865e35ca742c67d055d3a0e15185e49d030a8c25f4e7f81460442718c5f3097d32ce65980c0873317cc1cc844287a310cc19780b51c6205741e88e7d8d3218f273dc2a30bc539de1fd8e76922302d40ae8d43122139e620381589cef10240ac4e7587fe0e32739c1d50341355e0268d569ce301bc5204e6f80fe2902736c139045536666cc823e9cd7229465d8dea9cd313640e04e6782ee05ec0ee4e0b9c161c2a483c31b120d399624984d70a05398e01c848705aa1a343278c7c9cc313642814e5f816a0dda72ec05700f1379624c81d11bc9396e0e985089cb307147274e57892e395602386109ca703f46bd4e5183b214226b7c4331add393e04780ac9c9b0bf41c64e4b884e102a724c0b90049391e2788472844b04e4112471b842a1c6c1094e458f461e940124d53864e354c1954e4382ba3906057838c9c7f0a2c09148df82ce237a71ec4930f1938ee02d807c9c730e241c682f50755238e6cf88e30a0538de10c82ba9c6b05dc11e4899913215cc7074d5d9962347a5f5cd5d17d60ba2719c28105691c1e38382ac8d4f0e543534e31865e02d40ae8e2f9a860dda678c137052e33c2715ce2b16dd38b66048441180938ae631844118a5381e2108e069c530d346094c2d814e0a2c5f5c0f302a12f7e09d80a302ad23fe47f8beb185a09b462348ff91fe2f941348bde91ff09d41358c28803b00741db88fe9c4f07d40f885e49c4b295c65d8e0e9c4707ac0f4825c867f04ec19f80989c4305f40bc825a9c3f12343084e1d80ae386e01d807c9c330ebc20a86988d231a441844d6f826e35ba70bc245047a15b41154c9d816e327270ac7430e8a0092709c7610ec60092708c10b00ea04b2707c0eb199d37c607b8154920310644804a2587c628926edc4d91be136ae0bc8dda9b5306c46d54335858a0cd26c8c41d1b2134ce02c8da899f310ac699418582de061213dc3e1081e33e2116c169143d0786110827b0372078c11681e09c1b190c0b04d7f87160e2417e8d7e9c171bb429f4e09996210cc2d58a2d026e0f4c34d4e0781ee0f1a702c3b305920f7a701c281120138065a982a7169d37fe21681569bfb10ac055836e94af109c52b4dfb850a0b026fcc5f10b4937de0748150949f293c5358b97034a2ef26fac3b3059237ce08683de89d313a40af4df1838e141a3fbc58f0fed37be2f685de9bdb367c28184d50bbd1c061cb87009bd7106c1e3477f8bde1dfc6b44639808e124c31c4de9807231f235ac1710d6936560228d949bcf123c6f2c0450319183e30786509bc7123c6f0c03f0319) (ReplayFast.packedGroup 6 0x7ec6d88ed7015933ee2b0821e85df00dc177479d81921e725f5c047199e18420c3c555030d250628686b48d171a2c06d45b5860201ea046c5090a0e10b42da808c927b33ec15445b39c4a0ba208dc9df0b7a27a207fc5b30ae1014602880ff023524ee2ca8ca2926f33ec08c49338b2a1a12495c41d07220da2492c0f914a923a6212840a917f3424262469385421a4a437cd5111dd207603780c489bb0b3c60940f589ba03d468a894089bb03d42f38940868313741a04785999a3a1207ac0f5124a1e1414b886e8f4b099415847858f0a21ba3d1c0fd04ca32423c2c1370f0a03d449282810f4620740b4893d082632ea3d1c0f5124a38cc13288be8f0b1e14524893c8f0b0f2449d841701ea24941f08d210d7632c43c2881d108e21ba3c2c0f5124a338c07d8a2d10dd1bf609b8c9e81eb0a842f885e30a6221bc49b80b501ea207407e85fd0bc624f428783e9026e3b4207ac78501ea24ec75b89330f4624ac16784350756059c5ba86fd17d51e8e07481671c221bf40a888e90146029c6ac8e448dfb0a2447440f59d6e059c3d187a501d6109c45f8785086a1bf4708828701e91bf649583ab0dfa01c451d4eb782ce1e8c3d28eb7050e338c07480a9021623c23c2c5fd127910a621485010f093c1e215899106dd095e0be817904ad0f4e23c83d28007128c26780029e03143466c8cb5089a1ada54dcf01171206b454d4f0182fe06cc54d4ef18912140a775c10901be04ba773c16719c9299614b8a649dbb23840504ec380623b0626680870142373e12781ba869f07dc1c64309869e14d41844c1180b6373a607caaf017a28ca606cc0d182214d46074cc5998a028275dc10b0ddd3aae6d6843e9d5305e40bd821099cf04246734c5598aa314429a8c529d4330e45d381a31795324603683e51922347a539c0e91d6e379411e40f581ea329453946e180721b841694e9f8bce177a6c4c4811b491c36780870c8cc7198c6c446938be21a4a6b3cd67055939be35d8cb1026e0a5c51680fb0d5137be07e8a64897712ec2db8dee99db104c1f48d6719d939ae151877e9167341465888b29cab0a8c31d4e438bde08b22fbc5f71a29380629f86f1115e088a383c7071a851bf637e83c68837106c37e8e6a96cb3b047008ec316c919a633486b68c13120c3044dc7899a371a704c31b05cd18261dd82ef0c1215f259ecb3f16d609a413a8b3c9b9b123472a4b3f84d209b459f4dc58952019e03381a100ca0f7a6c9cdcd18f9363601a8d4e9b170e341d24d6f802a003403e4d658396378a6aac015001a01e26a7c48106ca191c66c84cd0d6d34f6242803518f91e76124879c99e7068c63e4003832a000c0dd4ced84c20efa66fc3eb19d933560378e6e997f03cc0538158977f04bc6b2813294cb04dc32149538192035a456c1a5177d213e6a983aa867b0cf41c6483f869a32fa406c85710aa13ac42747b78d8a364c06045cb8b962ca23cec50d0c2e3714227817482cb04dc083829b02c90e4e215833707263a823cbc4790d6a0b4c34386548e2326c420546a98d761a0e3388cde8c6b147c2d88dee8ba3108422145cb96ae06c45a740d98e220362268cc99015e34f21bac6e90de233fc457843d04460fb41e6837489970fbc35d8d551d750f560148475069a0f4e18382d2877f0a546794161826e0a5c0b043af8b62179c29885de86f703ec1ee8e42866b02e477f4333821a3882162c42b0a020a442e9427d8be222b2082c37b020a09f47328c890856353c2d888ab0bce242428082910ba109f613e8297020a0dec1a186bb0d8e1b0465886810dda341451680fb058a381421a842b066618ec68b82a30b62179c2ef850f0f3a24dc6a885ca8667381421587d71272243415180ab04ba03a40cd8131055a09fc5c58e7719a21a0c74f807707510b1609b82970d7632c40b080b10d7a0fcc19a427d820a0dec0b38343058a09f435d8c89099509f609b8cb10ce234140b0815f123e02c407d83d3054618ec12c89590442104c2d58d6f09a209f2162c167086a0a4c14d863b123e256408683c904b209742098953033a0ebc64486bb1ade0cb43d987b50c6a089c0918ef1046b2a5c7554105820a0a5c72f41059cbe0dec0b382930c760414644843d178a104c775895e820b0a4c14d8137016a0dec0b3842b06861aec35e86c7196233fc1f786a9194234040ae850f0bda03ec1e783d50bca38141bb8401080a10241f682c506660f7c1e48105077e0bdc3cb8e2104b21b9c54b85a305b608d42488131062e0d9a3cbc405086a1e5c40643bf82ce10d41d483bf1dce048a082c13702ba041408187b714c9203654b8ef102451b9e26084bd152d132e4a988ab1d5225646c68944866b04dc33884130b560a0470485c304f2132c19a43ef99fe32c476e437b99aa0dec21a816d0e5a1cac2f88435054231c42f085e3080a16dc2858ef110190dee21a816d0be20dec2d885df0a1e0fc21bdc43502da17c435486bb016a335421583ef19120a4c2f085e30b6e143c09b837b02ba0f3c6908413107e1cdc39c86e70a150dee3208d8b0d460f341bd4ebb887a088c1f68eba9ccb104c21e46a9816a32c467f899505261aa42f14e5f932a380e35d83ee99ab10d408a816d077a045421a816d0be222b466a46e78b221b9a384c7091a3d0d561aa8e649b9705e46e54ce187d6)))) (q (q (ReplayFast.packedGroup 6 0x274c2248cf3007200ac4e88d9d130905d60d183b10002014c679898f130a121c4e98d9d13a100164e7824b0346331c4e7824b0346113c0c789c902ea00140c8418f87b6063c12e8ee2944f00ec1d983b701163ad247ec42b06d923ee2b083aa91df0d3450548b18762392a1f1c3e3153d1f7663b8c7b069a2b7a181c4cf06051f6626780870607372418181ba8fab0c1c54e47978a9e3472304c0370c1100b601687968d5f00e435746a187d61a823e1c4810ded120e01087c285df120c17747d383a2379a270c1db1b29025e04b84e08e373aa438d411f87d6047a3e1c01f19711ed632182ad079e3bda3d5c13708260a0465d476f991a1d260ce825c8e0710ac21386108d5f121c69a81848d472e7c0d68b868bf717ec6498bb90bf717ec53181ad180117ee0d581a914d5161e2fd8587172606ac5cb45fb970a2ee40d88bbc8b0f069c2c34431951206945d043f196b62d6429a8b56877b06c452243758962343a184c0fd19210bce1d48b7e8583322435f8d190d7a1a7420783e705e60cbc16783090e050aee2d58431065e1aba15bc071004d04ce15b813305820dd41de87c308261c8c15d8c810d8e34043b6806d018602d43a4437586ea17c4232845d07e216922fcc06f00da1dba1f8cc7109890dd62f881331c0a0dd4011801b1daa044a1bace050bf60b2416381330036004c03c8327095e0aec160850f07e20dd439a43f181f60fc43af837586ea14f21f8c3e9026e3b4a160c13305820adc15d87bd0be223f43ad873101fa04dc05a815d0c821bb43518c8b0f9617ec2d287e3095e14f21dec13305820adc1de87bd0bf23b421dec2b7057623bc28785e70b620ef41f887488f4f2dac59f8b608f3f0f243ed4799826e394a3aac2a11c6d16a62f888fa82671d5414387550b521e640748167004611b4123822b1b4204cc11e82411bc637942ce8dfa8f3337e43aac5a905820adc15d87490f7a0a6c72f45a9856e0ecc16485a91be61e622d4c2c107660b242d48df30f4116a615d80130046008400d85a91bea3854265850f0e5f17c42f145a985260aec00980230042006c14e8e5f1c2913a60fc85e08583390c15b82c10bfa1d22160c2b705760b0427485fd0e460b1c2c687b9082a03f4197813707a20de42d4850f1d3d13a62fe87c3026e1c8c2d5841907a303f41e842c1856e0aec0098021003602d405d84e90bfa1c8c2f78c9700f60b02274c5fd0f610b063d5806f144d0ade16084e90e5e0adc2fb8738856f1d5439784e91bea0adc3d3475589d2390c1238ed08e5f1cbc75782ba849f093c6e844e989d20b04398872f1bea1e840838137052e1fdc3f382810c851cbe274875b0582390c38a44e989d21cbc3aa87f70ec51d5614b82bb1c0a03ec5168cb11c051cbe70280fb05920ecc6f982810026008c010801b0e5e385414a8e650d8e1a04155825f0e791cbe2098a2d196222c2274c2c10e2a04dc27485ab0502104c21e86bb0e5e32c4367871e8e5f0a8c73744e985821c5409b8297058e1ce42c6872f09d218ec08382a30e3d1cb60368a90873f0f243ee42c185820e7c348c0fd082f0a5c451439f85821cb415d87550eb617bc1e487571ad2169420b8573095e3a9c38586ed0f3e1d7c550839f0e9a1a443a8479f8a7a0a8c28785e28eab0a042d582c705960fa42098d830d7a0fcc66e85c30ae6138c2d085ed0ebe350c3a88dfd0e811cb608a8ed0858304547688e550576008400d876301fa0a5c5168cb10d760f243ef8c890fce17bc05d80b505462c2215dc2c10bde381407d82bb0f6a0b1c3aa8a2d0fee18f43ec83f31c0e1f4c2d085731d4d0b063ea87550f3e1cb415d87b5026e0a5c64f82c08f3f1e7c72187d48f3f0b1c52b87d305761ed41d982c91be61e7c3aa878785321a4a15dc2bb05831fdc3ec42bb8eaa17f43ea828708da008c09b85f105761e7c115829b0f0e328c0b38a7305811e1e64f872c857717c4143829f057608643c345178b92140a28ac40107bd113628a844d0a2d2e6e07e8d4a949313dc723447788ee0c1c17749198bde167a48bc1c31bc1244e215815687af05c425183d6921b05dc0be8b9b02ee2e9c1368d8e91d7040409048678fee13423c2c2650295048603783eb04c21e1409048138bee13423cac5fd0245161e0d18c0081ff161c07f47938882302a268c4d11492245a354c40706cd1346354812309a2204c433884719620f2435d8c8912251aa6433813709a2204c07e83e904461aec6588d7b04fa2432349c137100d17ce0358d52873317cc1cc44d190ce3914524891719121aec65888eb0d2604347228a49122e322436086ed0d8e340435d8cb1026e0a8c29885e507f616a420284091dce048c14b81610d523c34057827f123238e477f80e909a204c470d81588d273914524891719121aec3ca8793121a265414b8693024523ae68288ea9d0b03c44994a49949217f409181691d091b463688dc89e1b17b425f46af8d5e2402368c6d11b4d352e1f5806f1a953c2e00c801f01763aa2348c3e3059e0bcc3484f0986420eaa76bcbff172a068c5dd43d3805a0f4a768c01b0046044c702493d927a337a75bc6e70b491c762f1871d0bc13a160a5881310ce0a5c3d18e458792244a712c805020e1faa708c4d30a8a141a4a0c35d120d1b3624f84b712821b326a8c6b30a25345601d808b1c3a) (q (ReplayFast.packedGroup 6 0x200215ac2b504c208620f0c1e106f20a5c62481370c860a8c40f4379852e1c1a15dc2b5052e09846248219854603d20f0c29703c237bc41d41e1989204dc451860705462062040c91508422804502808110fa086443a887f0fda318c20c85ab1202316438281e1026a04fc15d869b15a621dc1a38395189e21cc24982eb00de010454841e190fa08646318a0306e20f2c77884911231020648a808103c220ac4b281370b5610641e8895706f2347c149878086f318f41f98d250b8107860f0829306f220b42f180fd026e143c298891112b10de614984eb18c6366c47141e1884207841bc8949198e20b21bccc4912021c146588d1f1a0a0a8c40a41e198923a240f0890512b107865008419026e240415d87051aba2092040ca0312a2208c09b85ab01fa32fc14985e30a1e14c44a583ef0f3202d41bc8c590e0a18f458283ed074a19cc0fd8081040a170c09180bb04ea138c04581e0997f208c48a8421189232fc4a18cc780de01fc5484cbf9d12252c482c0b5160a07dc604421990ea13ac43f416b843205ac5b84219922a241410c8508920b24546318905043308646044cbb826e39f265cc1f51d41329e44e84eb111d241648284d0922b05b45b84905922a13ac4824ca380de01b446148f3801a23ca64fc5b11d39197640b82cf10310f5e1eb865c91e70cec4794c9391d235fa54fc28b197d13b623a84ec948b00ac52249cb869a2a7a4a0c5ef1395120e00a84828a3b011c4a0451b8a3a146c28f813308e50236051808c99230c0466a46cd835a1b323cec1a90f391e8e14b87a2981f303c5724c8b816a32ca54dca9b004d275e16482cb111917864eb85e0990b0c5403e4c7185463a0c12b850a924b16544924c0199921b1231bc3b10c6e0f2a5dec387026508360bc817b04192ee65dc823e81db03b40c4823c8e03130c3804bb9990a08f25d0c39119592e7e665853e972f07b45f3476f891a1312146c28d01fe16c471082a31d063b34285876f1db1229e258830e839f073c36b469789fe36da285c5310266142a1e7c3cf114d184e14a88708c0f0a64083864286eb16941998df50546181c2d0407386ea01cc309869695ff341457f86c497032e040ec8ab8970f22bc3624b859b3637b25b0ce39074d1d562f88754953b0ae415e49759d6610f24a6c3fb080a0da2481c48f153922361c681328d870d740f34285911a1b0c4a685f1050a240a4b9c16716e124be1118ca7055d0a161428754906f043471146c3906e24bc3618e5512e91b0e36189730f570a5c3d546c3906e24bc14b86c30bd225d4451c0fd114520de5b0883704c23a2a5b0c2991c8625cc3fb87ab12e91b0e361883696bf069c528437587d601cc1ba4b3d95222e9c0d98c5c96770fe41fe809891d30b24165838502650f8e20a83e28c1f0ec4474457d8c1e15f2518c1371a5e34124eaca2f034e28c2097c12f0212385a426c06f109918a63148c828f4f1e9c59e89d504d62cea28bc5570a2d2cfe20285dd07192a8660081af172d15fe2098d611a850aae09b82970afe0aaa276c53509d92a7e23f803305a529ce0e98cc0948b11ec0d98c7c944f021c0d283029433108c67749d9826635da4ebc5b70a16178a4eacb3d16bd09d662482751855274e0bc817b041d09d613a8be68cc7198c480459f8c6e140a1e2c3c50b22167a245c1371d710f16246848b07892746007807c939f07bc5f349cd854631224e5cd69091616924e4c4eb1c16350a4e3c107082d23be4778a10937b123470441cb840217920e0c4d9039612540c6800d038126a6190807e876705ec1da83b3135126de2de8a18935b0ffc1d883f71aae18b418d836c9353136468145eb876a0ecc2f549978a86367a4c5c23913bd08de11b89fc930b06a418144498b7a262a11cc26d13b508de13689ee839f33646e841978476168a002c9c7000a26dc11c81cf139a07444cb8237130a112411889c904d2065c4e74449800a26dc5398239800a26dc20183f7089208ec11c8de502b111264ec8449000a26dc024818d091e168a224c9cb046e26a41ed8131046e261408b8005136e10041d88cc113a20eec3fe81a91c4e26f211bc005136e2a7c11b8005136e11240bb8a2708060fdc4eb4449846e015c6ef89ac846f00144db840107ee291411d89d913a6378411b8495139a174c22489d493a700144db8a450476276401f8177080610041ff83b307620edc1fb81d1039e074c04c89cd0ba6275401285bd00b6274c4de89d5132e272c00289b707fe0f6c1fb89d106de0d34118825b1392092449a4a45800a26dc20183f7148a00144db8a9f9bc2378c54ec4990b4529ce20183f7148b07444ebc1cf02b1274e6ab862d063a0db2002c005139526960208ec8896f11ec0d384a1096d2026180807e8973127c25c46178912154c262444f8caa19244c7402d860e00b20c8c40307ee0562002c005138d05d601d805b1bb9001600289bd0802389a002c005049227241da82471de900160ba86470a1a00140d18cc70322128c02a89d7041626920c7c3ff07620fdc0c744498b7a13420cbc0bd134a07dc4e3418f91e60ba20bac17503460ec40cb400583460ec400286550c92063c0cbc487090227444ea86391b5e265a0c7c0050caa19240baccf3006a00c44d48997028626b2002c9cf0496068c1d880050c2e191c0ba8809032e) (ReplayFast.packedGroup 6 0xc12040c08104320bbc04684e1174d023662c8c0903b2061c01d80ad01162c140488e5917ce10d4501855b0c56153c0468e51074e31742e68e39189e07d401c8bcb0942113c65a4187940630240c38045092a3164046c1d90ab60234056418798b22e9c60481d9086a156c1e883ab074e394417a842d030e0c5c70885cd064d0c5e5488e51085a061c62e81d9062e12442e68c670b9e313c2028e39011602b40218b211a7a14ac23b43179ca210b40ec8a03062e141a0c3c1d91406061c18bc371027e2dc2177c21901020c5c01d8c09077e07446f280ad1982319c6b78d55189e0c0408a80e916420eec17780370d150efe5d383bf086a2e9c62c854f8c56147c62e43bf98c610d462c803b1cb22f9c24084cd0c5631742a78301063a313c369818518ca194433b83be8a9f18ac62e803b1cb22f9c1d5854f18ca127c70e807d160a016c3348bca8c57157c78444bf8076377218bc21915220c5c60487d318ba12fc0da8c38897f07440a543a3844a009218bc219010230246318ba709022a4421a8c5907a23b1c18b86470ca2147402386b30cee317472c8be707460c041df8c650f2e2c1478081208747316421a83ab074614cc2a78373191e31921e8cba7152206bc61c4317862e029c0a543bf8a6a36fa18bcc4f18b210d45488481030a194433b831707560c0404d8e5917ce398c64486c71a0206143238cd9077e2f2c0f98dc716090efe78080c0862f14cc2af854f18ba31941838dbe8433086418b8c4f097e302418b8c4f077e01341e8849303a606321dfc3d118122e9c56983bf15210f4618b8c4f04320f4425fc31d18b10f466318c09062e313c569821907a2126c02687031aae05dc54882c70602020421a8c590636317423a84bf160a1e5c63285350d9a2f2c03080f719a112fe05e8ad287a330245d38a910602020421a8c590636317459e80bd160a1e5c63285351af10c5e6048317097e0f44631844d892a074c6f043d1897e08641808ad3089a31641908c5d13961a3436e847f010210d42d984ed010a31943cb8b04862f30245698219097e18ac63184bb174e020421a8c590ab60c5c19083a718ba19cc5f386d318ca1b9438381a707a11c1e2678dad03091b96632848715a600cc371cdd516091b4e3cb81f5160a2f2c0d3868f9e02191c0c24673838e07bc64e8e688b6700cc2d9462b80660c0422689cb0d1a1a3c36e861d0142021c0428be7160a3164190820518ba13b463244bf98122a445698033010210d450186730da6074c24a8e1118b2156c72d8507097e10b426a84d706e2173c1d3813d046638e459081f3187230ac5e581170f3a18ac4a946d395222b4c01982190602318c1a689cb0d1e187405e80a1160a021c5cb467395222b4c10c8301174e19cc63183bf98b212ec0408435077e3174522864719b202f4582879703da31946e08be6877f156c04084350912376c5f380bd074e2c141c183be8ce72e9c548834d0d5e06945e58643817a17060f98b048433086460443d5846630aa182c4a51a51086610c83d5060916ce66282d2860b08642998305010210d46318c590abe153c1d18c5d18ca13243218ba70b82313c02085b300fd190e01f807f00fa017402b838d07f2101c0ab812b02b11706569883f0a3f06c461c451183f62c12182cad304320c1463183d58ab63162182c533010210d462c855f0a9e3194182837307450c162648c5d093e2a441ea8c4f060a2e9c59e8ec71aa2191a1eac49f08ea0c1c1ea868d0da612ca25fc1511cb608ec2168cdb1bfd12ee0438085097508660408435043112ee5cb8b04889b0d3462c83ef863a313a1e8c1f317950efe0f98c65144e2f2a1d0c23116410de601d8e5c856b147c59f85de843b06f459d40818102087415a42bd904201c43fd42bb857a1fbc03887e8856b0aec71882b4857b01b442642bb856a10841d0822d0a660e64290813318ca178c1bc82bb057a3c2c1df42bb86f214842f1829307320aec4108823102a3a5441243798a42178c149839906f204cc29083d1077e1d0c475874a87a31c4c1dfc4bb0f050de63f682bb80fe328c54842b5856a0aec2998521097e319460482bd852607dc0f581f1055a2c145f38bcb0cf2015426784a31962144437284371a0a066215dc7bb0f7a1b5215ac7590eb61b5210ec081043a3022159c4190cc10a7607e8a6483c3142c0fc8e6682d70a7415e412183ea2f2a040c7f7024225cc040412181020484116889f194e0ad2090c081045a04840b5896113023a1c14b85ab12f63a4c6248c650bbe0a8c226840501ea1b943718e39131a28c421b82b3040e097c0018bca82d705ac15a84eb026e0a5c30381e1189105ae1bc89628243253c14b81371892181c090408182d6020210cc3ab18b10786151893e82430a8c498408196e2245404081e10242228444887f304320a4c3af875d0efd086662485d1043209841df81010cf619f41f98ccd1d1e337c2b9888912320c8439688548243245415d812106f20a5443887610ec639aa1bcc4eb056b2e14631412185761c1c3fa8c090ec21d8c6248b8518c60a8c43881f90202048463285df056a222a15dc91505760a4c3a787510efd0aee6248c090e9e1fc43a88b8518c60a8c43681f90202048463285df11020ad629a86e718b907860f082b50576211215ac29718920ad410c898d04be))) (q (ReplayFast.packedGroup 6 0xa1e2988e7a843f0a742a48421088e0e441458287051e14242108147072217bc22186170b9a26f410f8643958e190c6114549873204cc2f786170ba2152436a429d850e0e4434485ef04fe08b41458123053a202a344c3910516217a343ca0f14360d344d145498abe15247854673953228841a68aa68c870d3460a45c1834e29621c8c5ef045a0a1c71f85c10bde17441c8813304fe190c09b82970c0e3a9440d872b1cd5190e14587ea8c2b0a8c2f045c19c7e185413f829d0bde17441c8813304fe0a2c39f85c10c3339ac42c46178bde169230ac27f053a0a2c2f78c9710b9180e3b38b9a8b9b17bc11745c184c2040414a893c879f0f3c382433f837a0cfa20dcdeb083616ce18a8ca88b4f0a1c71f454f969e07dc51a8ab1017a2b9a2a5c28b09a1151658980bd15b9150655e80bd15e514ae21681390815147e2158e788a270b241658bbc831f0c7c02084c5031e3504684451182da0542283c38505f610ba282c0a514ba23c225dc4bb146d13b60378a3689d30c041d544bb956602f457444b780b21bba23bc3fd0d51113e27485de889b0ff46a443ef87523bfc1d543d58476169a1e9c9bf13e609244f5408388da0b2c285808287a3021c2d943bf827e136c18b43bb82520f7a1d1c4a50b490e861e48d56862f0524756805285df0c6c17642eb8156379a16bc10b1d7604c20c6c0bb031a1852127c4010bbd0866256842e831b017c05d414b99b2000a090c19b0745020e164888c81030c041754053829204fc205402d810602041e880810686302402980830242074c2268a910a8a12542698505029631740fa802d1795052e25283168243014c6048cb9174e020c02980810686048454883d317ce0eec56980310846186465e8c7d030a11ec6278c5d063e1502090cc59174e020c040834306b60d7c6278ad3090e0f4c5f3842311c2369a041cc5900a630240c68a91024200fc0a5808118c6020c62e821915a60d0c0fd81ef160a2f9c0428dd10cce186c661803307de0bba0a5cc0900a6318c041814b18b906360418c5d010230240298c6304322b4c0c680bd1609063660481fb00a504860418c5d00a630245d3818d034e04820c6c0811812014c631808318ba08640c68ad28433093c0fa8218849f093c5d38343077e2a440fa8bcb094207446608c4f1bca319c0fa8bcb03de2f9c68a81f9160a32d432a868705ae0e8413a43bf83ea2f2c62c834306ba00b60168c4e849f07d45e581a7029707d45e584a103de2f9c26686690a21020e6318053181202042a584a501062f2c0a58ad307aa34a41df8c0900a607bc5f3808701020d0c014824e87ab0204604805301062f2c0a58ad318c60d0c5d383d31d862f9a1e9cc0903de014a1dfca91011a0c7c1b5418d86863624327861b0846273a0a5c4a50a96318c3e98ba703de2f9c266818d034a2a440fd8b050d6e19940a582d380720efa0c6c7d3174e07bc5f384a50a9607ec5828f010c8e3b1c0c28a910297313c18f876e8107014c0fa8c0880a7302404083430106052c2268a9100a631740c68bcb005a0f4a0c6cc090106052c2268a9109c2190c56940539812020c0a5844d152212540e98c6501020d0c3e98ad3031a330425d80290092313c590847717ce0b4c5e5805307aa19542278dc887ab05cc16186870c060b5c06483d518cd0b4e0a5808318121f4c56981f305a511de0a5808318121f4c56981ed05a72c1450180bd152231645b883210c2e01fc0948d0a82972e9c169814b18b90dce21188e11b49052e1b9851f02950b4e5d3837308ee2f9c0a58ea101061224604855518ca02041a181f319d62c14180869f0cca199c344861b08462b4c1b18c4f0072121c16944779812020c5d380810686073456984bb0062028430c83bf07a7313c1e8c35b18b10efe65e8eb086e7020c6328c0901020d0c0ec81c715a62f9c25d8187899e373c211408398ca318c2648c0901020d0c1e88c5d093e14d427686d719b21acc1df83d3152211dc5e5818717ce1a7c6e08513160a020c1b98db0830f070c0c3814a88ef07a45f3869f0b810f4e1df8c6501020d0c27686dd0c361b6c34486d70a1a0f4c62784770d6a2f2a23bcc0901020d0c0f48cc117ce07445698087005202821dfcc6501020d0c27686d719b214346048ba7077e2f9c34f8b0503e62f2c0d38002884700c466143bf81020d0c27686db197a2e9c5228a910cea1b5c286853502f60efc5e581a7096e36247628dbd030a0c045698035160a313c0478b2100ae0b1c52e8d4687a3318c6328c0901020d0c1e887d3091e2b4c23b8a91122e2f9c0438dc10cce186c050802f00662c84627823b1b3a0c7c2118ce900fd11de60487d315a602041a180290a0e07a40e18bcb0296113e0d48c3887a3318c6328c0901020d0c5d383d11522113c569803108ee141e7608be6849f093c0504477974e02046048c6518c60f44548844f15a600c41a181e903da2c1404280a10c3232f47508d88889f13242278be708ee2f2c2518507160a3a84334450780ae12fc62c447782ea3162227c1c5029607a475043d1974e12046328c09089e2f9c1e8802b090207cc371444f89020efc1e8cbcb034a1b421dfc1e918110236190808c87770d7c62c43178b7634a40c68cc10602163c0248c4f18ce182459042ef80fa016c10ccbcb030f06ac61c408d8a92) (q (ReplayFast.packedGroup 6 0x1de213ec0ab04f90a863cf810105620a941e482a08563020c1f482230d760ae415883c905090ae665882c70b1a1ee4423875685630ac41e487de85630fa411186c10dda1b1c68082c709d60f2429f853b095e143c4eb80af018617cc15042a582660b1c165842b01561c62150c13305960b243e387db00de320c31486c70d8202bc68086ed071a144c40e850f0756026c29d84e304f90a262e3805284fb10ac7814257828e078a041c2890201008604180210397051c6fb4167843e3532041c167010504d61488100810737d4236802304fa020c12b88e8810705a408081350042051c0748e7705420a940f1846d08e2117428581cb01050a96236847108ba142c75f8082854311a422e85030aae154c2d2413581d2051c1638a57004204cc6fa80130596008c232845d003610ac5c583931e060da409a8571071e074c0d0807d098a17ec3bc876d0e7a1da43ba8297100d078e0f18100853f04cc16382cb1255008601080ad81560402010c1330026095c474802102d20e540748bbe8043095c4eb80af0042004c056828901360a7c3de87b70f610a7e14f825713ae02bc0108013015a0b1c52b8df50046119400d80e90ae207440e481a1041e0a4c70280fb05421d1439e8e130eb61d4412f828118010a8668986790d7607943d08d0d0ef10a7e6fa846d004609f611580e90b1e090212bc5310265079636d843c82d70d7c64a411783ca04060a3811702021fdc268816b0f560a820b5c2a10fee13442098859025f0a54091c28112e904762c9890304890406080811702460a841e4812f0b9a1fac3b1880505261a4a08bc117024604bc14f8762822f040415083c90b9a322435e83f30fee134421a82a50f120a043f5816d1d31040608081170246045408e82b90be205aa08ec101022e048c213829f0be21cbc13e83c50746095c4ec4117822e047436386810b89047615083e91912360c2e68cf709a1045e14982a107d2088c36386810c76134414082b0820304040918117052a040408b812304c20a841f4892e822f040409182a107d21fdc2688d830d7632c4423885882030afc42c893b0542173464486c71a021d0408080d302a2026c2f88b69022e0312080c2a119121afc666810107d2360408e42bf8e820a842f88b711276173464486bb1962347c149826b0b520afc0f78b4a8e8304543c0473f884e051c6f843fd828e0ff230cc1471bfd0a8615085ef0f0a1d0439f82a10c320a843cc879502460984409821f050230e23c2c7990f2a048c15088130f0a38ca3ccc79502460a847218813043e1fac3cc8281052e27323ccc2a11c861e5409187eb1026389420b47958bfa0a82367c14702a10a86150812310c61b3c14088668d9f1b3c47382a102460a5c09b82a31c1a02bc05a890b050e14c42f28405028e0e2467d8c028d9f04dc15081230d9e32c433c82970b8b1fdc2e284d08f13043407483c9026217343c485730b1e3a9c2684789848a378c2d14781854a341a3b3c2651c650a8609782a1102104be0a3812e85430a9408a82a10ec7048c0a383c90be22a723aace8d0ae10aae209828105551d3e2b985bd173d17363a7890f0f2a21843a7890f1026390c40787891c6609844a085ef0b9a23923a7c8610e9e048c2f8875511ca3b5428784cb04fa24223aac74f0246051c3fb84d10916203c097cdf902ce03a409788de8e9f1d3c47287f7116613423a7ce550f5613423a1c0ab1ddd1a2e55281a517ad0db660b868b18310ce619c836c81df03bc748472d87f2264210ec21d17bd169e6c3815b03cd097612b85a68243095c05380a30e36048412e471b814e39fa19fc0a3067d169e0908eda87c70f8c2d388f485130a243aa470d978e29640d78b8c8e0f10cc65d8d1e8e0b0914066823e8ddf068c52646e59a5a22fa371c1ab16611b765fe826d17b51b6e208840f05090ff607b815086cf2fb461741db880e0ff41b481db06cd1b5e17b82fb07491b4e53788ad17311b0e1ad86c283271d2411a418b83ce078c0c581928da3005c4e846cd965a348235bc5150bc9020e22e8082825f378c09746b580e2229a078c0f107d51ace639826b17f11aa60be8177047d1a2e29a8c1a8d1301b4314468380d618a22eac3b11431096611382588b4f15cc06982448b43051c6cc4571828e385a2a5c21f1c5505360a3814c8a570edc29540ed828e03b2121c147048509060a38240848b051c122423f828e08fa11ec14704790fae0a38e3480e70fac039412f8ca604ba1e7c9d70e350a760a38bb8851f0454648428b843e38b20a3c28f028d09e614b81370b56104c1f08c89100e0e4435d86bd0aea32c433883f3145a058413c82770b86040c2ea8dc684ff01bc67041478a96051c2d3828b0b560f3c13f82a3053a0a5c09b8a65055a03ec3418678879f087c473827f052a0ab433c8cb11a0a0a720a3c5a70516051c26884130bda09fc2b885a10ae633741e783908ae30a2c39f87410da9051e14584d10b4e1eac145868b0b56104c1e4821f04fe1fac432874110c203a42bf83e11912217c3448d670d7a10ac14a83f310b2170c6728e8d0ae2138c0a38d9d1dd11a2e209827f07d23484363868105631e1415846898b4615cc1c8c413072118562d185718546095c26086e70ae1173630a8287026515c663885098b0615c21c8c70d0cc10a7610f828b10c5) (ReplayFast.packedGroup 6 0x64418089e11356051c4ef84e113ce16f430447238e32393a38fc0a3004906460a381908e371c6c1a6871d941a16f44fb471b933a16f44d043d188fe0d341e840998132009238cc17708060ffc1da83f7015a0dbc0a384650a3608ec38ac4bd0b450f5e25183d6877b06d41de470d85fa02e41c347098346364a380c4b700f11bde61b81ab17910116024804502a11a561ed83d9076e1a520abc42b01520a7c0ab413382660772377c55f0aa6079a373c1111a220092153c2a71815184e04b8d7d015503be07580ee8b9f10b42d885e7071e173a2efc5ef0bbd136e49b82ae87af0f5c0cc421d8b72136a0ebc2970c2505a6051821c804305a40104135826a075a36ac5431b850df601c8eb0820305ec1be40b7816e0402364c17d0ada0a1a361c29f08150efe0a483be8d430a045484697816a0a04582455983ba156408b469580d20092349c0ad09f60daa341c8c310961a8446342bd99460af233fc9c3138a16f44df44d188020ffc26889b713f5008e02b80228cf717e412646618bf2009a32bc0f301c60092329c0e301e6008a325c50106d5134650b840a86fb1294268434186fa0d020c7c48d031d18fe32b861f196233fc36444db89b6177a31dcbf5157a0d345f74635854a1792314caa103662e4a30ac5e706e917ee1f4870881a3034401245f995ee02f456145f3828e055a2f8c47f0ded178625682868bab06f404c443b88761fca2e6c14702b117160a38c448b67051c4fc45a9828e2dba2adc14716e110ee041882b0ab6064c39985a9087603d22d4c7f7108a341431e8d6907920fcc2b98ea71079156e04187f7108a1eac415433f828e156a016c1470059040619f8100843b08740804013802604022d3c5a702010486090810083b7076c08045918d8604020f0c1e1020103b60768100851b0a34080446588ca04022c6cb810201162e54f81008ab73a8c080440f881e0402214c42902010b161628100879f0f3c080454b985a0402292cdcb0201146e5c581008a271e44080451199560402148c291020113d627a810089e713cc08041d383a604020c4c189020107260e4810083a3074408041d983b20402053c0a70201070e0e18100838f071c08041c5838a04020dfc1bf020106f60de81008147028c08044f189e2040210dc21b020113ee27d810083cf079c08044ff89fe040227ec4fd020113de27b810083bb077408045018a020402283c17d02ee03a411e418b8316040212cc14716d5064e04187f70a0e2104074898112c21f8444e811d138e03d408682a304b2064a283c9810a0e2584719889c8a0f141c4b082971139141e0a3896104c203d4140811502da3a5a0ebc743020103be08681310ca60ec42138e0f01de075c75d8591020a0a7c76582a50ba911a60a38154815302a423444f989f21416041887c89f3179c4508e43113a1d7414084f9055a0a4c14a80f5046b04343a480e9023a096411a44f9882619ec33f83f3115e1984644889889db10b42e9414b8a1a052a268c4df050d004e009871a84bb004c12e4121802604820c5c013031511ce0098e488327004c0c94235802608d2238c0130c290866009821888db004c283446980261412217c013085d0a36009828c88cb004c34b445d8026249221dc0131cd510c600985e0881f004c52443e580263ada1e3c0130e390f160098ce6873f004c3734399802610ea088c01302210e4e009877e871f004c43742cb80261492164c0130da90b1e0098d1a857f004c2c542b980262972158c0130c9503e600980f8854b004c54b41538026054a150c01319a10a7e0098ca48523004c6464287802611ca012c013004909f618084c483bf1c3421881a90ddd075e0eb85b3078d059e27c81008267156c08b41139cce0402055c1df0201024e5ef81008047004c0bd80928043004c10f816702a2039c652401b828e318a009c0ab04fa020c09987bd0046044c3e580210026006c03d828702da0a040a384ec850f008c13e81331a2e1f9a099c023073204ca13ec27d082610d401080130036008c089807b0156020c236847108ba17b428d89d70bc602bc149816d19021aec6588efb1ce21d3213ec435004604cc31a80210026006c011811300f602ac04187cf0bda05b4738411382660b1c38040ab8046008409980ab0c6a1ce2055c0210266008c04183990e62104c38a816d059611b423882c908ba17b434a851b136a1c9c73d8bc50e3e390435d40238046008404187230e6a0404234845d0e2a1fdc39c80ab0e52140c27581130502152a089c7390e46044c38a40ab81560a7c089c7ab0e61008e01081330046006c13e85ef1c0a0a1c089427d84fa0e7c13e87e301061f0464486bb1962211c3af427d82020a841f282b104461b04376827d09c60a4429d82a50a1e275c05785f90c5109f6080827d05230ac415083e504461b1c680840f00420b1c009801b057e143c36684af0522030c057851300f2213a148c2b105420f9420782bf0a1e1b3425782b904461b1c680810101060084163806b00de354c42787c50a2613ac05787cf01820a4404d834d0c7e144215fc2b905620a841f282230d8e340408080830042275c05786890182026c3b984eb069a1df413d829101a6144215cc2b105420f9411186c10dda0b1c29f853b095e143c47489d7109e02bc34142b181061ef4150875b0f46))))) (q (q (q (ReplayFast.packedGroup 6 0x2f9434f8665197a10dc6298393179205d471d8c5b063a30dc23d8c4d036237a21c9c1471b7a068c61b425180d6051c581822b174a2a3c62981c517ca1a7c3328cbd148a316c28e837d189908ae0a38b0315a20f9411580bd151d08ae0a381e707b6157c08b8ba5064207a403f86d107262f2408a8055094607ac41b8c47045630a412881990cb219bc61b81a304cd0f6e0a3811703ce2e9462d8417034e0f6a20bc147022e079c0f48147174a316c23d8ad10062364c5e443e5828e314a1edc1e917910f1e0a384ec874b256c490895f104e122c43c43a3828e120a0adc15b0789040608083a2857718a415d43a394960e8c5af8a46874706cc351439f950629f41a68a1c84b700ec045825a86a70e7c610434186a60d021cfcc230a6a309211fc227047d0e6622f846b0a06098a0aac09301f205521c9c45b08c613121c7c5850b2e0a1a052c29f014a195a1abc581199d0c261ec83b50bc1040652581b102010c1656d8ad90a6a2b72175c3f908562d8215dca811b52291a096c39902590aa65d7853517610a46019847f069a334a145c1ef0bc9098e0bb817b0155093e21584e3015a3ba2052c0a51225055e2398e4d004902a6054815701ce054207fc0ff052105560a8815502b60a7a116c16d1481087e2398c92843b05241b88357062d06b60d68b2683c707b408b41df81d209120d5c0c50c4a1b04362416b80fe0af40134119976a2e340d68a4c820306ac0da8a4280f707bc08b40738bfa35a42ca85ef020235a403d816b03c60afc2fb85ef0ba208b46b4807b0a92087c2d283931e0a0e8c25784a70cd612a414989a9074a14542048e7b0a3603ec069823b00e6077c15d82bd0232098c48f88690c06246a0efc21d03be200c20b87e8843b099413088491176180c45b41e38b72113a0b5c5ef0ba204046b4807b0a92364429885e30bbe07dc2dc8b3f0dae0afa080c4211ad201ec08085830b26142a080c16b043e040405581e70bde110c2f18201015a177c202807b0a9217bc4a085a507ca10bc2538d8a820317bc2d28d69093217bc03d83c7049e110c223816b0a92087c2ca858302020a1c33584a5094e3c14202862d03c608041c683a505d60dba0f1cd690bde111c11986dd0515040623085b9043a10bc203810100a6078a127cd6900f615242f7821f049e185c2f5811f02360c120b5cd6900f615242f782a902d60e3c5c242bb8ff6230c463860310950aa610f82bb03ba17bc03d839304020aa4116807f0bde2bea154c07b072617bc2d2839f05510aee6b4821f057608ec73b42bb80f617bc2d28d690bbe19ac26982be8553080c2ef411f89be134c055407380e60c2408f82bb19be18cc6668cb10cfa28b4154828111290aee46788830f46259a08fc11f09b60aec0368e3311a1047e037811e861333c415d86a10fe901ce15e8309023201cc341411990421fb431f882480e704643198cb11a3e21cc0398876861321f421d88cb061225721e9c26d17f501ee0bd821f02ee15242f7807b192e17dc5c2811707a6287a03dc5f702f605dc2a485ef043e1084223807b1b222e1408b83d382860faa03dc5ef00220064116807b043e17f42fb801f01760f4c1ed84d108921d2c348872489a31d4c348872a8893112434b8712889301bc35043db8fae1d8439b86030f990f4e3d987470e42180c3d443d184da297a168c1470b9d096e02b80248493100c25b829e8053074420183f704b6087c0ac81970802096c1d8811b0c5a00a40e98249091e182c2ef425b8762046c316802903a609241ff83f706de0a141d5823884930ec41ff83f706de0a1411c85610d0d08e6477899e8053074c01482310e5100a60a382390762046c31681d1005207a400281470322096c168823b03d20014019834d0be2046c50185a3095215746944029828e092439481d10386001411d802904b71cbc4ce40298802070c00283ff07ee0ec408d862d06de174c014825b05a31c9c4fb425b87b6096c019834d0be20f4c49a402983860ec408d862d000a0f44043871b0cfe1124014871d0be20b444c289f285a300a41fb84030386001408d83070be213444fc89ff0abe0c12124c72907fe0fdc1d8811b0c5a07441b78401028e08ec2e981470e3208ec1d8811b0c5a020c0e1800507a20b4416782490be21cba124c3db04b6046c4f989eb137e092445c891d04ca03a432e45f19986187428c85f104da16f44f84719847601ac06983db04b60ec408d862d13ee27b450689c113ea168c2de8249010612bc3998a2512591c560d487d8846f100c1fb85f28237051c11b811b076208ec38a4237823608dc1d882310e2b355c201851a846f046c11b871513be276c4f381c10e691c565398239838627f439a89ee846f138c1d8811b1aae02b44d685a282371c640a38239047608c404182370e2a1c8c4ee89e113be276c08d8733069a26640e4873584da0012399c95111aa0994074883a889311244c94715880208e40a3823b07ee174c0bb83b50e2a0a42391c7330e460012399c2370382279a391c237047208c40a3898a846f08e41188147060207440e181d3000a08dc1e8c72313ee0f444ce47238e461c9e13689ec8e470f443974239828e100c1fb823913be07440ac42398e4e08cc0c887231bca08e4002473181061fea397c26d13351c9e394872713d11ca60e881908e4f) (q (ReplayFast.packedGroup 6 0x416077810502461fdc4b880730445048e68b824f024601cc127810504b20dec41a424f8a0e0b22091c105052e01cc12c82810dfa0f2413c883081df04140778295049e01cc12c87f71116104c09140ef81de21ac127c24f00e60962127c24f04c2041463f87ab079225b2130c105049e0a6472f83af0ab1093e077879b049e0b44496424f849e03bc40b8e4304ed093e082807306f60962097c26119061b1c3408295055d03be12782f300e60414077812f04b215fc440833f08123a72127c2f300e603bc12c8413020a14cc1bb87ef021a10f435e86c707e61a0414085ab0afe337415685c3110215cc149824f0b461d243b74377810601cc77042f380e603bc13bc10504471eac12c40ef81060ddc2f480ef022a05b41d785e704ed03be1bb85e901de0bcc111437780e60ddc082825911160dee07e88a886ef20d472180ef05e7043430a87cd111602d42ac8e9d080216e42db8ecb050e03a408e42238fde20d42d880b504450a36658816084473a742ac40ef84b20a3435286c71912088c21e83cd07da0ddc2ac82f301de185444542f3875e20d2077c259193e1f34077896c851b04143228d010182026c179828d02c2222a146c10d05190bce08281610fdd0a0e0fd820517b209ac1af416b850200b2082c10501061ea41644105810601cc12c82831292104c43981370f52399435d8cb119fe341448d816b0ab2351469384091286041419f416b9d3a14c41fd840508120dec0b5844d097617340988e1d1c7105ae041816d02d60cfc1d5428381061ea416842778a660bca12cc7c904b20b444b742598106251c14085ab110e04dc14b8259055a181c33c8929044319c4151827704420a0a12cc083110e251c1408297106605b4719825904c20a8c4944435814e1c7a097c12f00e6221a097c55d1112104c21a812f10d60f2444283e119120a0435e866307e6220466e842b015a15cc28883a912ea23cc149825c8abb1d2c164412f80e6221c209812e8ab3220c2ae89691c861564417455d91061fdc4b580830f5625122acc55900e625a22acc083128a211c65886bb19120f244b3454981fa34fc6bd42438ade15ac121451b8146146a28fc21b09f602b40f3451b837a0772068c29f01a104b6283812c866b0cd432b45138a261fdc46045139092020c28988bd1c861fe434888b48a27020c45a8849052e144a28ac0ad17d5144e0418413024622d206fc10901be04c2285c4070b9913b661e8c41069a2b3226fc3fb081217ca226c0e701ba02dc2398e4d05710bbe056833f08a2113424682ee828f051c28f4133828e04ca1ccc147073105560a38154814b051c0524263828e098a08fc147023d136e0a386ee89a3051c3094045828e0112262c1470ab112ee0a3851a8973051c2894169828e05a20f0c14703c1024e0a380928853051c21444b5828e35d2089c147022512960a3872c8943051c2d3418b828e062a24cc1470b21120e0a384ba84eb051c13a447f828e243223cc1470f4d114e0a3891288a3051c783444f828e31520f3c14703cd112e0a38e768893051c5b241dd828e0772223c147195d0a860a382a08883051c62b442f828e313a20bc14718950fbe0a38b00822f051c08b40ab828e02aa1f2c147184d0f6e0a38c508727051c546435f828e301217fc147159d0bae0a38ba284cf051c5454251828e2d42125c147146d08ae0a38c3483c7051c5f14195828e29e20c1c14718b105c642b806d0fe90566084802482a3051c5b640d5828e07741af80aa8153051c054408d85fe0f7c03284ac80f711ec0d386f88067051c0a88edf0a3500be6ce8933166900862db8cd6803700c44c74001828e301c0a3800118be00cc0a3802115a2006c5e4800118be02f46298a8f00f6070c0468c5b03f21bdc0a38c470002317c0468c5b09422f94042805502e23c0433481950cda1bd4225845308a2196c47f823104662c7c630802f0c1a30dc125857b01aa099a03dc147000201ec62f403383f62c0a010c14700362f240a381d10002317c0f78be503f62c0c0a38ba5186e068c300401b828e00040fa8c5e8003051c6298147180e060c0e1814717ca051c267818303a22b4404381bb0cca199c21b861b02b22a3c00084b5028e16a400d8159151e133c0c181d115a2021c0dd86650cea11040108da311f618ac626830118b611e425c4001828e0084000802f006636ec58f8c4d17920c746084159828e060c0e88ad102b22f240f980bd160505660a3802103060744181808715a100860a38b6f028e0e4c629821b028e0e4c128822b0306074401f81770a1e008402d81591352078a0acce4300ea0fba010c14700f20a7c0108ddf05d60562128c14703060e4c1158b0303a22a3c05e8ad08457051c603814704562a3c0f98bc9035230da115c3e5028e301c0f981470306015c01f807d0642078e37b8c5a8307051c5d2822b07ca060c1288a8f00ae0f6c0f181e687b7051c25f8c5b036230da128c147034a0f6a0c1c147180e051c5d28183151e0f9411581f303da2f2408b8dc904a219520c1c1470456015c1f2818318b612fc0f14183828e2e9423d822b0306191c0a381f303da2f240a58be487b7301c0f98bc8830300ac0a586470301094632482508727051c6034251828e29140c28c5b0a3a3132115c147180e051c1158b03174a0944547803b038a) (ReplayFast.packedGroup 6 0x97607484bb0272141c1d14235815a0202112c21b00fd0416112825d079e04ec0de85271de60412117c24b0645064e21385cc82d70bd41c5415d876208ea07ec0ef1c3e0c9207ac2f5070d01fe3fb816b0b4a01cc0c9807f01fa03d4117848b087503f60b582350b8614c403f813700e6064c3fb85a5082617f474e8301080a16e421d83e901fa320435d86bf196234640ae80af071a0e6c2c182f105ea0c342578278846b01fc09b807303261fdc0b585a50826397c26585490526143c21d82350bc508be039819300fe05ac11a8c7f045e0caa0b5c07303261fdc03f816b06ea0e9407a437580e601fc0c98297060217ec21d416b80fe0a5c0b5430180e608d41ba416b80e60c0411a816a860301cc0c9807f0dfa10ea145c1eb0515087609f821c84cf099c2bf41498292157a0d6c06b035908b6023822c80fb0c0403e432986020ea2173c30105cd0bb618082ec85d30c0417440ef865203ba191c32301dd0c9619280ee85c30b840774397872e03ba18dc31b01dd0c7618e80ee85b30b6407742dd85ba03ba18ac31501dd0c4e18980ee86230c4407743bd898603ba16fc2df01dd0b6e16d80ee85c70b8c0774391897a03ba18cc31901dd0c8626080ee863f0c7c07742f9864203ba03ac07501dd01de03b80ee85ef0be4077424b85ee03ba0c5c263031501fe03f8073032501fe28287f7114201fc07a824b19da10ea03fc07f0876092e12584f9005901fe039807f01de092c3fb88a103260fa4238839084971fdc45082810a0901fe03783010a0a04543fb88a1050201cc0b6807f04950e6e17d852e85a70b4c33242b582560a820d9c2b51545046608c868b03661702155c3d91ce9097e1cd80ee846b097c27c819307920cac2fe8c7f046a03d212fc4f90556064c19980f504be03d41e4878711b50aae19981930bce0aaa199c33304690aae07a84f905560e963c3897e873b2b5c54a8b08872b2c1c56a80bd15250aa659a804119ee0e5430841a78552069c5e8853517a50e562cc85a286bb0e945d6432783fe2bea183ccf71aad0b2e3148a38858b0d6c76442b598f20c1c63b422d86ba18420c0c181171206a45ce4181835e06945e1414f872a03ba08fc1bf023d05261408842804310c40108521050e0bec66b82b5080a081c2368553043100ce0568032825b17c4140877a823f0774235811f025a02ac26a8dd7086a0edc26b8053014e3bac03c412d83ba11ac23084670156119420784f308b204b40a0814f064e01cc0ee812d0286053c235846108ce02ac2328141014e146c20784d509ae047c0ab83a70e2104b60ee846b08c2119c0558465081e135c08f82cb084205240968b6116a904b616581dd014e052428d812d0156135408f8181040e17920c0c1dd059602ac0a4842108c211ac233840f014e1164381851b08ca135c08f8b55074e055c0c082c5109d060611686d3165e2d2c5c18181166d0b2e03980ab09aa077416580a708d60d060b683c502610c9e1db83ca85970774053851b08d6118423380ab08ca103c26b811f08d204e40ab80730c7d0aee15d83bd154229aa162c59d0e090af63ea8c7485370a5414d857e84cf0a0442b423b80c603e2048c0910681082e13383ef017a0bfa0b3c32701dd053621686c282370e7407740e39d1203ba022c205015500563678015007a03a472e86cf01d2005401e804500e6044c252807f16ba2d5419080e30236155c1d3824908a5046e36780e9002a01fc01e81e702361c02071cc991a76038a079c2cb0719038e2d185930476185200acb4f002a303c5198aaf0402081c1058b3916621c545ad40a58402077200ac6cf01e6038c0a68073022600540528648829b112436780f701d20b1412b81dd09f6355c0ee823b02ce3bf415e814c858b1b3c60780150ca5059e12b81dd0aae154c1ea4015801608dc6078017002a044c239818c808b01cc3678619081204e425c804504760b141e381670c921b3c25c80450c32102411d83c702ce0b14089829f00e6129432a44b980e6186409c813b0226129436784b90c3a152c32b86490cab015c02c840316aa2d841c083a68c93044c60784730c7f0e9c5aa46338b3a0912316c1111b8918a657580bd156916ce0028a0904d616ca30ec0ad0a02079a30bc10b086918560f38e6103b9184e1408ee4874703a425d83a30ae2100c0c482d70049183635380ee8c17074c1b544718ae611c22cac5951c1d0bd617a80ee846b0a8c11a46039a6203ba300c20503f607721d2cc3f03462f3a14cc2990471020e04183a4845b020c11642bd81060af22fec0830f7d17de04188c88be3020c3b5416d810605b22f7c083124d17ae04188c48bd3020c43a45df810624722e9c0830f5d1746041894e8b9f020c3d645c38106255a2dbc08312a916c604188268b53020c49045a7810625622d2c08312c9165e04189628b23020c4af4585810625422c1c083119515fe041884a8af7020c466456f8106208a2b5c0831059157e04188288abb020c40a4559810621ea1f6c08310f10ebe041887e8757020c3f6432b81062572179c08312450b262c48286835b28f40d981ac855f098c1b1811285330ec408d862c82ab109c0aa4279857e168a13bc32b01dd098606780cb047909663c98b5284470cdc091cd6301dd041612b81dd092a140a077c0ef020a1572077c0ef1112))) (q (ReplayFast.packedGroup 6 0x298c0f78448811f065402a8a87148e121453181c703b2296c50e803106ca191c66c80a108da023a050ca63038e296c5238055150e12140ec8a1d00620d943238cd9010e298c0fd81bb099e2a1202ac055030e296c53181c508960a2a02ac18714b6298c0e28a1d0386291c01881990c9e186c02a86ab0686028202ac1990c9e186c0c38a5b14c6070c52381c5143a00c402a839f0143028404281ed144506660c38a5b14c6070c52381c5143a00c402a8a8309020d920c3c055150606e40c38a47022e066424b82470cca32f421f8a2b078608b453f424780aa2a0c6e38a23032a12d4531419980aa2a0c53e8a7f030e298c25c81990ac22a220ccca81148e298c03f8535150a07d40fd8a5102021a3c5114187893e065202aca6303a6298c02a81c714b501560ca846114c6291c0ec8a1d010e11ec540818709ea134c26a84d7150a06640f88a511b821bec02a419988b2065202ac56d010e128c6e08665086e29fc02a8e6d116226f4245405594c60654123819900aa09ac2598a22830f298c2aa8a4703b2287404381b90922115c2388503150a0d0c0c3447b948e298c0ec8a1d0062124422b847b06ca298c52381d9143a021c0dc86470c9e336430d842306862a242628503098e06ea22bc457150612e454084bd14b62a2425f8535150a298c2368194898307e453d44bf94c612fc03f44bd95062a2453184bd097f158453f44bd89722a04531807f0a6a07bc54244b98b3a2a2225ac26b096707dc53d449f84661182247c16d021204c2245c37d14f911d607b8e3c88e3065452d8a6308db07e422c4467832a193c328861b0a32108c50e81d9150616f43e1446184da29c222cc26b14f5115e2e48a88889309ac52d43d383de045a047ca2314b61a7c542405997b20f4c1af4043819605ec02c8043011e009410d80650a42085202cc3b9089200f402c812700f1112610d8c0e87e300f412443b9824a05b21d1c02704160e541b9c26b0a810d9e3fe827b0ffd0d8e1b186a90b3a04021b1c5130eee17c40978716836706cc13b427597e22e445308bb7034a1aba134c17d02f609d41b1826b04d22f821b1c17d02f60d9c13a435395fa02f4564408d8096115c256808d049603e4176430d96262c3c29a8b10831f063c15c42bf8a9a0e0c194425b85ea053c1d181fb174104d60e281d10269090617a80fc845307b408b4227837a06fc01282bf050e08a41204211840602aa0c7c10b0619061612580ee82a30d4c2b1807e82970e9c015cb670056191c66c814b031608441138b2b1686068c59981f516f607cc34f8aec8057089c595802b06fa2dd20a5c211168605441358b5516e6052c0fc8b7a8297089c595802b16ea08440c286471686052c0f88b328057089c108802b031e06d6055836303b9063e01580ad031e199c30d802b0686089c59582111686108c55b418f805608445a18151031e0d8c55b80870376133c135825b16f5063e1b98b788057063c108822716562cd451d802b036a02ac5bc848106ca191c66c837384222d0c0a88dd1011209ac57681f716e506d60c78b35147608441138b2b16862d540ec8ab7017a2bb40f98b33144e07ec5bd418f96aa089c1088b4302a20ee408b8ab7031e09ac5b983fd134a28ec05e81f715d9063e1dc82270422045c5bb821b00fe063c4d882dd16fe0fc41b985d906c208440a881b502fa0a7a1b9c21116860dcc0a843f185ee12dc07743b9843607645bc807f16ee14d45bd8211168605440fc837384d62dca0c7c227165611ec0a884b1031e011c0ec8b79015a0204174849707722df42de857d0dbd063e108822716562d0c08b8ab7092636943268631031e0d0c1b9418f844e2cac018808105ce012c02083b9162e28ec03780da805f063c017422796aa0744113425b83f22dca113c21102a21b3c11881b48423089c1088ab7165600c45aa81ed038e07bc0f48aed16f22dec59984810e122d9a113c1c316a908460e28b5484130f2431c41b5968609b45b1418b836a062c59881a9169d06d611381b5042228cc10480ab04ae123c5aa84bf00b226bc372420984b61384104425b836a12245198211044e077401f89af04b609f403e80591a11096e0da82f916a908465198227031606d45ae85510a8e095c12d83790421096e0da82270aa2095c131854703160844775825a844f1184104cb4f03162cc40d18b28840f12dc2da418b836a05d425489af0316081c60781c90412019a103c1b5095207fc1048ebc831709440ba81b50952374c10481c91aca07f40c58b53044e081a104c251167212d4135825316a5043601d810d00f105d60da8b29169e06bc5198b55095205d422482f8840f09a45a641b584122d5c5a781b5040e28ca104cb570dc62d3a103c5cb08ce094459c820704d62d4a103c03f00b601f459c820704122b945ad869f0cca19d41f884e100290fc65ad8b57093e2d641f8845888cf172c230c1c90029116623a84b286db0db42b2807e8893079c26d848904f908be1c8822e8877202417a8e5d00f20e1c1ff84b6881f0fe428543d586460aa407743bd884e03dc2e6425f84be110a1d4c4df1d390e961de878287470cdc07a42b587ee064409585f281530ad4054419381d6064a1c5c4b7190a0f7a084c1090c2d0c662d1831907750dd60b686ce8657125c176430d85ee0f7a180cd1700fd) (q (ReplayFast.packedGroup 6 0x12ec034c0e902d901860758e3c8087134c19e40218b1a290405e8aee803b109c0c9816d0be5004e010804d00c206fc0de801d00861264034801309260b14005817b01760e5c1688502802701840348201040a179400e804d0086079c116845b0932395c010806102f60c4420081e70b42004c1ef4069809a010c00e8021093201a40ba861080d30c4418e804705c6079c57d81410aae216c1d34043803a01840108311043607b40f7804305c60b740a081ac808701840f781ed03d607a40e2821b037a05ec0108311063a1a5402183a700d210242f2406988a612ec1dc816d00d20ae2021c38d02ae0fe425285cd031e05b200ec061037a05ec010831105c20b64048801d074e010c0e281ed071a055c252819302d9010e01082d9003a0e9c03081bd05c202440bd842702ae010c2e686ab1d9d010e010831b05b200741d3807f020201840de82e1012205ec18881cd0086080405c8c0d05361b9c2894043804201840de82e105b202440bd801d074e055c2138ecf0d5611a40b68021063a109c03082d9012205ec00e83a706220e342028ecf0d56056a00ec02105b20b8416f806106360c4418e804d04360e5c048817b003a079c2ab81330431007602181bf02f6054414384ad084e06f40df801d1b5505462c48ece8087086c0e6815102aa17640214155837a06fc0bd81ff0bc20574121404384360ec40df817b042a010c143819f03aa0554084816c8087090c0218ca8812314841ad4061879201341ac809103ca0184010831d0156086c0fa81f9074e14a405b83410412045c023822d1cae1a5422d85a100260e02104c04d06b202ac0f2802106360c7424981d9073a145c2d140ab815618e40ee41e59a3a1e5c2a180aa81230184026835902020b3410480af0122084c24981170136030431086250d3a1b040f288d310a6236465984151a45084e048804d06b2008418e878d045a1844367800f041b1d540b64091809a0d64048821b074e082405c837f00420c4464e810100c20c741708427041a0a7c0aa80f9091e0bba106c7710be208343bb4209809a0d64048821b074e0404030802106220e34104845f0ee217c43bb8141041b33dc208812d12e908260108311009a0d64048821b074e0e34203840507f20c7410481411d9e1aac2e6846902da056e0ad8130841300840bac31b092e168a0a0c40707f21e3411685cc812301340ee8209015501860268359052605040488175023e02ac0ee8213041e274c28d84930c72018407c8ccf0a2e00b20bac10105260244026835900420c4410d83a70bca0fec200840508120e341ef80630536144c6f9810f02da17cc23c817d086902460a0804d06b20e4c1ac80ab03ba18e40ba8091005a09441d8828882830a4c0268359064e0e7c08f80ab03ba124c2a186d50c7205d404883a7041a10941cd82c7071e183c0a08a54873f0c9c02683590727086c1adc531074d0d0622f801106570f24308432784d60a4c026835902020c9c195845f0022184467b812c865701341ac821b00fe008418d832b022e0d6c1a08021063a123a1b2c29b0a250d6e0a18341968a2d1c29a8b48865711d40ec829308961792193c04d06b2047c05581dd0426083c4e9851b092618e402380610e0603e452a851717b505d6249899682030134010831b063a05d408041ad871a0e9a0bac32b00420c7418881e903ea07cc10d817902ea0d6c1d3838d07f2101420385cd08d2011c1a04133864e04ca0bac175035a0084188832b03e607d40f481f106b617d41d3435b809a0d66056835b022d0cae010831b063a0aee02682ba82eb06b4195804d043605d20d6c32b00420c6c026831d03590cae010831b063a01340808143027a012c026832b03ce0ef4162432b8286012c0f48117058a03ac0b641ad947a06b44ea430f87621e340c84021861e0cac1ac8021009a0a4417384f703cd0086039832b1b6a0c3c0108e0f06ca028c11a845f008e148c0ab8e0f02da1cfa0abc4070272055a1b2c35900e60cac02681e70926020402583748043109c1ac8073065636d41878497046a0204250811309e2155c010435984360c3a195c30f009a086c24c430f80e6013419484e9066e02b41ad83590932045c0bd81ed03de3bfc6ad82ef053e012c02086cf061723b40b642ef8be61734226816c846b011c11a4291808e02b417442478b360caa04cc29f0131039600b80e50541073e6af82a0809b0e84039804c83730e44143419790060a0439840a1896201c453a83d107250136056804d002a02840b6404d814205b402680ad03a60f2417781970d9d06562d1831307bd02860268177085602840ca8075033302b407482a0832b126c0268e8505d9061e18583cd061d0286074808f9d1a097202ac19514c6023c0e18a5b04da29c4531808f03a228740e98a830386296c2668055150e06542de8087052229f423e80a109de0d0c6ab8231199d0286531808f03a62a0c0e18a5b03a2287404381ce811f298c10d819500aa2a1c523848514c601fc0478a830b7a028454284c90a6a2a0453f818714b6071450e803106ca194428c84ef06860e7c4de89070636012c45284e8830f01fc0478a8301422a1453f8535150201545438195148e298c4c389890372045c04d851d14fa0df4323846719b20d241a2869f017e09cc13886250d61028653184c1032a) (ReplayFast.packedGroup 6 0xb6c12d8e431cba018c0c280ef05ee02ec00f863480c7008c10d800d002e07b400e805b0116013405681171c86107412f8313015a0b6c026859d07221aa423283b500c60f7c072823f0f1d022e026808b05da124c0568116811701fc0578013059a0ec417282350116390c404802700de1c5c03180f701c9022e365862300e212c468c818680b70074011801703da0034009804d00b602041748493092e32dc068811680b70074011801703da003410d8013009a016c2108e430886397405c80fd0762018c05d808b022e0ec409d8095012102e61ec82f70176022c09d8095022e102c1b885c70b3e3b22048c40b0b8e18da02dc01700260bd41c28407003a0fe4222844301720034721807901de09041de801d02861674452401d8046005c0fb800d005e016c04885e50b3a1024354863507220bb411a801c80c305b41dc813d00c234241b08507054902460098023002e07b40fb805b005e086c03f80cb03b2179420485c70122238a02dc023002e07b40fb821b00fe004c249848d019500be011801703da07dc0098064802f004c011807301e201ac02d800d043601fc026802f0056005c04d81d9038a02b406282170552187c14982a31962144c47c8b3504ce113a00bc16d02560fac2258e830ae2091400b849701c900be0098073005e04360b6802a805f004c01180f100b6086c03f804d021a12c41ae848d046a00ba086c0f100ea04342838169001a009415c8d58821b03c403a831f0026008c02d800d043601fc026812b07d60d740d3849303b20392078c073001a0134086810f0222045c00980ad1c3e00ac0b680f1015a387c0848c9a82230434246807300b60034011817b037a07ac0e28695022218d42f28d090772112a088c4df0bc9043e02d8023038e0764009804d004e15142a0806703020222086c05b0046004c026810d03b2071c0138a9b0a8a15040338089860602240438aa8821b008c009821b00fe04340398027061a02f4182802b02860c2c077410d80460134009821b00fe009c18680bd060a00ac0a1823501f3125c122406795e202f455d405b8046016c0ec81e903e2086c03f80130196123403340cb889e31b41358bf517e614d45fb406780b602b4006832a80cb1acc016405b804607a40f881f3001a004c02d83a31bb2017e095802a80b7008c0f9801303d207c41d1800d009a008c0f48117092605e402d80e4801f009c1b9820a801b012c02386cf001a0104007804d041900360268013001a012c2108633088500360398041001a012c02386cf011e05b2006c011001a002c02f842708b9017e039804b008e008c026844b00be0b9c249828b022d017e023804b0d9e01041858013008203ba011c013009a017c07080230082064c5274023809a038402f8587002603841b680cb02b601340bc805b0046118c0ce80651ce6019c0ee82610869019e032805b1ce605e403340238026056c065804d023e05e407c805b050e06841da83df004605d408840f987ba0f641c540cb81c20aec02f4067839a149406580e480cb01341db83b10a4a02aa011c01302b60204026811f02f20a1c1da80e107ba019403380ef04aa043408781dd00460f3a070c1410026056c026811f02ba0abc07083b1076a0bb40dc40e1809a017c009815b0282057407081590da6167415781b5037a03e41768ccf0476065207cc01302b605040ae82af01c20e4416c80f90c690566009815b02820574026811f055e06d40de831f1b3a0ec40cd8287040e12dc0ac8d088337118c28f827c81c3013408f82af036a06f400984a903fe0a1c0ca805b063e367401285b501c216043424195815a19820aec1410026056c026811f0c2202041d8839102ba05e4143858102f201340ca851b0c590576009805f009a3b5a0a0c05f00260134020804b032618cc36940d182862292046c2a90c29017e026811f0026056c068814113a6083c0de805f06da073418486350bca0234225405f809a047c009815b0282274c02f80ad1b9a08d40098391033e0d5c14340e58e060a8202fc0d10282083c0de821513a6057402f842705c2039401283b100c5017e0098313009a079c0cd8e3d195a02ec02f839107660f7a0cdc0130322103c1c2818c82bb01340f380d10282083c0de82150026056c1e482e702ba13ec253827c82bb0b9c1768cad1ae1050606883c901f30134009815b023e050407c8047015a18420a0c04d015605ec009815b00823674308830906da010460f82490bb20d8207cc013009a079c0ee81cd04021982068c01302b601340c9815d03fa03446eb804d023e07f40da8013032602ac1d881dd02f2146c381829f01f210d40a0823d0d92033c0ea40d1809a004c0c9815d03fa02ac0ad81b50102077428d80d109520612068c3b101a2066c03340d182f203e421a81a1021e094c0684193808e01040ee81ff0cc105760ae81790026056c0268703032607740ff81ad0542016c33041ad809a07740ff8013002a0e540958dd88327004c0c9819f828600aa0c9c013005602b4009815b17d618441d8823502f2013408f82c9095612a40c283bb1bb105d60de81b482bb05740ce836482bb0a4c0bc80130c6a056e249848d06d9055e0fc8210802701cc0094155838e00520a8c493076218e4187414197d61732099c0eb084e326c08481ce820305b41fe409188a6)))) (q (q (ReplayFast.packedGroup 6 0x3f20f2c00f060d046e019800f02350446019800f0221078600784d083bf380401941db8e9e00ca0eac00f0db5073e35a8032837f1b3401941bd801e106a0dcc00f077d043e007810f006506d6007862a8367003c18b41018066003c08041af939200ca078c033001e03c20d6c2c10065069e0078e3c8343003c6ab40ed801e03b40194097801e025a073c033001e039a06ac0d500650346019800f01a1067e67a8032833b350c019419b801e2cd20cccd370065065e019800f1b71065648080328327003c3c6418d8eca00ca0c3c00f126906162738032830313ac019417f89ca00ca0bcc00f0db200ca0bac00f0bd505a6007883882bb003c4bb415b801e21b20acc00f0509055600785e88293003c4474147801e20620a0c00f0bbd04d600785d28233003c4984113801e1742072c00f0fa1038600785ce819714e401940b98a7600ca056c00f0b09026600788d2812b003c2b74093801e20ea048c00f0fe1023e29e8032810b14fc019407f801e224a032c3770055018e20781230c0203d2019c033022a01cc065814102da0a3a030c16d002900ce08c803280b703a402acce302121b3a019c30100e605b406580330292156a019c00f0196039401983ab0ade2bfc2ae403381960894180807302da062c2ad82811005008605c857a803f202403c82f70645003e03980ad0042003c215801f02da00cc252836900aa2d740f78064803f003c010801f001a016c0f78c1e80b7003c00f805504d202b4026811709fe10c202ac00d009a02b40fc820303b9007e007842b015a007c01081b3028e0da409584a4801f003c2ed82a304ba00ce00680ad004205b421584a506d1003e056802100aa00cc0b6842b06ea129419f88fd06d2100c026860100b60e540aa800e80b7012c3804055815a0084006894d0bc900ce283852d0a4e007c13c403183f60032011c26500da015200fc021004600c4056801f00b60c7c0198091028e00f4380405b815a10ac01088090b3a383c6ce8135028e04ac19f401f815a008c010801f04160084056842b03f6003467c8091026a2534677818c803f008400f80310046018c190805b00c207ec111800d19f20632030c0310046167404a8245006216743548021003e018c190805b004602b404c80950cae0bdc192800d07a600ac039806080c7008c0188095011e0084013859d03be024a018c023012a00840c18c431766018c58a803103462f540f481f10d6500c60108343015a2b7c01880851b5d018e010809517660d0c0f98bd5034602b456f8daf0c9e186c21181ed17f1008e2158021015a044c01181dd009a076c67c8091129a051c677815b031a19ea011c023004210ac056815906d2038410286608047008421580ad02b20da4166806309c601fc257806b063e061c68c86eb0a6e143c0114159815a044c1ff833b066e103c0ac815b896e195a0acc0ad00420634330407f844a0084056807e812b00843e98094826b0084203847703b20da2047c5010042023c09a864b012a045c0a9c1ef0019023e2808063804202b40314021815a0082045c533011d01fe045807e811b14cc046414b8a6634720a0c3a500fd04ee29984e8820b14cc08241398a660e9a096c5330295046e29986148233093c03f41118a660e62087c53317090406299863681e314cc1e540ed8a663bc2073c53310190396740807e81ab14cc1aa40d18a66396a065c5ed00fd02a611481e68033006403e4099867604ec2ea4085810a3b72049c06f00e2065a010c0730041023e684827c8043004c010809308a2074c00a4021811e05b4047837501320cfc1f880210152035426f80cb145e2b8c05e8aac8197180475f40a98026032c049c08f02d90086047816d01a2023c0b6833f06ea02641f8817f01aa024c009808f02da137c01083430bca07ec24182cb04d602a45a040938026023c0b6845109c6024c009858f0851034600980cb82aa114205dcc6b085e09ac5f840938856023c0b68093067e0dd404c8021023601fc00980bb03ee07c4149816d01a60fc424181010cae0bdc0b384af0a7e153c3748cb101960d9c68f8266819706bc0d18a52817700841a180a9890e1b8204cc08f0032004403c817702f605e40be808f0042004c1a18099015200b413a811908fe09b43578c30815305dc0bc816707ba38841b14099813216743544099804205dc0bd846f02f2117c0098343005a09a413a81e102f205f423f826d178229dc5658a271865023e283808f004200cc00980e7009f0624027408f804200cc047810b1b65023e2158198806710ac03a80770a0e02a2010c021039600cc19480210856004c19b836f09fe141c27a80e90976064404780698776092417d80ed0d921442010c8090856004c0198329066e0dbc271816d00d202640108c0e813300cc034842b02da024c367832907060264134833480d305b426f8069057e179404cc1f7002901a6019832902da137c03485310bc901a6215801300660ca419b836f02da303c0e384830a020cfc09c809309fe01fc2ed8eff1ab6152c04c815305f609f4050812c8067004c27d845100d200ca05cc57f0bee1bf43984095809a182a048c3f707fe0da2031c06306d5022e34984fb00c701340f3405b876a16741c886a9050d007e21580ad09ea0ce2006c0130046086c006801703ee07b400e805b0116) (q (ReplayFast.packedGroup 6 0x1bb43128cd915b603140e2806b004a039434f80ca8077004c14b802103d601440098349068a02c409b8297005610cc08b8143004a37441398665197a18bc1be89b916320fd438380370c8a035c0818a2c804b004c01581170286029c14b802105862e3c58d816f00720df432385ff018e03245ee817d02ae324a010c051160e2ea463780b106fa0d343238ad519b207146e88be8803f004c02881f7015e10cc14b813702c231a450385c5196618f41a58347069a1a646378273038e2fa200dc073002601440108181003e0004012822b06be0f6c0e381d903a6078c17f82eb033a021c0d8801b0e16191c3768cd91b82067a012c013004a0142010c01300a20084012c4af035d008602885bb0302007c000802102f2135c0cb807f02720e3405780930b4601ac2b980c30e1e0aca010c0510302007c00084890922168a00fc2810027007c721803b002600842ac40138076007c721801300ae16dc05a802502ca0ccc1794057804200ee009801f1c861fdc2cb83af0b4e014405a832f026e1b146b586ba804b01442d5841903020092010c0510b56044a009c01f0a0e390c2988021027602dc01d805700260bf415c40138a62007c7218021027602dc01d805700b6004c02e80a700f9004e00f8e43004204ec29880130896103c2f281f70711016e098801e80af0e141ff83de8077007c28383dd021604241c282b9081d008601d801f0a0e0424010403b85ea14c400986030d6e07dc155402185ea14c400980210896103c02b402185ea327400f8507089a0ffc0c7401f8fee01cc0868051003e01cc01d855f0042060407f8092803f0144039803b0abe01ac00f807f027205b40d5809b00b5007e0288073004200ec0c08061003e029c01e837480c301442af8181002612bc0da819b010a02b4378859d115e361464485b0807701cc01d805100420604039806100d601b403785f705ea0fa4046808a80c301440108181002601cc0b6802b00fe016c0ec80a7147e26cc380405b8a62004c26f84a500af0d3c2f2402180a201cc2cb856b0af610440368d6d035617bc04d803b02da0ea2009c05100e6004c2ac802105e61fdc2cb85ab0832060468280258c7a19041f986ed01220652010c07305460ccc09080608027009402d87f7022201cc0b6803b031600ac298807f0276004c0b3839106420a9401082930bc9009602d87f7022201cc012803f12061c0403c83d9076a0ffc02b80f3007705b4096402580b6202428d811f0fee0444039803b07ee0f641db83ff0806162c0128057010603b4032885b0271020e028808319121af465083e10822079c14e81411dc500ee02d87f7022212dc28d8657023a00ec08d405b80a2020c64486bd19420f84208833301d2047402d80df012a047c14e824507c63b8c364824b0775025602d80df025203a43fb8111010601cc0c4804d0492041403a8151012a05220a8c3b7086a0ad20a4c0e9023a062406f80730106016c3fb8111009a041403a822f044e0c641198058820b0144167813b00fa282c16b40df80a203a43fb81110666020c03980df026223b42b8810b0312013401280b702721374192405b8fee044402d40838792020c19983ed013216a2041c0510fee0f242c88181082216ac2d88ef90d7a0fcc2df85730d7632c40398511010604140a0c2a3024104161e485b10fee01cc1f68083026e041474d413580a20bfc1a6841682271b14028818108221af436083f30dda16fc0ed8eec81ff12bc0428b870de1039625780e481cf01447148c1881cb0af413b40e18bba06e203fc13b00fd02b6028810f0331026657f8050812b04ec30181388123076c2df408b81de004c0b3406587b20544191405180ca014405680e105a10196032805180e602440b6808b00a20a047218149082625d414a833302b5022e02882810b560a5c09b8095022a022c15686070cf2088407f409580a21a4402887ab01c9024602880910132025477c86c70d020fa42dd82810c261e94073409980a21eac04ac07300a2052404887670131024604a809101cb01cc0b440958122390c072805a8123014404a87ab01210256283805a80ab141c02a405180e6044c1e4815919121aec658817500a202540a08d0502a9025608983c902b232243638d010666025403680c501360dd2028c1130792056464486bd19420f8420980d30782044c2b985a301d202541e4815901a609ec64486c10dda1afc6668d190cbe15dc2ba83e1082604d4257827f0dc205d4344806d1ada02140df81b700a205fc1eb4105854602bc082401f8e02007c0a88a10830f04f40a280f082bb053c091403b80761c02049c13b012504be248817881ab124c06a8197024504665ff82a706bd024e09c801305ea059a03fc2f50271019608c80650fee01fc097809280ff01fc2ca815880ff1fdc08c80650f0e01fa0a3c3c903a90466039815d01ca0b4207fc1191c86051a032c7f700c9023625781de80cb01940c383330125022e09b82970f6901960328073011605741bd807e811704ec045858f0d52168c1c88321058e03fc1e3408b82b60dec08c4033811600ca007c033001e02320a8c00f02a1052e007814b00650286050803283ff003c6e64081801e020209dc00f027600ca082c105006504e6019800f027104b6019800f025907ce00782e683d3003c1ea40fd801e) (ReplayFast.packedGroup 6 0x4943048ae0801b001c0a782f50019003e0288007029e0be418d8009001612bc17a801914de19cc00780ed015e010a00cc051000e053c18d8009001612bc05e800f021e190a007c0510026006c007834d010a1ba43788cb1115e1b140b0889e801f2c340f681f70175002e003814f0012002c0168ac7157205b4074840f001e07b40fb8abf04d62b5a007c2f510b5002e00480070636053c17a859d07220c8435482a50016003629885e503ee0e34155840f094a0ee41ef400b803600545608999158a05b41ef81250c122aaa004c01b0026029c004800705f2053c17a800b0fca237429882ab071a0fe420283df078a008c421400b80a2026c25782f5082210f43db86c10dda06341ff800d00a212bc04d87b705ea104421e86c10dda06341ff86bb1962004c17a800a801b014400d809b03561d840b8810907bd002e1ef80fb1459002600980510036026c003814f015e03043db861f051a227a003c0090032002400f800705ea0c8c02680d5001a07ec022400980a2006c004801f0ec2002c003800f021a321c0a1809b05ea05ac07a850f07fe0cb4012860d064601ac166804d018a188434e8351082a226c25b81bd086a033c11e40258036003c004801f0016026c257808f0de2189c0b880c4803f003c20f810c8033001c00784af0016026c05780c11a021bcc047850f05ea0de400683248017003c00382f5021a1084071800b081e057407a878b03f60a0c12c400b800e0bd400c800b003e002c007843a8033001c17a8019007a012c1924019800e0bd400c801f81ee03f200cc079001f001c17a800f064a017c00d8009000e0bd40078325064601dc03a80190a0e0a7c15a84af14ae390c207844b0b9a048c0a6840d0a1e227c44d83e1037d00660288e4300d6026c01581ab027e04a43ac815107bd004600d801900a1003e00d8051000e390c17a8009001e004404d804703fe03f40f4806b003306ac44f4011801e068400382f5002207a407780d5022e079c054802b03de00ea008c1a1000e12340c98062801f001c075804d00c6006c028809b000e0b84721800919ee1d8444f81ab00d604ca003c01f004e003c05380070522091c707400780a2007c0748a570012009c00780111c8604540158019112e0b3c5928c131756076401a8c75087e193431880d7000e009200cc051003e295c0048027001e004404d8411087a06ac35e807119420f8c00488508023014404d8e4303ca074452b8c13059e225c0d5807110a1003e013801f01d222ac019800f01f207ca007c027085a007c074840f0e1a003c1c4839b0a52141c15082b10a21003e00f8027085a00cc074840f089614ac2e68191001218041c280a909fa13cc007803702fa00440bd801901421cea01bc0e90322072c2398069009d00ce00f80e9081e009c216817703121c341504027803e002400d80270792226a013c0510036390c44f8411087a1afc68c83e7059e073c42b401f8012202401382b700de1fa2007c3dd091200ca000c13500010026015800f003e00240a1804d006e01260738ac2806f0144009800f003e00ac0048143009a0a640e1863b006e0a5c0104037828607dc024817703f205ac64980dd019a081c126820b04da0d4a004c013003e003c004804d03a2103c14b802103ee07e41c4402180a231a4637834d15a90026028835f13c6306458e804d01ce304c56182c3068a0d2401b81c917b2004c0b98433026e09cc0108699016602c431e8dd1145a19940818008803f004c028800f0866074c27081c1009a0d7c4f18c1315862f64161809d013e0d2c1a38173003e2c742078297026e09cc01086990e0e02bc059863d01ea28b4167810301b100860098433026e05841398e7c803f003c0e981c117b20d7c136823117f5003e00f8021001e03dc0d3400f803e0084249800f03b2103c02b838901ea0e1c2698197010207cc17d8011071e333a02bc00f0062007a010c0130056008408b8143001e007c006803103ea055c14b8bcd18de2fa45838ba91b1a2c8a010c00f02a6007a007c013003e00ac00782971816055c006400f892600840e6800f14d217e4102800c8043124c05581dd084e050c09f85150202172460f401f802601440158433003e0d7c6098b950586121c0b780390042015c5ec81dd0136050c58e837d0c8e19343278cd90c621a3414b813704e632cc05885ff0376040c1988a2d0c7a190470c862505aa207406d40578026015c14b8c0a80af004c028801b039a2b0c1a3834b09b22e5401c816f090e0b0c4f1835f086604dc052837d15ee191c32685ff0c0a040c516863d0d3209bc2d685af17f6115424e8579183a124436440218026007c6098b95007205bc161802b01ce079c60c8263014e050c58e843f0c8e0a5c09b8c0b1966055c2ff80c7043d007e00f8021038e076402b80270a820e8c0fc81f102d6151403380710111015e009802b0042071c0ec803b03f207d414b8b0717522fa46348bcd0d1e068c61d403b82d60e24404812b081d00860288021082e0bac1f780010162061409a81c503c60b4c0dd4021802600ac0108bab161631d4058829718d2015c012c051030a050c0e28b251d562fba010c01300a20a5c09b802116220d34659402180260a5c010803b004a026c02bc1eb022d00960098baf007205bc161837d0c8e17fc0818a2d0c82))) (q (q (ReplayFast.packedGroup 5 0x50c00c8009027208bc009800502f6071c04b82a500f2102a002c143028a04f408b80f109c60eb44dd89831416267c01380048033034c0018009027208bc1758417005e121c01c837d0c9a193c302868d05aa00642ce83210d521104152803300ca159c1f28c711b2d006600481390b460f6c2b981b10d720062017c009027208aa001c02f0006004c0048139009200740ab8056806f07bc00e402f8006124c0cb802e8007002409c801300922ecc0c18a15142631dc00184e303b2071c56f8bf9004f012c01b803d04e609c434d837d0dd2191c37f80b88007002409c801300922ecc63b8039030628545098c7b00de013c0218027038a2fe41be86470a1a3364359827304e21a6c30f86e9000601ac0f880bf1a9e2f52001caa304ee12bc0f8808f17aa0694001404983a20344026806e8027004c023c0090259004e02480090272307c4f280531586011c009807b03ba016402684951826061c58e823300d101ee26c81c101da2e5460b86ad0ca207f433b807b1775004e00481390025014e4f2835f039a08745ec85d904d6302a024c0090272307c4f28049014601fc0f080530bb2004a03fc04902862c744f2835f009a07246098bd904d6302c070836d0b3a01a60348c1c8093079c026804880270464009401b8036075c00940518356014203ec4ed00a101e611c805080e318ec028406f8fba0142036c1ad00a101a600d860880cb006c2b440639a1a004a030c1610025017e47b805080bb38bc028405b9ae6014202bc4470025013e1a68050809702740284047813e0142022c2cf00a1010e1a28050807b0d1c028403b865e014201bc34b00a100d614b80128067006c2bc402d803624e2015c01b127d009e1a48050804b006c46b4023803625f200fc01b12f1006600d88dc802b006c44d400f8036227a006c01b10ad002e00d8870801300340048007029e0bd4049800f02da08dc004800d0b46002c0bb817b08d604bc08b400b8026014400d8009000e053c049800d05ea003c0b686cf07be34cc2d180fb09be129400585090b2603cc05780c30c3e189465886c1145a007a007c50700ea01dc14f815107be0eec09386ce801b0024003814f0136024c0358011018a187c658801305ea14c414b8137196602bc0af82ab1a71002e03580928013006c003831b05f2053c004800b001e16741c883210d520a94006801502da03a400c80bd14da299c3048a288033001c0a7800f064216743548391054a0bd417c831b0012003400a816d0032052c2f28293095e04c407d8023010a138c10082568047014400d86e90de232c44578163003f1b1444f40198036269c57a8af907be) (ReplayFast.packedGroup 3 0x9340f881f700fa019c2a281a90111002e0098005005200fc380804702560032002c0090272004c002800b00820c5400e803703f216cc1ef87010252049c02a400b800a000c00481390026011c018801d006e07e42eb85270b6606cc1d140058006002409c8005001618cc13b400b801204e4002800a801b002409c800b808e043403583eb00260024094807500ee09240a883bb05e2004404d844b05423b34206801b003210f435d86c70d02002c4ca80990059002e006806300150066011800f0056041c02e401180a200440118137006a322a002c047000a011c0048139064209dc191812b05ee33f2002c13d028a)) (q (ReplayFast.packedGroup 2 0x4001800f0276001c011805b016a1a9432280608007051c00084390d7e34641f3813b000e000c1e4801f008a073c01240038002051c21c86bb19fe00ec02d806d1a56017c057850f0006005400b8a568007000409d810c800301cc00480130272000c00281c303a20344026800100e209ac01085db0016) (ReplayFast.packedGroup 0 0x7f700e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23038 : (runProg 6 (evenMask 217) (s23038,get4 s23038 0) p23038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5931 := (m.poolC false [39] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h29 h40 h64 h78 h79 h84 h87 h90 h92 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s23038 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4948 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1188 87),(R Z6597 u64 64),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z2323 109),(R (R Z7647 u24 24) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R Z5277 u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u29 Z1523 29),(R Z6843 u92 92),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u49 Z2529 49),Z3619⟩,⟨⟨(R u43 Z522 43),(R Z5477 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1837,(R Z7139 u40 40),Z1837,Z1837⟩,Z2780,Z3866⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z5864,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z2028,(R (R Z7394 u16 16) u64 64),Z2028,Z2028⟩,(R u124 Z2975 124),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5012,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1254,(R Z6730 u64 64),Z1254,Z1254⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7681 u24 24) u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3393⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z5308 u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u127 (R u87 Z1607 87) 127),(R Z6872 u40 40),(R u127 (R u87 Z1607 87) 127),(R u127 (R u87 Z1607 87) 127)⟩,(R u49 Z2579 49),Z3683⟩,⟨⟨(R Z590 u16 16),Z5666,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1882,(R Z7264 u64 64),Z1882,Z1882⟩,(R u127 (R u87 Z2822 87) 127),Z4082⟩,⟨⟨(R Z986 u84 84),Z6094,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2092,(R (R Z7452 u64 64) u92 92),Z2092,Z2092⟩,(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),Z4496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5047,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u90 Z1356 90) u92 92),(R (R Z6778 u16 16) u64 64),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨Z2481,(R (R Z7755 u40 40) u92 92),Z2481,Z2481⟩,Z3464⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z5361 u84 84),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R Z1677 u92 92),(R Z6975 u24 24),(R Z1677 u92 92),(R Z1677 u92 92)⟩,(R u124 Z2668 124),Z3761⟩,⟨⟨(R u78 Z702 78),Z5703,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1939,(R Z7325 u16 16),Z1939,Z1939⟩,Z2867,(R (R Z4196 u22 22) u79 79)⟩,⟨⟨(R Z1093 u93 93),Z6374,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2178,(R Z7521 u64 64),Z2178,Z2178⟩,(R Z3181 u64 64),Z4576⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5216 u22 22) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1419,(R Z6817 u64 64),Z1419,Z1419⟩,⟨(R u113 Z2511 113),Z7792,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3517⟩,⟨⟨Z489,(R Z5446 u22 22),Z489,Z489⟩,⟨Z1772,(R Z7041 u24 24),Z1772,Z1772⟩,(R u113 Z2726 113),Z3818⟩,⟨⟨(R Z748 u16 16),Z5779,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1986,(R Z7345 u16 16),Z1986,Z1986⟩,Z2886,(R Z4246 u79 79)⟩,⟨⟨Z1144,(R Z6466 u24 24),Z1144,Z1144⟩,⟨(R u43 Z2243 43),(R Z7587 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4957 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1192 87),(R Z6606 u40 40),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 Z2327 109),(R (R Z7659 u24 24) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3322⟩,⟨⟨(R u1 Z206 1),(R Z5281 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u78 Z1559 78),(R (R Z6847 u64 64) u92 92),(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R u113 Z2549 113),Z3635⟩,⟨⟨(R u107 Z542 107),(R Z5488 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1858 u40 40),(R Z7151 u64 64),(R Z1858 u40 40),(R Z1858 u40 40)⟩,Z2784,Z3875⟩,⟨⟨(R u90 Z926 90),(R Z5991 u92 92),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z2046 u111 111),(R Z7405 u40 40),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u90 Z2982 90),(R Z4346 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5016,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1290 90),(R Z6752 u24 24),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u109 Z2363 109),Z7701,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3399⟩,⟨⟨(R u78 Z291 78),(R (R Z5319 u22 22) u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z6895 u40 40),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u113 Z2605 113),Z3708⟩,⟨⟨Z596,Z5675,Z596,Z596⟩,⟨(R Z1888 u108 108),(R (R Z7295 u16 16) u24 24),(R Z1888 u108 108),(R Z1888 u108 108)⟩,(R u87 Z2829 87),Z4092⟩,⟨⟨Z997,Z6182,Z997,Z997⟩,⟨(R Z2100 u72 72),(R Z7462 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z3105,Z4554⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5196 u79 79) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1362,(R Z6787 u40 40),Z1362,Z1362⟩,⟨(R u49 Z2490 49),(R Z7775 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R u1 Z414 1),(R Z5377 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6986 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2682 49),Z3765⟩,⟨⟨(R u78 Z712 78),Z5759,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1960,(R Z7329 u16 16),Z1960,Z1960⟩,Z2872,(R Z4216 u79 79)⟩,⟨⟨Z1127,Z6406,Z1127,Z1127⟩,⟨(R Z2204 u108 108),Z7535,(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z3195,Z4602⟩⟩,⟨⟨⟨Z139,(R Z5248 u79 79),Z139,Z139⟩,⟨(R u29 Z1467 29),(R (R Z6823 u24 24) u40 40),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u113 Z2516 113),(R Z7797 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3553⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z5450 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1779,(R Z7059 u16 16),Z1779,Z1779⟩,Z2745,Z3826⟩,⟨⟨(R u78 Z816 78),Z5797,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1991,(R (R (R Z7361 u16 16) u64 64) u92 92),Z1991,Z1991⟩,(R u49 Z2902 49),(R Z4268 u84 84)⟩,⟨⟨(R u87 Z1175 87),(R Z6486 u24 24),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u43 Z2249 43),(R Z7606 u40 40),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u127 Z3293 127),(R (R Z4921 u79 79) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4961 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1197 87),(R Z6658 u40 40),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u45 Z2331 45),(R Z7664 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3333⟩,⟨⟨(R u65 Z227 65),(R Z5288 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u78 Z1565 78),(R Z6855 u64 64),(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u113 Z2553 113),Z3653⟩,⟨⟨(R u107 Z558 107),(R Z5495 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1864,(R Z7159 u40 40),Z1864,Z1864⟩,(R (R Z2809 u23 23) u63 63),Z3881⟩,⟨⟨(R Z957 u23 23),(R Z6007 u40 40),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2077,(R Z7422 u64 64),Z2077,Z2077⟩,(R u124 Z2986 124),(R Z4356 u22 22)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5023,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1341 90),(R Z6765 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7717 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3417⟩,⟨⟨(R u8 Z302 8),(R (R Z5323 u22 22) u84 84),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z6922 u16 16) u92 92),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,Z2647,Z3735⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z5682,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u45 Z1898 45),(R (R Z7308 u16 16) u24 24),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u127 (R u87 Z2833 87) 127),Z4104⟩,⟨⟨Z1004,(R (R Z6270 u16 16) u40 40),Z1004,Z1004⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7476 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u127 (R u109 Z3134 109) 127),Z4560⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5202 u79 79) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1371,(R Z6796 u92 92),Z1371,Z1371⟩,⟨(R u49 Z2499 49),(R Z7782 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3496⟩,⟨⟨Z455,(R Z5388 u84 84),Z455,Z455⟩,⟨Z1746,Z7005,Z1746,Z1746⟩,(R u49 Z2700 49),Z3795⟩,⟨⟨(R u78 Z718 78),Z5766,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R Z1965 u40 40),(R (R Z7334 u16 16) u24 24),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2877,(R Z4224 u79 79)⟩,⟨⟨Z1133,Z6422,Z1133,Z1133⟩,⟨(R u43 Z2216 43),(R Z7553 u40 40),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3208,Z4630⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5256 u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u29 Z1474 29),(R Z6829 u92 92),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2520 113),(R Z7805 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3589⟩,⟨⟨(R u90 Z501 90),(R Z5466 u22 22),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1784,(R Z7089 u40 40),Z1784,Z1784⟩,Z2764,Z3831⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5812,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1995,(R (R Z7369 u16 16) u64 64),Z1995,Z1995⟩,(R Z2942 u123 123),(R Z4282 u84 84)⟩,⟨⟨(R u87 Z1179 87),Z6526,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z2310 45),(R Z7617 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u127 (R u124 Z3297 124) 127),(R Z4929 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4994,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1229 87),Z6682,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 Z2337 45),(R (R Z7674 u24 24) u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3375⟩,⟨⟨Z244,(R Z5299 u79 79),Z244,Z244⟩,⟨Z1578,(R Z6868 u64 64),Z1578,Z1578⟩,(R u113 Z2557 113),Z3665⟩,⟨⟨(R Z586 u16 16),(R Z5504 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1873,(R Z7196 u40 40),Z1873,Z1873⟩,(R (R Z2813 u23 23) u63 63),(R Z4062 u22 22)⟩,⟨⟨(R Z962 u23 23),(R Z6054 u24 24),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2083,(R (R Z7433 u24 24) u64 64),Z2083,Z2083⟩,(R u90 Z2990 90),Z4476⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5031,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1351 90),(R Z6771 u16 16),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z7740 u64 64) u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3439⟩,⟨⟨(R u87 Z345 87),(R Z5355 u84 84),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1671,(R (R Z6931 u16 16) u64 64),Z1671,Z1671⟩,(R Z2652 u60 60),Z3756⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5691,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u109 Z1924 109),(R (R Z7320 u16 16) u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2863 u24 24) u40 40),Z4116⟩,⟨⟨Z1042,(R Z6325 u40 40),Z1042,Z1042⟩,⟨Z2155,(R (R Z7502 u24 24) u92 92),Z2155,Z2155⟩,(R u127 (R u109 Z3145 109) 127),Z4568⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5210 u22 22) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1409 u92 92) u123 123),(R Z6805 u64 64),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u113 Z2507 113),(R (R Z7786 u40 40) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩,⟨⟨(R Z481 u14 14),(R Z5403 u84 84),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1768,(R Z7022 u40 40),Z1768,Z1768⟩,(R u113 Z2714 113),Z3811⟩,⟨⟨(R u78 Z722 78),Z5772,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1980,(R (R Z7339 u16 16) u24 24),Z1980,Z1980⟩,Z2881,(R Z4234 u79 79)⟩,⟨⟨Z1137,Z6442,Z1137,Z1137⟩,⟨(R u107 Z2232 107),(R (R Z7572 u24 24) u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u127 Z3241 127),Z4668⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R Z5271 u79 79),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u29 Z1490 29),(R Z6839 u92 92),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u49 Z2525 49),(R (R Z7836 u40 40) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩,⟨⟨(R u90 Z505 90),(R Z5471 u22 22),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u107 Z1819 107),(R Z7116 u24 24),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2775,Z3847⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5841,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2020 u40 40),(R (R Z7384 u16 16) u40 40),(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R (R Z2968 u26 26) u60 60),(R Z4296 u84 84)⟩,⟨⟨(R u87 Z1183 87),(R Z6578 u40 40),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z2315 109),(R (R Z7622 u40 40) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3307 124),(R Z4940 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4950 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1189 87),(R Z6598 u64 64),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z2324 109),(R Z7652 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩,⟨⟨Z194,(R Z5278 u79 79),Z194,Z194⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6844 u92 92),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u49 Z2530 49),Z3620⟩,⟨⟨(R u43 Z525 43),(R Z5482 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1840,Z7141,Z1840,Z1840⟩,Z2781,Z3868⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z5931 u40 40),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z2032,(R (R Z7396 u16 16) u64 64),Z2032,Z2032⟩,(R u124 (R u90 Z2976 90) 124),(R Z4330 u22 22)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5013,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1278 u26 26),(R Z6738 u92 92),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 Z2360 109),(R (R Z7684 u24 24) u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3394⟩,⟨⟨(R u78 Z281 78),(R (R Z5315 u22 22) u84 84),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u127 (R u87 Z1616 87) 127),(R (R Z6873 u40 40) u64 64),(R u127 (R u87 Z1616 87) 127),(R u127 (R u87 Z1616 87) 127)⟩,(R u49 Z2588 49),Z3684⟩,⟨⟨(R Z591 u16 16),Z5667,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1884 u108 108),(R Z7266 u40 40),(R Z1884 u108 108),(R Z1884 u108 108)⟩,(R u87 Z2823 87),Z4084⟩,⟨⟨Z991,(R Z6098 u64 64),Z991,Z991⟩,⟨(R Z2097 u72 72),(R Z7455 u40 40),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),Z4498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5049,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1358 90),Z6779,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R Z2482 u108 108) u111 111),(R (R (R Z7758 u40 40) u64 64) u92 92),(R (R Z2482 u108 108) u111 111),(R (R Z2482 u108 108) u111 111)⟩,Z3465⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z5373 u84 84),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6976 u24 24) u40 40),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 Z2671 124),Z3762⟩,⟨⟨(R u78 Z708 78),Z5753,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1943,(R (R Z7326 u16 16) u40 40),Z1943,Z1943⟩,Z2869,(R Z4206 u79 79)⟩,⟨⟨Z1122,Z6386,Z1122,Z1122⟩,⟨Z2201,(R (R Z7525 u40 40) u92 92),Z2201,Z2201⟩,(R Z3182 u64 64),Z4584⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5217 u22 22) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1421,(R (R Z6819 u24 24) u92 92),Z1421,Z1421⟩,⟨(R u113 Z2512 113),(R Z7793 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3519⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5447 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1773,(R Z7053 u16 16),Z1773,Z1773⟩,Z2734,Z3820⟩,⟨⟨(R Z749 u16 16),Z5781,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1988,(R (R Z7347 u16 16) u40 40),Z1988,Z1988⟩,Z2888,(R Z4248 u79 79)⟩,⟨⟨Z1145,(R (R Z6469 u24 24) u40 40),Z1145,Z1145⟩,⟨(R u43 Z2244 43),(R Z7599 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u127 (R (R Z3262 u111 111) u123 123) 127),Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4958 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1194 87),(R Z6630 u40 40),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R (R u109 Z2328 109) u111 111),(R (R Z7661 u24 24) u40 40),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3324⟩,⟨⟨(R u65 Z221 65),(R Z5283 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z6850 u40 40),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R u113 Z2550 113),Z3637⟩,⟨⟨(R u107 Z547 107),(R Z5489 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1860 u40 40),(R Z7152 u40 40),(R Z1860 u40 40),(R Z1860 u40 40)⟩,Z2785,Z3877⟩,⟨⟨(R u90 Z927 90),Z5994,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z2047 u111 111),Z7406,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u124 Z2983 124),(R Z4350 u22 22)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5017,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1306 u93 93),(R Z6754 u92 92),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7704 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3412⟩,⟨⟨(R u78 Z293 78),(R (R Z5320 u22 22) u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6905 u24 24),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2617 113),Z3716⟩,⟨⟨Z602,Z5676,Z602,Z602⟩,⟨(R Z1889 u108 108),(R (R Z7301 u16 16) u40 40),(R Z1889 u108 108),(R Z1889 u108 108)⟩,(R u127 Z2830 127),Z4094⟩,⟨⟨Z998,(R Z6186 u24 24),Z998,Z998⟩,⟨(R Z2101 u72 72),(R Z7468 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u45 (R u29 Z3115 29) 45),Z4556⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5198 u79 79) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1365,Z6788,Z1365,Z1365⟩,⟨(R u49 Z2491 49),(R Z7776 u40 40),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨(R u65 Z434 65),(R Z5378 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6991 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2687 49),Z3774⟩,⟨⟨(R u78 Z713 78),Z5761,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1961,(R (R Z7331 u16 16) u64 64),Z1961,Z1961⟩,Z2873,(R Z4218 u79 79)⟩,⟨⟨Z1128,(R Z6410 u92 92),Z1128,Z1128⟩,⟨Z2206,(R Z7538 u64 64),Z2206,Z2206⟩,Z3205,Z4604⟩⟩,⟨⟨⟨Z141,(R Z5249 u79 79),Z141,Z141⟩,⟨(R u29 Z1468 29),(R Z6824 u24 24),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),(R Z7802 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3557⟩,⟨⟨(R u78 Z498 78),(R Z5452 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1780,(R Z7060 u16 16),Z1780,Z1780⟩,Z2748,Z3828⟩,⟨⟨(R u78 Z819 78),Z5800,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1992,(R Z7362 u16 16),Z1992,Z1992⟩,(R u113 Z2924 113),(R Z4274 u84 84)⟩,⟨⟨(R u87 Z1176 87),Z6498,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u43 Z2251 43),Z7608,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u127 Z3294 127),(R (R Z4922 u22 22) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4964 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1198 87),(R (R Z6669 u40 40) u64 64),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u45 Z2332 45),(R (R Z7667 u24 24) u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3339⟩,⟨⟨(R u65 Z232 65),(R Z5290 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1572,(R Z6857 u40 40),Z1572,Z1572⟩,(R u113 Z2554 113),Z3654⟩,⟨⟨(R Z559 u79 79),(R Z5497 u22 22),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1866,(R Z7160 u40 40),Z1866,Z1866⟩,(R Z2810 u23 23),(R Z4054 u79 79)⟩,⟨⟨(R Z958 u23 23),Z6022,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2078,(R (R Z7424 u24 24) u92 92),Z2078,Z2078⟩,(R u124 (R u90 Z2987 90) 124),(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5024,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1342 90),(R (R Z6767 u16 16) u24 24),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7731 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3432⟩,⟨⟨(R u8 Z305 8),(R (R Z5325 u22 22) u84 84),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1660,(R Z6923 u16 16),Z1660,Z1660⟩,(R Z2649 u60 60),Z3738⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z5683,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u45 Z1905 45),(R (R Z7314 u16 16) u40 40),(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2840,Z4106⟩,⟨⟨Z1005,(R Z6278 u16 16),Z1005,Z1005⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7478 u40 40) u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u109 Z3137 109),Z4562⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5203 u79 79) u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1397,Z6799,Z1397,Z1397⟩,⟨(R u49 Z2500 49),(R Z7783 u40 40),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3498⟩,⟨⟨Z459,(R Z5392 u84 84),Z459,Z459⟩,⟨Z1754,(R Z7008 u64 64),Z1754,Z1754⟩,(R u113 Z2708 113),Z3799⟩,⟨⟨(R u78 Z719 78),Z5768,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1973,(R (R Z7335 u16 16) u24 24),Z1973,Z1973⟩,Z2878,(R Z4226 u79 79)⟩,⟨⟨Z1134,Z6430,Z1134,Z1134⟩,⟨(R u43 Z2218 43),(R Z7554 u40 40),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3209,Z4652⟩⟩,⟨⟨⟨Z161,(R Z5268 u79 79),Z161,Z161⟩,⟨(R u29 Z1475 29),(R Z6833 u40 40),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2521 113),(R (R Z7807 u40 40) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3591⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z5467 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u43 Z1789 43),(R Z7101 u40 40),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2769,Z3832⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5823,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1996,(R (R Z7371 u16 16) u40 40),Z1996,Z1996⟩,Z2946,(R Z4284 u84 84)⟩,⟨⟨(R u87 Z1180 87),(R Z6534 u92 92),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z2311 45),(R Z7618 u40 40),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u127 Z3298 127),(R Z4933 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4995,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1231 87),(R Z6698 u64 64),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 Z2356 109),(R (R Z7675 u24 24) u40 40),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩,⟨⟨Z247,(R Z5301 u79 79),Z247,Z247⟩,⟨(R u29 Z1584 29),(R Z6869 u40 40),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2558 113),Z3668⟩,⟨⟨(R Z587 u16 16),Z5663,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1875,(R Z7221 u40 40),Z1875,Z1875⟩,(R u127 Z2815 127),(R Z4063 u22 22)⟩,⟨⟨(R u87 Z979 87),Z6058,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2086,(R Z7443 u64 64),Z2086,Z2086⟩,(R u90 Z2991 90),Z4478⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5034,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1353 90),(R (R Z6773 u16 16) u40 40),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7742 u40 40) u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R Z5356 u84 84),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R Z1673 u92 92),(R Z6953 u40 40),(R Z1673 u92 92),(R Z1673 u92 92)⟩,(R u124 Z2659 124),Z3758⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5694,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u109 Z1925 109),(R Z7321 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R Z4190 u79 79) u84 84)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6326 u40 40),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2175,(R (R Z7506 u24 24) u40 40),Z2175,Z2175⟩,Z3158,Z4570⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5212 u22 22) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z6808 u92 92),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u113 Z2508 113),Z7787,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z5404 u84 84),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1769,(R Z7023 u40 40),Z1769,Z1769⟩,(R u113 Z2718 113),Z3813⟩,⟨⟨(R u78 Z723 78),Z5774,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1981,(R (R Z7340 u16 16) u24 24),Z1981,Z1981⟩,Z2882,(R Z4236 u79 79)⟩,⟨⟨Z1140,(R Z6450 u24 24),Z1140,Z1140⟩,⟨(R u107 Z2234 107),(R (R Z7577 u24 24) u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u127 Z3246 127),Z4676⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5272 u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u29 Z1491 29),(R Z6840 u92 92),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u49 Z2526 49),(R (R Z7839 u40 40) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩,⟨⟨Z512,(R Z5474 u22 22),Z512,Z512⟩,⟨(R u107 Z1827 107),(R (R Z7117 u24 24) u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2776,Z3849⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5843,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2021 u40 40),(R (R Z7385 u16 16) u40 40),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R (R Z2970 u26 26) u60 60),(R Z4306 u84 84)⟩,⟨⟨(R u87 Z1184 87),Z6582,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z2316 109),(R (R Z7637 u24 24) u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 Z3308 124),(R Z4942 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4954 u22 22),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1190 87),(R Z6599 u64 64),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z2325 109),(R (R Z7654 u24 24) u40 40),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3320⟩,⟨⟨(R u1 Z195 1),(R Z5279 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1556 90),(R Z6845 u92 92),(R u90 Z1556 90),(R u90 Z1556 90)⟩,(R u49 Z2531 49),Z3632⟩,⟨⟨(R u43 Z530 43),(R Z5483 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1851,(R Z7144 u64 64),Z1851,Z1851⟩,Z2782,Z3873⟩,⟨⟨(R Z906 u22 22),Z5978,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z2043 u111 111),(R Z7399 u24 24),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2978,(R Z4332 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5014,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1283 90),(R Z6742 u40 40),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 Z2361 109),(R (R Z7686 u24 24) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3395⟩,⟨⟨(R u78 Z282 78),(R (R Z5317 u22 22) u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1625,(R Z6877 u64 64),Z1625,Z1625⟩,(R u113 Z2602 113),Z3688⟩,⟨⟨Z592,Z5668,Z592,Z592⟩,⟨(R Z1885 u108 108),(R Z7272 u40 40),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R u127 Z2827 127),Z4086⟩,⟨⟨Z992,Z6118,Z992,Z992⟩,⟨(R Z2098 u72 72),Z7457,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),Z4500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5052,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z6781 u24 24),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R (R Z2483 u108 108) u111 111),(R Z7770 u40 40),(R (R Z2483 u108 108) u111 111),(R (R Z2483 u108 108) u111 111)⟩,Z3467⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z5374 u84 84),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6980 u24 24),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R Z2677 u84 84),Z3763⟩,⟨⟨(R u78 Z710 78),Z5754,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1949,(R Z7327 u16 16),Z1949,Z1949⟩,Z2870,(R Z4208 u79 79)⟩,⟨⟨Z1124,Z6394,Z1124,Z1124⟩,⟨(R Z2202 u108 108),(R Z7526 u92 92),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3183,Z4592⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5218 u22 22) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1430,(R Z6820 u24 24),Z1430,Z1430⟩,⟨(R u113 Z2513 113),(R Z7795 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3521⟩,⟨⟨(R u78 Z492 78),(R Z5448 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1774,(R (R Z7056 u16 16) u24 24),Z1774,Z1774⟩,Z2736,Z3821⟩,⟨⟨Z750,Z5784,Z750,Z750⟩,⟨Z1989,(R (R Z7353 u16 16) u92 92),Z1989,Z1989⟩,Z2889,(R (R Z4254 u22 22) u84 84)⟩,⟨⟨Z1146,(R (R Z6470 u24 24) u40 40),Z1146,Z1146⟩,⟨(R u43 Z2246 43),Z7601,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4959 u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1195 87),Z6646,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2329,(R Z7662 u24 24),Z2329,Z2329⟩,Z3325⟩,⟨⟨(R u65 Z225 65),(R Z5286 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1563 90),Z6851,(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨(R u107 Z548 107),(R Z5492 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1862 u40 40),(R Z7157 u64 64),(R Z1862 u40 40),(R Z1862 u40 40)⟩,Z2786,Z3878⟩,⟨⟨(R Z932 u84 84),(R Z6005 u40 40),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z2048 u111 111),(R Z7410 u64 64),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u124 Z2984 124),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5019,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1338 90),(R Z6758 u40 40),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7708,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3413⟩,⟨⟨(R Z296 u72 72),(R (R Z5321 u22 22) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z6917 u16 16),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R Z2626 u123 123),Z3719⟩,⟨⟨(R Z613 u108 108),Z5678,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1890,(R Z7302 u16 16),Z1890,Z1890⟩,(R u127 (R u87 Z2831 87) 127),Z4096⟩,⟨⟨Z999,(R Z6242 u16 16),Z999,Z999⟩,⟨Z2102,(R Z7474 u40 40),Z2102,Z2102⟩,(R u45 (R u29 Z3124 29) 45),Z4558⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5199 u79 79) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,(R Z6792 u64 64),Z1368,Z1368⟩,⟨(R u49 Z2495 49),Z7778,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨(R u65 Z440 65),(R Z5380 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1731,(R (R Z6995 u40 40) u92 92),Z1731,Z1731⟩,(R u49 Z2688 49),Z3793⟩,⟨⟨(R u78 Z714 78),Z5762,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1962,(R (R Z7332 u16 16) u24 24),Z1962,Z1962⟩,Z2874,(R Z4220 u79 79)⟩,⟨⟨Z1131,Z6414,Z1131,Z1131⟩,⟨(R u43 Z2212 43),(R Z7540 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3206,Z4614⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z5250 u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u29 Z1471 29),(R Z6827 u24 24),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2518 113),(R Z7803 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3581⟩,⟨⟨(R u90 Z499 90),(R Z5464 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1781,(R (R Z7062 u16 16) u40 40),Z1781,Z1781⟩,(R Z2757 u22 22),Z3829⟩,⟨⟨(R (R Z828 u72 72) u79 79),Z5805,(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨Z1993,(R (R Z7364 u16 16) u40 40),Z1993,Z1993⟩,(R u113 Z2928 113),(R Z4276 u84 84)⟩,⟨⟨(R u87 Z1177 87),Z6506,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 Z2299 45),(R Z7611 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u127 (R u124 Z3295 124) 127),(R Z4927 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4992,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1199 87),(R (R Z6671 u40 40) u64 64),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 Z2334 45),(R (R Z7672 u24 24) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3341⟩,⟨⟨(R u65 Z233 65),(R Z5296 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1573 29),(R Z6862 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u113 Z2555 113),Z3656⟩,⟨⟨Z565,(R Z5499 u22 22),Z565,Z565⟩,⟨Z1867,(R (R Z7162 u40 40) u64 64),Z1867,Z1867⟩,(R (R Z2811 u23 23) u63 63),(R Z4056 u79 79)⟩,⟨⟨(R Z959 u23 23),(R Z6027 u64 64),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2080,(R (R Z7428 u24 24) u40 40),Z2080,Z2080⟩,(R u124 (R u90 Z2988 90) 124),(R Z4364 u22 22)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1343 90),(R (R Z6769 u16 16) u92 92),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2435,(R (R Z7735 u40 40) u92 92),Z2435,Z2435⟩,Z3434⟩,⟨⟨(R u8 Z309 8),(R Z5353 u84 84),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1665,(R Z6924 u16 16),Z1665,Z1665⟩,(R Z2650 u60 60),Z3739⟩,⟨⟨Z618,Z5685,Z618,Z618⟩,⟨Z1913,(R Z7315 u16 16),Z1913,Z1913⟩,Z2841,Z4108⟩,⟨⟨Z1009,(R (R Z6289 u16 16) u64 64),Z1009,Z1009⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7482 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u109 Z3139 109),Z4564⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5204 u79 79) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1403,(R Z6800 u40 40),Z1403,Z1403⟩,⟨(R u49 Z2505 49),(R Z7784 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨Z463,(R Z5395 u84 84),Z463,Z463⟩,⟨Z1755,(R Z7010 u40 40),Z1755,Z1755⟩,(R u113 Z2712 113),Z3800⟩,⟨⟨(R u78 Z720 78),Z5769,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1975,(R (R (R Z7337 u16 16) u24 24) u40 40),Z1975,Z1975⟩,Z2879,(R Z4228 u79 79)⟩,⟨⟨Z1135,Z6434,Z1135,Z1135⟩,⟨(R u43 Z2223 43),(R (R Z7556 u40 40) u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3210,Z4656⟩⟩,⟨⟨⟨Z176,(R Z5269 u79 79),Z176,Z176⟩,⟨(R u29 Z1477 29),Z6834,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2523 49),(R Z7819 u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3599⟩,⟨⟨(R u78 Z503 78),(R Z5468 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u107 Z1815 107),(R Z7111 u24 24),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2770,Z3842⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5826,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2017 u40 40),(R (R Z7377 u16 16) u40 40),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2952,(R Z4292 u84 84)⟩,⟨⟨(R u87 Z1181 87),(R Z6542 u92 92),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 Z2312 45),(R Z7619 u40 40),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3301 124),(R Z4935 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4998,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1236 87),(R Z6721 u92 92),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 Z2357 109),(R (R Z7676 u24 24) u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3380⟩,⟨⟨(R u8 Z251 8),(R Z5303 u79 79),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u87 Z1603 87),(R Z6870 u40 40),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2575,Z3672⟩,⟨⟨(R Z588 u16 16),Z5664,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1876,(R (R Z7232 u24 24) u40 40),Z1876,Z1876⟩,(R u127 Z2818 127),(R Z4064 u22 22)⟩,⟨⟨(R u87 Z980 87),Z6066,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2087,(R (R Z7447 u40 40) u92 92),Z2087,Z2087⟩,(R u124 Z3089 124),Z4486⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5043,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z6774 u16 16),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z7748 u40 40) u92 92),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3462⟩,⟨⟨(R u8 Z354 8),(R Z5358 u84 84),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1674 u92 92),(R Z6965 u40 40),(R Z1674 u92 92),(R Z1674 u92 92)⟩,(R u124 Z2662 124),Z3759⟩,⟨⟨(R u78 Z698 78),Z5698,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u109 Z1930 109),(R Z7323 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R Z4192 u79 79) u84 84)⟩,⟨⟨(R u87 Z1071 87),Z6350,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2176,(R Z7507 u24 24),Z2176,Z2176⟩,Z3176,Z4572⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5213 u22 22) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1411 u92 92) u123 123),(R Z6812 u40 40),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u113 Z2509 113),(R Z7790 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨(R u78 Z486 78),(R Z5410 u84 84),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1770,(R Z7024 u40 40),Z1770,Z1770⟩,(R u113 Z2719 113),Z3816⟩,⟨⟨(R Z746 u16 16),Z5775,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1982,(R (R (R Z7342 u16 16) u24 24) u64 64),Z1982,Z1982⟩,Z2884,(R Z4238 u79 79)⟩,⟨⟨Z1142,(R (R Z6454 u24 24) u92 92),Z1142,Z1142⟩,⟨(R u107 Z2239 107),(R Z7582 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u127 Z3252 127),Z4680⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5273 u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1492 29),(R Z6841 u92 92),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u49 Z2527 49),Z3616⟩,⟨⟨(R u43 Z519 43),(R Z5475 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1828 107),(R Z7122 u40 40),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2778,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5845,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2025,(R (R Z7386 u16 16) u40 40),Z2025,Z2025⟩,(R (R Z2972 u26 26) u60 60),(R Z4308 u84 84)⟩,⟨⟨(R u87 Z1185 87),Z6586,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z2317 109),(R (R Z7642 u24 24) u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3309 124),(R Z4946 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4956 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1191 87),(R Z6605 u40 40),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 Z2326 109),(R Z7656 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3321⟩,⟨⟨(R u1 Z200 1),(R Z5280 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z6846 u92 92),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R u49 Z2532 49),Z3633⟩,⟨⟨(R u43 Z531 43),(R Z5486 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1853,(R Z7146 u40 40),Z1853,Z1853⟩,Z2783,Z3874⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5989 u92 92),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R Z2044 u111 111),(R Z7401 u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u90 Z2979 90),(R Z4344 u22 22)⟩⟩,⟨⟨⟨Z35,Z5015,Z35,Z35⟩,⟨(R u90 Z1284 90),(R Z6747 u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7699 u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3397⟩,⟨⟨(R u78 Z290 78),(R (R Z5318 u22 22) u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1626,(R Z6880 u64 64),Z1626,Z1626⟩,(R u113 Z2604 113),Z3707⟩,⟨⟨Z593,Z5670,Z593,Z593⟩,⟨(R Z1887 u108 108),(R Z7293 u16 16),(R Z1887 u108 108),(R Z1887 u108 108)⟩,(R u127 (R u87 Z2828 87) 127),Z4088⟩,⟨⟨Z993,(R Z6122 u24 24),Z993,Z993⟩,⟨(R Z2099 u72 72),(R Z7460 u64 64),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u124 (R (R Z3104 u92 92) u108 108) 124),Z4508⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5193 u22 22) u79 79) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z6783 u92 92),Z1360,Z1360⟩,⟨(R (R Z2484 u108 108) u111 111),Z7772,(R (R Z2484 u108 108) u111 111),(R (R Z2484 u108 108) u111 111)⟩,Z3488⟩,⟨⟨Z406,(R Z5375 u84 84),Z406,Z406⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6981 u24 24) u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2681,Z3764⟩,⟨⟨(R u78 Z711 78),Z5756,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1950,(R Z7328 u16 16),Z1950,Z1950⟩,Z2871,(R Z4214 u79 79)⟩,⟨⟨Z1125,(R Z6402 u24 24),Z1125,Z1125⟩,⟨(R Z2203 u108 108),(R (R Z7530 u64 64) u92 92),(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3186,Z4600⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5220 u22 22) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z6822 u24 24),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u113 Z2515 113),(R Z7796 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3524⟩,⟨⟨(R u78 Z496 78),(R Z5449 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1778,(R (R Z7058 u16 16) u92 92),Z1778,Z1778⟩,Z2737,Z3823⟩,⟨⟨(R u78 Z815 78),Z5796,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1990,(R (R (R Z7356 u16 16) u40 40) u92 92),Z1990,Z1990⟩,Z2893,(R (R Z4256 u22 22) u84 84)⟩,⟨⟨Z1147,(R Z6478 u24 24),Z1147,Z1147⟩,⟨(R u43 Z2247 43),(R Z7604 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u127 (R u124 Z3291 124) 127),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4960 u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1196 87),(R Z6650 u64 64),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u45 Z2330 45),(R Z7663 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩,⟨⟨(R u65 Z226 65),(R Z5287 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6852,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R u113 Z2552 113),Z3641⟩,⟨⟨(R u107 Z554 107),(R Z5494 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1863 u40 40),(R Z7158 u40 40),(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2787,Z3879⟩,⟨⟨Z936,(R Z6006 u40 40),Z936,Z936⟩,⟨Z2076,(R Z7417 u40 40),Z2076,Z2076⟩,(R u124 (R u90 Z2985 90) 124),(R Z4354 u22 22)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5022,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1340 90),(R Z6764 u16 16),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7711 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3415⟩,⟨⟨Z300,(R (R Z5322 u22 22) u84 84),Z300,Z300⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z6920 u16 16) u24 24),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2628,Z3733⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5681,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u45 Z1892 45),(R (R Z7306 u16 16) u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u87 Z2832 87),Z4100⟩,⟨⟨Z1003,(R (R Z6246 u16 16) u24 24),Z1003,Z1003⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7475 u40 40),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u45 (R u29 Z3125 29) 45),Z4559⟩⟩,⟨⟨⟨Z87,(R (R Z5200 u79 79) u84 84),Z87,Z87⟩,⟨Z1369,(R Z6794 u24 24),Z1369,Z1369⟩,⟨(R u49 Z2496 49),(R Z7781 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩,⟨⟨(R u65 Z446 65),(R Z5383 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1742,(R Z7003 u40 40),Z1742,Z1742⟩,(R u49 Z2694 49),Z3794⟩,⟨⟨(R u78 Z715 78),Z5763,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1964 u40 40),(R (R (R Z7333 u16 16) u24 24) u92 92),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2876,(R Z4222 u79 79)⟩,⟨⟨Z1132,Z6418,Z1132,Z1132⟩,⟨(R u43 Z2214 43),(R Z7552 u40 40),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3207,Z4616⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z5254 u79 79),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u29 Z1473 29),(R (R Z6828 u24 24) u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2519 113),(R Z7804 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3585⟩,⟨⟨Z500,(R Z5465 u22 22),Z500,Z500⟩,⟨Z1782,(R (R Z7067 u16 16) u64 64),Z1782,Z1782⟩,(R Z2759 u22 22),Z3830⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5809,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1994,(R Z7366 u16 16),Z1994,Z1994⟩,(R u113 Z2937 113),(R Z4280 u84 84)⟩,⟨⟨(R u87 Z1178 87),Z6518,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u45 Z2301 45),(R Z7612 u40 40),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u127 (R u124 Z3296 124) 127),(R Z4928 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4993,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1200 87),Z6674,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 Z2335 45),(R (R Z7673 u24 24) u40 40),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3372⟩,⟨⟨(R u65 Z239 65),(R Z5298 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1575 29),(R Z6863 u40 40),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2556 113),Z3660⟩,⟨⟨Z579,(R Z5501 u22 22),Z579,Z579⟩,⟨Z1870,(R (R Z7182 u16 16) u40 40),Z1870,Z1870⟩,(R (R Z2812 u23 23) u63 63),(R Z4058 u84 84)⟩,⟨⟨Z960,Z6050,Z960,Z960⟩,⟨Z2081,(R Z7429 u24 24),Z2081,Z2081⟩,Z2989,Z4474⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5030,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1350 90),(R Z6770 u16 16),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7737 u92 92),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3436⟩,⟨⟨(R u87 Z342 87),(R Z5354 u84 84),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1666,(R (R Z6926 u16 16) u40 40),Z1666,Z1666⟩,Z2651,Z3741⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5689,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u109 Z1918 109),(R (R Z7319 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2861 u40 40) u64 64),Z4114⟩,⟨⟨(R Z1012 u24 24),Z6298,(R Z1012 u24 24),(R Z1012 u24 24)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7500 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u127 (R u109 Z3143 109) 127),Z4565⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5206 u79 79) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1408 u92 92) u123 123),Z6801,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u113 Z2506 113),(R Z7785 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5401 u84 84),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1756,(R Z7015 u64 64),Z1756,Z1756⟩,(R u113 Z2713 113),Z3810⟩,⟨⟨(R u78 Z721 78),Z5770,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1979,(R (R Z7338 u16 16) u24 24),Z1979,Z1979⟩,Z2880,(R Z4232 u79 79)⟩,⟨⟨Z1136,Z6438,Z1136,Z1136⟩,⟨(R u43 Z2225 43),(R Z7560 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 Z3239 127),Z4666⟩⟩,⟨⟨⟨Z182,(R Z5270 u79 79),Z182,Z182⟩,⟨(R u29 Z1489 29),(R Z6838 u64 64),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u49 Z2524 49),(R (R Z7822 u40 40) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5469 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u107 Z1818 107),(R (R Z7112 u24 24) u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2773,Z3843⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5830,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2018 u40 40),(R (R Z7383 u16 16) u40 40),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2963,(R Z4294 u84 84)⟩,⟨⟨(R u87 Z1182 87),Z6574,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z2314 109),(R Z7620 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3302 124),(R (R Z4937 u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5000,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z6725 u40 40),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2358 109),(R (R (R Z7677 u24 24) u40 40) u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3392⟩,⟨⟨(R u8 Z260 8),(R Z5305 u79 79),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u127 Z1605 127),(R Z6871 u40 40),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u49 Z2576 49),Z3680⟩,⟨⟨Z589,Z5665,Z589,Z589⟩,⟨Z1879,Z7261,Z1879,Z1879⟩,(R u127 Z2821 127),Z4076⟩,⟨⟨(R u87 Z981 87),(R Z6078 u40 40),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2089,(R Z7448 u92 92),Z2089,Z2089⟩,(R u124 (R (R Z3099 u108 108) u123 123) 124),Z4488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5045,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z6775 u16 16),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7754 u40 40) u92 92),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3463⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),(R Z5359 u84 84),(R (R (R u8 Z376 8) u24 24) u40 40),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨Z1675,(R Z6970 u64 64),Z1675,Z1675⟩,(R u124 Z2665 124),Z3760⟩,⟨⟨(R u78 Z699 78),Z5700,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u109 Z1931 109),(R Z7324 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z4194 u22 22) u79 79)⟩,⟨⟨(R u87 Z1072 87),Z6366,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2177,(R (R Z7511 u24 24) u64 64),Z2177,Z2177⟩,(R Z3179 u64 64),Z4574⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5214 u22 22) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1418,Z6813,Z1418,Z1418⟩,⟨(R u113 Z2510 113),Z7791,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3510⟩,⟨⟨(R u90 Z488 90),(R Z5444 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1771,(R (R Z7026 u40 40) u64 64),Z1771,Z1771⟩,(R u113 Z2720 113),Z3817⟩,⟨⟨(R Z747 u16 16),Z5777,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1985,(R Z7344 u16 16),Z1985,Z1985⟩,Z2885,(R Z4240 u79 79)⟩,⟨⟨Z1143,(R Z6458 u24 24),Z1143,Z1143⟩,⟨(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),Z7584,(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123),(R (R (R (R u107 Z2241 107) u108 108) u111 111) u123 123)⟩,(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4688⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z5275 u79 79),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1519,(R (R Z6842 u40 40) u92 92),Z1519,Z1519⟩,(R u49 Z2528 49),Z3618⟩,⟨⟨(R u43 Z521 43),(R Z5476 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u107 Z1830 107),Z7138,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2779,Z3861⟩,⟨⟨Z883,Z5858,Z883,Z883⟩,⟨Z2026,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2026,Z2026⟩,(R u124 Z2973 124),(R Z4322 u22 22)⟩,⟨⟨(R u87 Z1186 87),Z6590,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z2322 109),(R (R (R Z7646 u24 24) u40 40) u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317,(R Z4947 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23038 ok23038)
