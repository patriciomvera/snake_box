import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s20766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116011094310920) (lf 57349) (lf 57349)) (node (lf 2885984269) (lf 1098976176351641650) (lf 2885984269) (lf 2885984269)) (lf 974919) (lf 2089213)) (node (node (lf 110511187435657) (lf 122608164356138) (lf 110511187435657) (lf 110511187435657)) (node (lf 9002857885867424645268) (lf 1071960076816597034) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6241820701) (lf 3424599)) (node (node (lf 10403111059) (lf 846774595607740424) (lf 10403111059) (lf 10403111059)) (lf 117111478853765) (lf 15638241449) (lf 13423370312)) (node (node (lf 10478164980977407000588) (lf 1098981672567603212) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 121510062301325) (lf 16443416757) (lf 98966650126366))) (node (node (node (lf 1089541) (lf 950352989393338382) (lf 1089541) (lf 1089541)) (node (lf 130854635782310) (lf 9002758795676143108132) (lf 130854635782310) (lf 130854635782310)) (lf 1630359) (lf 3522835)) (node (node (lf 7453250302387237781643) (lf 1098994319501459506) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1531963) (lf 1071960077353467954) (lf 1531963) (lf 1531963)) (lf 1585320401457348696) (lf 3285391)) (node (node (lf 99516071190661) (lf 720657313635139596) (lf 99516071190661) (lf 99516071190661)) (lf 8486430125394151096454) (lf 893029) (lf 138551552344160)) (node (node (lf 8191210140627843104910) (lf 1062937482922655764) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 131405532717255) (lf 2007225) (lf 1376352))) (node (node (node (lf 11074117765) (lf 14966816928) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 7674674287159932289060) (lf 1482805) (lf 1482805)) (lf 761931) (lf 3490079)) (node (node (lf 87420906365067) (lf 129756533588076) (lf 87420906365067) (lf 87420906365067)) (node (lf 9224227824150620029082) (lf 936856487249707076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1876069) (lf 3506557)) (node (node (lf 10268893319) (lf 1044923083876270092) (lf 10268893319) (lf 10268893319)) (lf 8560226109437932765320) (lf 17114718439) (lf 900803493189877784)) (node (node (lf 10773348927598900822020) (lf 9002812830075578630164) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 5436448841) (lf 17114816747) (lf 112162668904506))) (node (node (node (lf 40133852209159) (lf 950373881590972452) (lf 40133852209159) (lf 40133852209159)) (node (lf 99517816152213) (lf 6789203551122010554406) (lf 99517816152213) (lf 99517816152213)) (lf 2056415) (lf 3178821)) (node (node (lf 114909770817679) (lf 846753704886501384) (lf 114909770817679) (lf 114909770817679)) (node (lf 140200551866527) (lf 9003074085033454960744) (lf 140200551866527) (lf 140200551866527)) (lf 16443547813) (lf 1597468)) (node (node (lf 7969714099905612644488) (lf 7674611223571009454092) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 59928820162629) (lf 16846315699) (lf 12080021532)) (node (node (lf 128104447402149) (lf 103365100175396) (lf 128104447402149) (lf 128104447402149)) (lf 1744981) (lf 16980484285) (lf 139651667968076)))) (node (node (node (node (lf 1204357) (lf 1062965519663857672) (lf 1204357) (lf 1204357)) (node (lf 892965) (lf 104466222415934) (lf 892965) (lf 892965)) (lf 1777875) (lf 3252619)) (node (node (lf 7379454313395251101828) (lf 1044951123436044330) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4228325415) (lf 8707908131370195288106) (lf 4228325415) (lf 4228325415)) (lf 14832804045) (lf 3440987)) (node (node (lf 1220629) (lf 7674674271766769500168) (lf 1220629) (lf 1220629)) (lf 8412634141899923931268) (lf 7181262891) (lf 14227767331)) (node (node (lf 1279072873654419468) (lf 8781695091172493295628) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 130305886822541) (lf 2023543) (lf 113260301500446))) (node (node (node (lf 4630585349) (lf 1004392886789505044) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 7231889378995314442276) (lf 1466419) (lf 1466419)) (lf 6510288981) (lf 3375385)) (node (node (lf 5167620109) (lf 950373882933149752) (lf 5167620109) (lf 5167620109)) (node (lf 105016045559987) (lf 8781713126461723738162) (lf 105016045559987) (lf 105016045559987)) (lf 1892581) (lf 3482023)) (node (node (lf 810731505810817156) (lf 6789068428839538032652) (lf 810731505810817156) (lf 810731505810817156)) (lf 44535120437257) (lf 8389501005) (lf 10604380190)) (node (node (lf 10805821592) (lf 6789140490831622602772) (lf 10805821592) (lf 10805821592)) (lf 8191291231262545068174) (lf 1108019664322756792) (lf 112161461108812))) (node (node (node (lf 13221798021) (lf 134154579869812) (lf 13221798021) (lf 13221798021)) (node (lf 29140480991253) (lf 936852087592583204) (lf 29140480991253) (lf 29140480991253)) (lf 1007699) (lf 3309861)) (node (node (lf 9731956871) (lf 134154580099188) (lf 9731956871) (lf 9731956871)) (node (lf 139100906021045) (lf 1044949475376562256) (lf 139100906021045) (lf 139100906021045)) (lf 7315693637) (lf 3408255)) (node (node (lf 1253401) (lf 6567779557548658819084) (lf 1253401) (lf 1253401)) (lf 1663051) (lf 909421) (lf 954855490180513816)) (node (node (lf 810740302977712260) (lf 9002839851673342902292) (lf 810740302977712260) (lf 810740302977712260)) (lf 114912858316945) (lf 2072701) (lf 138550948364346))) (node (node (node (lf 1188989885655097348) (lf 1062972118612672548) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 134702859493557) (lf 936852087726800934) (lf 134702859493557) (lf 134702859493557)) (lf 1728667) (lf 3342661)) (node (node (lf 114909770817673) (lf 7674512142180183867400) (lf 114909770817673) (lf 114909770817673)) (lf 614467) (lf 7449927719) (lf 138551552344092)) (node (node (lf 7969822190145161560200) (lf 6789203536828359393292) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 100344827885064449117683724) (lf 68727329300565) (lf 13422362652)) (node (node (lf 128104447385737) (lf 1098968479770247204) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400632852) (lf 9335178535360133824700) (lf 139651802185806)))) (node (node (node (node (lf 1204359) (lf 950352989259120652) (lf 1204359) (lf 1204359)) (node (lf 11476983951) (lf 129754989854828) (lf 11476983951) (lf 11476983951)) (lf 1777815) (lf 3350935)) (node (node (lf 9597722763) (lf 1099000916034355242) (lf 9597722763) (lf 9597722763)) (node (lf 1515577) (lf 7674674294856513683506) (lf 1515577) (lf 1515577)) (lf 778319) (lf 3408225)) (node (node (lf 46732801155093) (lf 1062952875280138248) (lf 46732801155093) (lf 46732801155093)) (lf 5302198343) (lf 15906726059) (lf 786467)) (node (node (lf 86441664369572064459407374) (lf 1044938477173276686) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 8707800064226900869260) (lf 2089207) (lf 139648580960286))) (node (node (node (lf 2483200005) (lf 122608164175892) (lf 2483200005) (lf 2483200005)) (node (lf 102816485367955) (lf 6789203550022498926628) (lf 102816485367955) (lf 102816485367955)) (lf 6510288921) (lf 3391773)) (node (node (lf 918813498284261508) (lf 1098994319904112696) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399583387) (lf 1071960077756121144) (lf 103916399583387) (lf 103916399583387)) (lf 1925351) (lf 3342709)) (node (node (lf 954862087049461892) (lf 9002677717688710758412) (lf 954862087049461892) (lf 954862087049461892)) (lf 99135164195684672269221896) (lf 138554371817700) (lf 13422952520)) (node (node (lf 303139) (lf 846767999343181844) (lf 303139) (lf 303139)) (lf 1712209) (lf 8389615723) (lf 113261777895476))) (node (node (node (lf 2617368583) (lf 1004396186398179364) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864357) (lf 8707745998485074772004) (lf 64325255864357) (lf 64325255864357)) (lf 104576584825608356753915930) (lf 3162419)) (node (node (lf 13892722831) (lf 1044951125986181200) (lf 13892722831) (lf 13892722831)) (node (lf 16912982196) (lf 1071984267280367720) (lf 16912982196) (lf 16912982196)) (lf 15906709733) (lf 3539327)) (node (node (lf 88520954929301) (lf 8707601870102859120652) (lf 88520954929301) (lf 88520954929301)) (lf 99740291179273090748661770) (lf 7315726417) (lf 109961363914776)) (node (node (lf 1026919682161262724) (lf 1071960075340202004) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 114912791199888) (lf 1711436585663037532) (lf 116561655005256))) (node (node (node (lf 92919001325703) (lf 950352991003951142) (lf 92919001325703) (lf 92919001325703)) (node (lf 134702859460773) (lf 8707664936990316838954) (lf 134702859460773) (lf 134702859460773)) (lf 9224371956932425629850) (lf 3457357)) (node (node (lf 936836693155233932) (lf 1062937482117349384) (lf 936836693155233932) (lf 936836693155233932)) (lf 1613893) (lf 16577781927) (lf 1597608)) (node (node (lf 3959676955) (lf 846777894411108364) (lf 3959676955) (lf 3959676955)) (lf 130306155323595) (lf 16980549875) (lf 786460)) (node (node (lf 1044936279962468488) (lf 828755800662409258) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8117540287063797563540) (lf 14093884496544365527102) (lf 16912449632)))) (node (node (node (node (lf 1597579) (lf 116011094343692) (lf 1597579) (lf 1597579)) (node (lf 16040419471) (lf 1071984265401319528) (lf 16040419471) (lf 16040419471)) (lf 1827015) (lf 3293449)) (node (node (lf 10403045515) (lf 122608164421682) (lf 10403045515) (lf 10403045515)) (node (lf 12416622761) (lf 882808893003563058) (lf 12416622761) (lf 12416622761)) (lf 2089183) (lf 3514795)) (node (node (lf 83418980840616371454885892) (lf 8707800026287440527368) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 13893181639) (lf 16846250155) (lf 16913031292)) (node (node (lf 105014166282383) (lf 765699907515662356) (lf 105014166282383) (lf 105014166282383)) (lf 61028197556239) (lf 2023669) (lf 13423149128))) (node (node (node (lf 10000343173) (lf 116009886548010) (lf 10000343173) (lf 10000343173)) (node (lf 1089973376486105250) (lf 8707664933691781955620) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 14564368537) (lf 3522845)) (node (node (lf 1171471) (lf 116011631607876) (lf 1171471) (lf 1171471)) (node (lf 102816351084699) (lf 8781713129760258621496) (lf 102816351084699) (lf 102816351084699)) (lf 1990851) (lf 3375485)) (node (node (lf 204823) (lf 801728703997820940) (lf 204823) (lf 204823)) (lf 114912455598217) (lf 138554371768524) (lf 1179744)) (node (node (lf 1351843) (lf 8707628896098669903892) (lf 1351843) (lf 1351843)) (lf 53331750412361) (lf 16980599027) (lf 139650057355316))) (node (node (node (lf 11208417415) (lf 1004403882979688484) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740197) (lf 9003074047650059616292) (lf 101716973740197) (lf 101716973740197)) (lf 2056413) (lf 3391803)) (node (node (lf 79724190736521) (lf 1099008065611399276) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823216705567) (lf 8707908152260916215888) (lf 69823216705567) (lf 69823216705567)) (lf 16443613413) (lf 10939990040)) (node (node (lf 101715094446217) (lf 6567806579146423091212) (lf 101715094446217) (lf 101715094446217)) (lf 15772278987) (lf 1657385143260479568) (lf 10201333784)) (node (node (lf 15503532199) (lf 9003074038853966594068) (lf 15503532199) (lf 15503532199)) (lf 1745107) (lf 16980549869) (lf 113263388508236))) (node (node (node (lf 110510650499205) (lf 1062965521677123622) (lf 110510650499205) (lf 110510650499205)) (node (lf 9002857885867424759972) (lf 882808892466692138) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8389402717) (lf 3391829)) (node (node (lf 82814444134824463330082835) (lf 7674593206973476683784) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97926681115943859833552900) (lf 15638257865) (lf 13087703092)) (node (node (lf 12550627475) (lf 936852085981970444) (lf 12550627475) (lf 12550627475)) (lf 130305886871693) (lf 16980549845) (lf 109957605818396)) (node (node (lf 1053944578863022218) (lf 1062942981286101034) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 729171) (lf 17114816751) (lf 918844281589432392))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 122608164077576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315218469) (lf 103366442352696) (lf 7315218469) (lf 7315218469)) (lf 581655) (lf 2081020)) (node (node (lf 110512261177481) (lf 950363986388828202) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228325427) (lf 1098981674580869162) (lf 4228325427) (lf 4228325427)) (lf 8389369933) (lf 3490135)) (node (node (lf 12013723795) (lf 7674647250169005228040) (lf 12013723795) (lf 12013723795)) (lf 125908377247941) (lf 128108474212521) (lf 13691543628)) (node (node (lf 1279072873654468628) (lf 8707745985290935238668) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 130306155323533) (lf 139104664461493) (lf 102265185058846))) (node (node (node (lf 872488965) (lf 116011094360078) (lf 872488965) (lf 872488965)) (node (lf 130853293572238) (lf 6567806592340562624548) (lf 130853293572238) (lf 130853293572238)) (lf 2023575) (lf 3178773)) (node (node (lf 1155085) (lf 1099000916571226162) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 1098981675117740082) (lf 34638576115755) (lf 34638576115755)) (lf 1585320401457348688) (lf 3375473)) (node (node (lf 117108257235077) (lf 6051198665889813790732) (lf 117108257235077) (lf 117108257235077)) (lf 1646665) (lf 8389501005) (lf 10201727000)) (node (node (lf 8191210140627843072142) (lf 1098966279941685268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 131405532717199) (lf 1908953) (lf 16912810108))) (node (node (node (lf 13221601413) (lf 127557510103144) (lf 13221601413) (lf 13221601413)) (node (lf 31339638579237) (lf 8707691955289546227748) (lf 31339638579237) (lf 31339638579237)) (lf 1007709) (lf 3522847)) (node (node (lf 9731956875) (lf 129757338894444) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150619963546) (lf 1044942878306795588) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7852597349) (lf 3539325)) (node (node (lf 10671546515) (lf 1062937482385784844) (lf 10671546515) (lf 10671546515)) (lf 8560262138234951729288) (lf 17114718415) (lf 86871619387416)) (node (node (lf 99517145063557) (lf 846777894947979284) (lf 99517145063557) (lf 99517145063557)) (lf 6510223437) (lf 17114816699) (lf 113262180548666))) (node (node (node (lf 1188963496369373188) (lf 1004417077119418404) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 134702322573477) (lf 846774597621006374) (lf 134702322573477) (lf 134702322573477)) (lf 1826971) (lf 3195205)) (node (node (lf 88520417976457) (lf 7674476113383164837896) (lf 88520417976457) (lf 88520417976457)) (node (lf 17114325151) (lf 9003083094431732973676) (lf 17114325151) (lf 17114325151)) (lf 15369543845) (lf 116559171977244)) (node (node (lf 7969822190145161576596) (lf 8560054939110678544396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 44535388872717) (lf 9224480056519836713138) (lf 954862082686615580)) (node (node (lf 128104447402121) (lf 936838893184614436) (lf 128104447402121) (lf 128104447402121)) (lf 64327135043605) (lf 16980353213) (lf 116562057658446)))) (node (node (node (node (lf 1335429) (lf 950349690724188172) (lf 1335429) (lf 1335429)) (node (lf 892941) (lf 107764757299268) (lf 892941) (lf 892941)) (lf 1827033) (lf 3285391)) (node (node (lf 1006739467) (lf 1062965521945559082) (lf 1006739467) (lf 1006739467)) (node (lf 7986470969) (lf 9003074050948594499626) (lf 7986470969) (lf 7986470969)) (lf 16980353237) (lf 3490139)) (node (node (lf 29139004465171) (lf 882808890184990728) (lf 29139004465171) (lf 29139004465171)) (lf 8412670170696942895236) (lf 16040960235) (lf 14228414548)) (node (node (lf 1302559) (lf 9003056020057410568204) (lf 1302559) (lf 1302559)) (lf 130306960629901) (lf 1040503) (lf 116558836432926))) (node (node (node (lf 1409392645) (lf 950352989795991572) (lf 1409392645) (lf 1409392645)) (node (lf 3959857203) (lf 7674611236765148987428) (lf 3959857203) (lf 3959857203)) (lf 5973385289) (lf 3408153)) (node (node (lf 112709673787531) (lf 1004417078461595704) (lf 112709673787531) (lf 112709673787531)) (node (lf 105016045559979) (lf 9003074055346641010738) (lf 105016045559979) (lf 105016045559979)) (lf 1925349) (lf 3506545)) (node (node (lf 954846693886673028) (lf 846758103201513484) (lf 954846693886673028) (lf 954846693886673028)) (lf 57729259970569) (lf 139104127639757) (lf 1376400)) (node (node (lf 10805821584) (lf 846766899831537684) (lf 10805821584) (lf 10805821584)) (lf 8781650092566125297806) (lf 2056315) (lf 102266661453876))) (node (node (node (lf 7231862348606289805445) (lf 134155385176180) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 64324987412517) (lf 1044938478649671716) (lf 64324987412517) (lf 64324987412517)) (lf 1007691) (lf 3162407)) (node (node (lf 113809185431687) (lf 134155385405556) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685099188) (lf 1062963873886077008) (lf 12685099188) (lf 12685099188)) (lf 7852564549) (lf 3441023)) (node (node (lf 31337759285257) (lf 6789140486433576091660) (lf 31337759285257) (lf 31337759285257)) (lf 5302231115) (lf 7449944145) (lf 98966247473176)) (node (node (lf 1026919682362613922) (lf 882808890990297108) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 114912858284177) (lf 1711436586065756268) (lf 139650460008506))) (node (node (node (lf 84122371432583) (lf 1071972720797663268) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716973625493) (lf 1062952877293404198) (lf 101716973625493) (lf 101716973625493)) (lf 2056395) (lf 3424585)) (node (node (lf 720655664502898824) (lf 8707529810309797806088) (lf 720655664502898824) (lf 720655664502898824)) (lf 1614019) (lf 16040927463) (lf 10940039198)) (node (node (lf 1269787) (lf 8560090967907697573900) (lf 1269787) (lf 1269787)) (lf 100344827939109294114947084) (lf 68727329169461) (lf 13690830876)) (node (node (lf 828755251310133384) (lf 765703206855852070) (lf 828755251310133384) (lf 828755251310133384)) (lf 119311307415701) (lf 2089087) (lf 14227865684)))) (node (node (node (node (lf 1597575) (lf 1004396184787566604) (lf 1597575) (lf 1597575)) (node (lf 16040419495) (lf 130854501482606) (lf 16040419495) (lf 16040419495)) (lf 1728711) (lf 3514795)) (node (node (lf 10403029131) (lf 950360688390766642) (lf 10403029131) (lf 10403029131)) (node (lf 3825639449) (lf 8707691962986127622194) (lf 3825639449) (lf 3825639449)) (lf 1040479) (lf 3440993)) (node (node (lf 29139004465157) (lf 1071960074534895624) (lf 29139004465157) (lf 29139004465157)) (lf 6912811079) (lf 16846282987) (lf 1335392)) (node (node (lf 88521357615255) (lf 1062952875682791438) (lf 88521357615255) (lf 88521357615255)) (lf 8707854109071898132620) (lf 2023655) (lf 9371900839435329765406))) (node (node (node (lf 4630683653) (lf 1062965520469164052) (lf 4630683653) (lf 4630683653)) (node (lf 133603213615283) (lf 846774597486788644) (lf 133603213615283) (lf 133603213615283)) (lf 5973286937) (lf 3440925)) (node (node (lf 112159850864778) (lf 1099000916973879352) (lf 112159850864778) (lf 112159850864778)) (node (lf 138001394393259) (lf 1098981675520393272) (lf 138001394393259) (lf 138001394393259)) (lf 1990887) (lf 3449251)) (node (node (lf 954862087250813060) (lf 738678309214519308) (lf 954862087250813060) (lf 954862087250813060)) (lf 99135754527527676485877768) (lf 130307833233612) (lf 13691387980)) (node (node (lf 319523) (lf 8707610881700160389140) (lf 319523) (lf 319523)) (lf 44535523156041) (lf 8389615675) (lf 116560312827956))) (node (node (node (lf 9597689991) (lf 950357388916310052) (lf 9597689991) (lf 9597689991)) (node (lf 64325255864341) (lf 8560226089090658467876) (lf 64325255864341) (lf 64325255864341)) (lf 1827037) (lf 3424567)) (node (node (lf 10671480971) (lf 1062965524495695952) (lf 10671480971) (lf 10671480971)) (node (lf 1564735) (lf 1071986466303623276) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 1335440)) (node (node (lf 88520954929289) (lf 9002749775282748817420) (lf 88520954929289) (lf 88520954929289)) (lf 13893214411) (lf 893033) (lf 112160387203096)) (node (node (lf 1368103) (lf 1098981673104474132) (lf 1368103) (lf 1368103)) (lf 114912791167120) (lf 16980599021) (lf 13422559304))) (node (node (node (lf 110511187370119) (lf 950360687585460262) (lf 110511187370119) (lf 110511187370119)) (node (lf 134702859460757) (lf 9002812842170206535722) (lf 134702859460757) (lf 134702859460757)) (lf 1810525) (lf 3359055)) (node (node (lf 936836693155233928) (lf 6567779555349635563528) (lf 936836693155233928) (lf 936836693155233928)) (lf 46734412161093) (lf 15503777959) (lf 12080021539)) (node (node (lf 10671579283) (lf 8707691942095406694412) (lf 10671579283) (lf 10671579283)) (lf 114912724082829) (lf 16443662549) (lf 16912449564)) (node (node (lf 1044936279962452104) (lf 103365502828586) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 9003002018649834406036) (lf 14093884494345342271550) (lf 17046683744)))) (node (node (node (node (lf 1335443) (lf 122608164110348) (lf 1335443) (lf 1335443)) (node (lf 16040583335) (lf 1071986464424575084) (lf 16040583335) (lf 16040583335)) (lf 2023647) (lf 3326217)) (node (node (lf 11476787339) (lf 950363986925699122) (lf 11476787339) (lf 11476787339)) (node (lf 12416622745) (lf 936852088532107314) (lf 12416622745) (lf 12416622745)) (lf 1826975) (lf 3539297)) (node (node (lf 99516071190675) (lf 8781587002582412951560) (lf 99516071190675) (lf 99516071190675)) (lf 13490512007) (lf 15772246187) (lf 17046986878)) (node (node (lf 105014032031887) (lf 801728704534691860) (lf 105014032031887) (lf 105014032031887)) (lf 100949364644900102929465414) (lf 2023657) (lf 13691584588))) (node (node (node (lf 11074084997) (lf 116010423418930) (lf 11074084997) (lf 11074084997)) (node (lf 1089970077883973778) (lf 8781451909986754379812) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1777865) (lf 3359007)) (node (node (lf 43432789794827) (lf 116012436914256) (lf 43432789794827) (lf 43432789794827)) (node (lf 138001260109995) (lf 9003074058645175894072) (lf 138001260109995) (lf 138001260109995)) (lf 1990819) (lf 3391869)) (node (node (lf 253975) (lf 828750301762093068) (lf 253975) (lf 253975)) (lf 128106595131529) (lf 1957999) (lf 16912613500)) (node (node (lf 1368227) (lf 6789203541226405904404) (lf 1368227) (lf 1368227)) (lf 5436465225) (lf 16980599019) (lf 7822338320538517733428))) (node (node (node (lf 13356032135) (lf 116011094540324) (lf 13356032135) (lf 13356032135)) (node (lf 101716973740181) (lf 9003083054849314373668) (lf 101716973740181) (lf 101716973740181)) (lf 1810587) (lf 3506491)) (node (node (lf 88520417992845) (lf 1099008066416705644) (lf 88520417992845) (lf 88520417992845)) (node (lf 8523341855) (lf 8781695128555888640080) (lf 8523341855) (lf 8523341855)) (lf 15906676933) (lf 10201096216)) (node (node (lf 101715631349897) (lf 6789167508031340363788) (lf 101715631349897) (lf 101715631349897)) (lf 13893197963) (lf 7852679219) (lf 138548666662936)) (node (node (lf 1035920284480454790) (lf 765702107344224292) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1728707) (lf 16980549853) (lf 116561923440716))) (node (node (node (lf 92919001325701) (lf 950357389318963242) (lf 92919001325701) (lf 92919001325701)) (node (lf 9002857885867424759956) (lf 936852087995236394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510321693) (lf 3424597)) (node (node (lf 10134659219) (lf 846770197561163784) (lf 10134659219) (lf 10134659219)) (lf 117111747322053) (lf 15638257833) (lf 12483584058)) (node (node (lf 12550627467) (lf 1044938477039058956) (lf 12550627467) (lf 12550627467)) (lf 130306155323589) (lf 16980549813) (lf 113256140750876)) (node (node (lf 352293) (lf 1098971778305130538) (lf 352293) (lf 352293)) (lf 729159) (lf 17114816703) (lf 927851480844189768))))) (node (node (node (node (node (lf 1106053) (lf 950373879711924232) (lf 1106053) (lf 1106053)) (node (lf 7315218445) (lf 1062950677867495480) (lf 7315218445) (lf 7315218445)) (lf 974871) (lf 3162371)) (node (node (lf 110512261243017) (lf 950367284923760682) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825623079) (lf 8707746001783609655338) (lf 3825623079) (lf 3825623079)) (lf 6241755165) (lf 3359067)) (node (node (lf 12013756563) (lf 8707664918298619166728) (lf 12013756563) (lf 12013756563)) (lf 117111747289221) (lf 15638012073) (lf 13691805772)) (node (node (lf 1279072873654468620) (lf 8707800028486463782924) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 130306960629957) (lf 139104664330421) (lf 109961766567966))) (node (node (node (lf 1409359877) (lf 116009215361044) (lf 1409359877) (lf 1409359877)) (node (lf 130854635782286) (lf 6789167521225479897124) (lf 130854635782286) (lf 130854635782286)) (lf 9076798002143725928598) (lf 3293461)) (node (node (lf 1946263563) (lf 116011094704184) (lf 1946263563) (lf 1946263563)) (node (lf 11585104751532957909018) (lf 8707746006181656166450) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1585320401457315920) (lf 3408241)) (node (node (lf 117110136316053) (lf 6272559594774731063308) (lf 117110136316053) (lf 117110136316053)) (lf 40136939708425) (lf 1024109) (lf 1179676)) (node (node (lf 8191210140077751713934) (lf 6272631656766815633428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 131405532684431) (lf 1908921) (lf 17047027838))) (node (node (node (lf 11074183301) (lf 129756533358700) (lf 11074183301) (lf 11074183301)) (node (lf 31339638579221) (lf 9002839860469435924516) (lf 31339638579221) (lf 31339638579221)) (lf 761883) (lf 3178789)) (node (node (lf 113809185431691) (lf 130856045215854) (lf 113809185431691) (lf 113809185431691)) (node (lf 9224218816401005428890) (lf 1062957276816310340) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7047258181) (lf 3359103)) (node (node (lf 10671546503) (lf 1098966279404814348) (lf 10671546503) (lf 10671546503)) (lf 8560262142083443769480) (lf 1144045712696983758) (lf 11275534360)) (node (node (lf 125906229469349) (lf 8707691946493453205524) (lf 125906229469349) (lf 125906229469349)) (lf 6510223433) (lf 16846315707) (lf 116560715481146))) (node (node (node (lf 1188989884648439812) (lf 1044951123033391140) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 103916265447589) (lf 8707664934791293583398) (lf 103916265447589) (lf 103916265447589)) (lf 1728715) (lf 3260741)) (node (node (lf 114908697043081) (lf 8707493781512778776584) (lf 114908697043081) (lf 114908697043081)) (lf 139650796044446) (lf 9003074085041038983332) (lf 116561319460892)) (node (node (lf 7969822186296669536392) (lf 8707628891700623392780) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 59928551661581) (lf 2007157) (lf 12482723868)) (node (node (lf 101716168319113) (lf 1044925284241702948) (lf 101716168319113) (lf 101716168319113)) (lf 102762974726248130400632900) (lf 139104664527037) (lf 13825212494)))) (node (node (node (node (lf 1597573) (lf 1004392886252634124) (lf 1597573) (lf 1597573)) (node (lf 7315169293) (lf 114361827065936) (lf 7315169293) (lf 7315169293)) (lf 1777863) (lf 3293443)) (node (node (lf 2885804043) (lf 1062972119015325738) (lf 2885804043) (lf 2885804043)) (node (lf 4228276263) (lf 846777896961245234) (lf 4228276263) (lf 4228276263)) (lf 16980353229) (lf 3318163)) (node (node (lf 29139004497941) (lf 936852085713534984) (lf 29139004497941) (lf 29139004497941)) (lf 8412670172895966150788) (lf 16846266603) (lf 14227767363)) (node (node (lf 10551960965571011592206) (lf 9003074034455920082956) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 8707854109071898132676) (lf 974951) (lf 10603986974))) (node (node (node (lf 2483134469) (lf 950360686377500692) (lf 2483134469) (lf 2483134469)) (node (lf 7718002739) (lf 8707628904894762926116) (lf 7718002739) (lf 7718002739)) (lf 5973385241) (lf 3424537)) (node (node (lf 112709673787525) (lf 1062965522885083192) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916399648939) (lf 936852088934760504) (lf 103916399648939) (lf 103916399648939)) (lf 1990885) (lf 3277173)) (node (node (lf 954862087250813074) (lf 8559955859918876213260) (lf 954862087250813074) (lf 954862087250813074)) (lf 57729796874249) (lf 139104127590605) (lf 12080775220)) (node (node (lf 88521290481808) (lf 8707601874500905631764) (lf 88521290481808) (lf 88521290481808)) (lf 8781650092566125265038) (lf 8523849851) (lf 109963242962996))) (node (node (node (lf 1006706695) (lf 950350791846445092) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 1062952877159186468) (lf 64324987412501) (lf 64324987412501)) (lf 614427) (lf 3211559)) (node (node (lf 10671497359) (lf 950373883335802942) (lf 10671497359) (lf 10671497359)) (node (lf 138551150198964) (lf 1071971073140834384) (lf 138551150198964) (lf 138551150198964)) (lf 7852564517) (lf 3473791)) (node (node (lf 10330573011789929414664) (lf 846766899294666764) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7181295691) (lf 909417) (lf 7379508360984463310872)) (node (node (lf 1026913085091496068) (lf 1044938477575929876) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 114912724066449) (lf 1711436586065756252) (lf 112163608428616))) (node (node (node (lf 92918464454791) (lf 1098994318561935396) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702591025317) (lf 1071960076548161574) (lf 134702591025317) (lf 134702591025317)) (lf 1663131) (lf 3244363)) (node (node (lf 7674566190327676371080) (lf 765699906710355976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1630403) (lf 15638257831) (lf 13087522846)) (node (node (lf 2080612379) (lf 8707664920497642422284) (lf 2080612379) (lf 2080612379)) (lf 100344827939109294114897932) (lf 13724904574675183108148) (lf 13825064988)) (node (node (lf 1044936279962468516) (lf 1062940782262845478) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 134704470204565) (lf 14093884496544902529118) (lf 138552693194836)))) (node (node (node (node (lf 1204363) (lf 950357387305697292) (lf 1204363) (lf 1204363)) (node (lf 12819193999) (lf 1062957274937262148) (lf 12819193999) (lf 12819193999)) (lf 2023635) (lf 3178761)) (node (node (lf 11476770955) (lf 1004403883919212594) (lf 11476770955) (lf 11476770955)) (node (lf 171527639564312) (lf 9002839868166017318962) (lf 171527639564312) (lf 171527639564312)) (lf 778271) (lf 3473761)) (node (node (lf 46732801187861) (lf 7674701293364533772296) (lf 46732801187861) (lf 46732801187861)) (lf 6912860231) (lf 16040943819) (lf 1597536)) (node (node (lf 88521357615247) (lf 738678309751390228) (lf 88521357615247) (lf 88521357615247)) (lf 8707854107422429315212) (lf 17114783987) (lf 12080971828))) (node (node (node (lf 4630814725) (lf 116009483894820) (lf 4630814725) (lf 4630814725)) (node (lf 133602810945683) (lf 7231925407792333471780) (lf 133602810945683) (lf 133602810945683)) (lf 14564368585) (lf 3473693)) (node (node (lf 112159649513604) (lf 116011228954686) (lf 112159649513604) (lf 112159649513604)) (node (lf 105015911211163) (lf 9002893914660080746552) (lf 105015911211163) (lf 105015911211163)) (lf 1990891) (lf 3187075)) (node (node (lf 1237015) (lf 747685508469276684) (lf 1237015) (lf 1237015)) (lf 128106595147913) (lf 138554371817676) (lf 13825605710)) (node (node (lf 352291) (lf 6789167512429386874900) (lf 352291) (lf 352291)) (lf 53331750412365) (lf 8523833403) (lf 12080382004))) (node (node (node (lf 11208302727) (lf 1004400584444756004) (lf 11208302727) (lf 11208302727)) (node (lf 64324987297813) (lf 8707800041680603316260) (lf 64324987297813) (lf 64324987297813)) (lf 1810643) (lf 3506487)) (node (node (lf 10671480967) (lf 1062972121565462608) (lf 10671480967) (lf 10671480967)) (node (lf 4228341791) (lf 1099008064067895404) (lf 4228341791) (lf 4228341791)) (lf 15638241477) (lf 1597584)) (node (node (lf 88520954912905) (lf 6272640659568023879692) (lf 88520954912905) (lf 88520954912905)) (lf 15772262603) (lf 893009) (lf 113259898847256)) (node (node (lf 1324114368157466630) (lf 8707745989688981749780) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 696403) (lf 16980598973) (lf 138551887888456))) (node (node (node (lf 84122371432581) (lf 116011094556710) (lf 84122371432581) (lf 84122371432581)) (node (lf 134702322458773) (lf 846777896424374314) (lf 134702322458773) (lf 134702322458773)) (lf 6510321749) (lf 3457359)) (node (node (lf 936836693155217544) (lf 846766899026231304) (lf 936836693155217544) (lf 936836693155217544)) (lf 97926681079912863791333380) (lf 9076870068535266164902) (lf 12080930868)) (node (node (lf 10671579275) (lf 9002839847275296391180) (lf 10671579275) (lf 10671579275)) (lf 130305886871749) (lf 16443662517) (lf 17046683676)) (node (node (lf 12550758539) (lf 882798996190953514) (lf 12550758539) (lf 12550758539)) (lf 9002984002601856041108) (lf 115457101795695841518534718) (lf 139654889193596)))) (node (node (node (node (lf 1597587) (lf 1044951121422778380) (lf 1597587) (lf 1597587)) (node (lf 16040386703) (lf 1099008062188847212) (lf 16040386703) (lf 16040386703)) (lf 1826967) (lf 3293455)) (node (node (lf 11476885643) (lf 1062965522482430002) (lf 11476885643) (lf 11476885643)) (node (lf 12416524441) (lf 1044938479589195826) (lf 12416524441) (lf 12416524441)) (lf 12986944728738600517712) (lf 3228003)) (node (node (lf 117108257235091) (lf 9002947931467330224136) (lf 117108257235091) (lf 117108257235091)) (lf 13893165191) (lf 9224444023324234301610) (lf 17047249022)) (node (node (lf 8191075032088930599054) (lf 828750302298963988) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 100949364644900102929465358) (lf 2023609) (lf 13825802318))) (node (node (node (lf 13221568645) (lf 122607895838776) (lf 13221568645) (lf 13221568645)) (node (lf 8929061900174174208146) (lf 9002812838871671652388) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14564270233) (lf 3408159)) (node (node (lf 43432789794823) (lf 122609506680912) (lf 43432789794823) (lf 43432789794823)) (node (lf 7010609527555859234970) (lf 936853188714823742) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1597603) (lf 3416479)) (node (node (lf 10268893331) (lf 103364831576076) (lf 10268893331) (lf 10268893331)) (lf 8560262142083443769540) (lf 8523735119) (lf 17046831230)) (node (node (lf 1400995) (lf 846774596413046804) (lf 1400995) (lf 1400995)) (lf 6510223439) (lf 16980598971) (lf 9298113875234985246772))) (node (node (node (lf 7305658333200028598407) (lf 122608164306980) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915996995749) (lf 846770199574429734) (lf 103915996995749) (lf 103915996995749)) (lf 1827027) (lf 3350935)) (node (node (lf 114908697059469) (lf 720652915320127496) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325087) (lf 8781713142954398154832) (lf 12819325087) (lf 12819325087)) (lf 15906676901) (lf 13087473688)) (node (node (lf 119307817394313) (lf 846770197829599244) (lf 119307817394313) (lf 119307817394313)) (lf 8634004080183119200394) (lf 16443662515) (lf 139648178307096)) (node (node (lf 101716168335525) (lf 801730904363253796) (lf 101716168335525) (lf 101716168335525)) (lf 1990867) (lf 16980549821) (lf 13690994764))) (node (node (node (lf 110511187370117) (lf 950360687853895722) (lf 110511187370117) (lf 110511187370117)) (node (lf 9002839869819446395028) (lf 1044938479052324906) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6241820749) (lf 3490133)) (node (node (lf 10403094675) (lf 7674611221371986198536) (lf 10403094675) (lf 10403094675)) (lf 112713432342661) (lf 128108608430249) (lf 13087752250)) (node (node (lf 837756402512576650) (lf 1062952875548573708) (lf 837756402512576650) (lf 837756402512576650)) (lf 114912724033677) (lf 16443547861) (lf 1135023662652096540)) (node (node (lf 352269) (lf 103366039699506) (lf 352269) (lf 352269)) (lf 974937) (lf 17114783983) (lf 927853679867445324))))) (node (node (node (node (node (lf 1138821) (lf 1004417075240370184) (lf 1138821) (lf 1138821)) (node (lf 303117) (lf 1098979474886524984) (lf 303117) (lf 303117)) (lf 103367511432038938879508502) (lf 3187075)) (node (node (lf 6198790635083801870468) (lf 950373881993625642) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7986421811) (lf 8707800044979138199594) (lf 7986421811) (lf 7986421811)) (lf 8389369885) (lf 3391835)) (node (node (lf 7748434236364146507923) (lf 846777894142672904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7822338331541218279556) (lf 1049465172316979368) (lf 13826023502)) (node (node (lf 10478164980977407000588) (lf 8707908114877520871436) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 121509793800333) (lf 9298262528114529304756) (lf 112160789856286))) (node (node (node (lf 2483101701) (lf 950349691261059092) (lf 2483101701) (lf 2483101701)) (node (lf 130854635749518) (lf 846770199440212004) (lf 130854635749518) (lf 130854635749518)) (lf 1777753) (lf 3326229)) (node (node (lf 42333143932939) (lf 950363987328352312) (lf 42333143932939) (lf 42333143932939)) (node (lf 11585104751532957843482) (lf 8707908135768241799218) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 106994141370981130044981282) (lf 3457393)) (node (node (lf 117110136283269) (lf 6567707499954620760076) (lf 117110136283269) (lf 117110136283269)) (lf 57729796874309) (lf 893005) (lf 9664462876)) (node (node (lf 88521357598865) (lf 6567779561946705330196) (lf 88521357598865) (lf 88521357598865)) (lf 8781650092566125297862) (lf 1777849) (lf 954873083440300104))) (node (node (node (lf 13221666949) (lf 129757338665068) (lf 13221666949) (lf 13221666949)) (node (lf 64325255864371) (lf 882808892064038948) (lf 64325255864371) (lf 64325255864371)) (lf 680011) (lf 3260709)) (node (node (lf 87420906365063) (lf 130856850522222) (lf 87420906365063) (lf 87420906365063)) (node (lf 9224227823600260169882) (lf 1071964476071067716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7852630117) (lf 3383707)) (node (node (lf 711652314142883974) (lf 6272631652368769122316) (lf 711652314142883974) (lf 711652314142883974)) (lf 8560262142083443753096) (lf 7449976937) (lf 900812294651969560)) (node (node (lf 125906229436549) (lf 8781478922788425629716) (lf 125906229436549) (lf 125906229436549)) (lf 114912858317001) (lf 16846250171) (lf 12483035194))) (node (node (node (lf 1188989885655097350) (lf 1062965521542905892) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 103916265447573) (lf 9002839861568947552294) (lf 103916265447573) (lf 103916265447573)) (lf 2056403) (lf 3293509)) (node (node (lf 114909770817677) (lf 846758102933078024) (lf 114909770817677) (lf 114909770817677)) (lf 565315) (lf 7047274535) (lf 13087014940)) (node (node (lf 7969822190145161576584) (lf 9002776796880513089548) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100344827939109294114947140) (lf 68727329415253) (lf 954865381221548060)) (node (node (lf 128105521160357) (lf 1062939682751217700) (lf 128105521160357) (lf 128105521160357)) (lf 102762089264516544363790356) (lf 139104127525053) (lf 138552290541646)))) (node (node (node (node (lf 1138823) (lf 950350790235832332) (lf 1138823) (lf 1138823)) (node (lf 12819194023) (lf 127555966599272) (lf 12819194023) (lf 12819194023)) (lf 2023641) (lf 3318163)) (node (node (lf 5033517067) (lf 1098994318964588586) (lf 5033517067) (lf 5033517067)) (node (lf 11437512784544167936022) (lf 7231952437086679138354) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 794719) (lf 3375457)) (node (node (lf 46731190542357) (lf 1044938476770623496) (lf 46731190542357) (lf 46731190542357)) (lf 1630279) (lf 15906726091) (lf 14228676692)) (node (node (lf 10551960982613777399830) (lf 6567779558648170446862) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 8117504253868195217548) (lf 2023667) (lf 138549069316126))) (node (node (node (lf 4630618117) (lf 116011094409236) (lf 4630618117) (lf 4630618117)) (node (lf 92487031319405306755432466) (lf 9002776810074652622884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 6510288969) (lf 3375389)) (node (node (lf 79174300680324) (lf 1062972119954849848) (lf 79174300680324) (lf 79174300680324)) (node (lf 103916399648923) (lf 1062952878501363768) (lf 103916399648923) (lf 103916399648923)) (lf 1876163) (lf 3309941)) (node (node (lf 7822230218758660702340) (lf 8707529812508821061644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99135754527527676485877828) (lf 1135037413930598604) (lf 12483428410)) (node (node (lf 10805772432) (lf 9002749779680795328532) (lf 10805772432) (lf 10805772432)) (lf 8781650092016033906830) (lf 8389615731) (lf 112162266251316))) (node (node (node (lf 2617319431) (lf 950352990869733412) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 1098981674178215972) (lf 31339638464533) (lf 31339638464533)) (lf 1007643) (lf 3309863)) (node (node (lf 113810124972175) (lf 1062965523690389572) (lf 113810124972175) (lf 113810124972175)) (node (lf 16912982202) (lf 1062977068025610344) (lf 16912982202) (lf 16912982202)) (lf 6778560549) (lf 3506559)) (node (node (lf 10330573028832560988180) (lf 7674584201973245181964) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 5302214667) (lf 909393) (lf 102264782405656)) (node (node (lf 8412526037914533249156) (lf 1062952876085444628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912791199944) (lf 1711436586065690716) (lf 113263120072776))) (node (node (node (lf 110510650499207) (lf 1099000915631702052) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915996881045) (lf 9003074048749571244070) (lf 103915996881045) (lf 103915996881045)) (lf 2056347) (lf 3391821)) (node (node (lf 936828446616682632) (lf 103364831543304) (lf 936828446616682632) (lf 936828446616682632)) (lf 1663171) (lf 16040911015) (lf 1376419)) (node (node (lf 3959660571) (lf 9002812825677532119052) (lf 3959660571) (lf 3959660571)) (lf 114912724082885) (lf 112434676543674628493180980) (lf 14227767324)) (node (node (lf 1044928033423917192) (lf 801734202898137130) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9003002018649834406084) (lf 14093884496544902398014) (lf 139652204838996)))) (node (node (node (node (lf 1335435) (lf 950360685840629772) (lf 1335435) (lf 1335435)) (node (lf 16040583339) (lf 1062977066146562152) (lf 16040583339) (lf 16040583339)) (lf 1728663) (lf 3260681)) (node (node (lf 13624254603) (lf 116011094655026) (lf 13624254603) (lf 13624254603)) (node (lf 101716973658265) (lf 855787295239290930) (lf 101716973658265) (lf 101716973658265)) (lf 1827023) (lf 3490145)) (node (node (lf 83418980840614172431630340) (lf 7674728314962298044424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 5302181895) (lf 16040943787) (lf 16912769148)) (node (node (lf 105014166282395) (lf 747685509006147604) (lf 105014166282395) (lf 105014166282395)) (lf 8707854109071898083468) (lf 17114783975) (lf 12483625018))) (node (node (node (lf 9463472261) (lf 122606553661476) (lf 9463472261) (lf 9463472261)) (node (lf 837768498751226002) (lf 7674647265562168016932) (lf 837768498751226002) (lf 837768498751226002)) (lf 1777877) (lf 3490077)) (node (node (lf 112159850864772) (lf 122608298721342) (lf 112159850864772) (lf 112159850864772)) (node (lf 138001528610987) (lf 8707908139066776682552) (lf 138001528610987) (lf 138001528610987)) (lf 1925283) (lf 3219847)) (node (node (lf 2080579607) (lf 765699906978791436) (lf 2080579607) (lf 2080579607)) (lf 128107132035269) (lf 1135037413930598604) (lf 14228258900)) (node (node (lf 417827) (lf 846770198366470164) (lf 417827) (lf 417827)) (lf 5436465229) (lf 17114833147) (lf 138550545711156))) (node (node (node (lf 13355786375) (lf 950360687451242532) (lf 13355786375) (lf 13355786375)) (node (lf 103916265447603) (lf 9002947946860493013028) (lf 103916265447603) (lf 103916265447603)) (lf 1810635) (lf 3277113)) (node (node (lf 13892837519) (lf 1062977069569114216) (lf 13892837519) (lf 13892837519)) (node (lf 8523341883) (lf 9003074065242245660740) (lf 8523341883) (lf 8523341883)) (lf 15638241445) (lf 10200834072)) (node (node (lf 101715631349909) (lf 8707610877302113878028) (lf 101715631349909) (lf 101715631349909)) (lf 13758980235) (lf 860241) (lf 116558433779736)) (node (node (lf 11342766215) (lf 8707908119275567382548) (lf 11342766215) (lf 11342766215)) (lf 679955) (lf 139105067180221) (lf 139651399532616))) (node (node (node (lf 92918464454789) (lf 950373881725190182) (lf 92918464454789) (lf 92918464454789)) (node (lf 6936804533563976614036) (lf 8707691958588081111082) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6510321741) (lf 3490127)) (node (node (lf 3422724115) (lf 7674584199774221926408) (lf 3422724115) (lf 3422724115)) (lf 97926681115941660810297348) (lf 1908841) (lf 12080144436)) (node (node (lf 12550660251) (lf 882808890453426188) (lf 12550660251) (lf 12550660251)) (lf 112713566560397) (lf 139104664576181) (lf 927851479636181020)) (node (node (lf 15772115115) (lf 1044928582776586282) (lf 15772115115) (lf 15772115115)) (lf 9003002017000365523092) (lf 17114816759) (lf 7600977402648716738632)))) (node (node (node (node (lf 7158066364012550996100) (lf 1062972117002059788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 104465014505614) (lf 6789149506826970382372) (lf 104465014505614) (lf 104465014505614)) (lf 2023623) (lf 3391763)) (node (node (lf 13624500363) (lf 1062972119552196658) (lf 13624500363) (lf 13624500363)) (node (lf 101716906541208) (lf 1062952878098710578) (lf 101716906541208) (lf 101716906541208)) (lf 12986944728738600517712) (lf 3309923)) (node (node (lf 117110136283283) (lf 9003074032256896827400) (lf 117110136283283) (lf 117110136283283)) (lf 15503777927) (lf 1941613) (lf 116561319559252)) (node (node (lf 8191210140627843104918) (lf 103364831641620) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929432590) (lf 2007273) (lf 14228455508))) (node (node (node (lf 10000375941) (lf 14161510560) (lf 10000375941) (lf 10000375941)) (node (lf 1089973376418857106) (lf 846777896021721124) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1777817) (lf 3440927)) (node (node (lf 1215988393071165446) (lf 127557510332520) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9224227824150620029098) (lf 1062953978281427006) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8929278100447367282850) (lf 3441021)) (node (node (lf 10671562903) (lf 882793497290637324) (lf 10671562903) (lf 10671562903)) (lf 7969930299079227113608) (lf 17114718443) (lf 10200776728)) (node (node (lf 1466531) (lf 8707664924895688933396) (lf 1466531) (lf 1466531)) (lf 53331750395977) (lf 17114816755) (lf 109963645616186))) (node (node (node (lf 1122313) (lf 950363985986175012) (lf 1122313) (lf 1122313)) (node (lf 134702859460787) (lf 8707628905994274553894) (lf 134702859460787) (lf 134702859460787)) (lf 1827019) (lf 3547567)) (node (node (lf 88520417992841) (lf 6272523563778688778248) (lf 88520417992841) (lf 88520417992841)) (node (lf 17114325179) (lf 8781713156148537688168) (lf 17114325179) (lf 17114325179)) (lf 16443547845) (lf 1335324)) (node (node (lf 6789122479188201341064) (lf 7231889365801174908940) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1679437) (lf 16577880243) (lf 1376284)) (node (node (lf 92919941079177) (lf 828752502127525924) (lf 92919941079177) (lf 92919941079177)) (lf 1728659) (lf 16980484317) (lf 138552156323916))) (node (node (node (lf 92919001391241) (lf 116011094589482) (lf 92919001391241) (lf 92919001391241)) (node (lf 9002857884217955877012) (lf 1062952877561839658) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 8389369941) (lf 3359063)) (node (node (lf 12013707411) (lf 8707628889501600137224) (lf 12013707411) (lf 12013707411)) (lf 125908377215173) (lf 15638241481) (lf 13423108168)) (node (node (lf 1279038238836817932) (lf 1071960074803331084) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 130306960662733) (lf 16443547829) (lf 11275583518)) (node (node (lf 892971) (lf 1062947379332612146) (lf 892971) (lf 892971)) (lf 729111) (lf 9408965512754617893054) (lf 950352988990685192))))))
set_option maxRecDepth 524288 in
private def p20766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d3e2478aeb0d1e1b1c31d8ae8969b10fc0b14405892610125a5c6c70d1d1016250868f0d8e18ec3628404969305d4060819c95e708ac5794b478d1e2d1636386c49687124c2c582db0bdd2cf621884a0967705c42d98495027608ac16a82a50cb21af431e818e96471af435d491d8d7e19ec1f449198d222baa33ec67d0d321b042e649038cee2baa33dc6b30cf523f61ea842907d223de5848aea880b063c20285ee91d30fa4471c67b0d6618cc0c146778cee1aea320c6990c81201e5828182900b1af431846518306192e31d86c70c5d189609f8aec8a6f122417d83f089e70194278c64b0d6a1852260c4f309e2109202dc1bb09e6016a151c4b5096e041411e40218c4a240c01088f70362201440382a303f6082410388fd1232238c48681bd0a222d0404a82bf05662ccc48d88e90062092407b84c10382191435a8651045e156c59d891c8983201c402802111ee082448c81fb11fa24340de8511057e081c4718b4105662ccc26084cd168a14da48dc03f01690a8e15188e30042081c47b491589a214ca151cb3d122a189448182a311fa2c8c10981bd0542246a591cb3d122a18945918902967f06f459f4b3d96862cf447e4b458bca24725a1c02111ee06f4103820911c6243448c82ab1681246e48d8b418a222cfe04a81f8967b00840fd88f69677179426c8536816f027423840b38166001c05b4b39887e16442d44b37887614142d445d7807e02d42eb82d086ef11c457383770169199e3468666966b02d4599c379071611c258fc0ff15cb00fc094491786ee11c2484c31b003d23e617383e305ed1896312890c8d6306fc5724625837e008447b820703f6082447188fd12320254312469d886a109202dc05b03b50fb602383ec8c23184435846238a1614c2302c17b02f2007a2f3c5e10a6114e6302800282d305e4160411989ba14c2010cb330372008425584dd1232082c0ff88e311fa243404a81f90d3a0aac4818915023224240ee8b228233008426e891903fe23f425581b90416238c04a81f90d3a05a44814021921a06e430388e902320084015803303a2238c48b8539123207fc2f388fc8a730e2429c45e784ba240c132890902d30a0c1428915041e23e208cc60711d206e408c8919041607fc47188fd008202540e880b504ba240c138891d012a06e440288070bce0f8c0b445e786be24642638095163e06e440288070cca0be40b4c917070e0ddc0b485171235046630388e9163e06e408c88e300820744138825d123a240c311853906be0e2448b84cb0cca0be229cc041100a201c05a85390baf179c2eb8ae68c470f841f18917061b0bac1c4830c85f30b9c26583e305f1046630388e9023224742f2862296470a3447c462384e20b42303c1b9008a09bc0e841198aca07f447e81b90a220afc58f8805100e042408c81d104ba240c30389171646188c1c24b2385d60c3429b8b1b09161abe21a83f2870b0e141ba84708c47175c15982ce8c0f03dc2ad82e709960f8c33282f906be02a429b85c90d5d04660fe88fd163e06e40038049164607e448b890305420b9c26583e3036e156c07b822f0ca2181c3118661023202a417c4b33963e06e458b891705ce2cd40e681cb000e0084020804511c623a40fe820b11fa24644868b230a2207e413889030592247429b84cb07c62cca59acb17122e0b9c58f84c109ba138448c891d041607fc47188fd121a0104594809504de09744748903016a0f8c0198b3386be199417c4b318d6a1942357c56f0232183e30786ae965f0bac1864b2d80b61092595c4eb0a0d1ab635086ac8ccb156c305c6650c161ab42b64b29837201040e44b278d6a192a58fc24103722c7c0e581c909ba010448c820b11c52c860dc804909c6073a58fcb2112062c7c5938908963f09040dc8b29163e23f2594c1dd11f22c84481824103722ca459681d1095607e4595890c965b090459481dd11f22c8448181b90082238c1058919121a14440fc8b2b85560a3448a4b298372001c04a81d111c613741058918964f09040dc8245048e23a448e804509c2074234ec1ff0d3a23f2592c50d0a1e11c2590cb2111fa09040dc8b25095612b448682ad047a00540fc4b25848206e40e8800700121a7411e84b503f12c8e02088e3000e06e4105890d123218961568624964309040dc8b1f83fa07fc4718919008213740e84b1d8372157427081d1001208ea58dc2eb0092138c1844b1985d60124271830a8c4b14440fc460f8c1e18921cbc4110b510e461cb845707212c5e0dc804909c6073258ac51b013e07e234ec2ad12191826304869d094d14d629a84ab0a712c4e363863a9623013c27381d49603125c58045138a261512587c5c70b8a12fa28acaf1034a0d1e0ba801e86830d1c206834087db0bac1f684df0619144e28a851308e12c3621e8164961710f40b34b098d2219e635e8678960f05d40504b058c6219de35e86908c27184c33b4b03892e0c641a983c707512c0618c83ac95ff16f42f44afd84320b0a57dc63b0d8e18a257cc43f02cd2bde2f78af58c821a643674af382de0a920b4c2bf03f20acc238415f82d210440af42bf856202740fc42bd857e11bc15e4af1828605cc0d24aef8a5614b425f4aed82ee067a575c48f085211d42504ae98276063a48dc91b0a922462573c093012e11c2572c0ff0475) (ReplayFast.packedGroup 6 0x19c431a4c3197b611c2617c38301610cce2d484f7066530b601f80ae9857112c2f64c2983ea0b0a5a1cb13168a2ba65a18ae8984f0aec2384c2582ee0692611c015025130862a183aa880710dc5c3857902122d940a682f108060cc25eec56517b9307e18c83a8983b0d5c1c74c1b89b214c260cc35508e1305e06883aa831b04dc0b6818c982b11ec250816d18271a3c589818c97e7020c5f94c11968e12825f9c43b0a0a2fca607c6790d221282606c3e70cf21a4424f46138736156430986aa9817050c00f4c0988da0eba35ec43b0a0a1af41a14c07880e1b2c1cf4c05893e2c2658483e89807050c0834c018b422db2253c003094d2ffe26a830897fb121c5a84bfb85420b3a5fbc0df00ee14525f4c09501692e2e291855896fb145c0fc4b5b8092138c0e84b5386960e6a47ec47b17ed1b1e28283450d7b107c2d4432f8b520bc427b832e8d6f0d9c22585ce8d6b0d4c1d446b386e211c2354c0cd01dd1a8628283408d3f167c19e469982122dba346c4990c051a2e01c803d07e1015e02b84248d130c0c5b246878b1617b2342c43917d11a0e2478b7c892b12545ad466589022d4a32fc2470cc9145624d85148beb11d447e44a5890e2e2a18dc49b063508be24784a4836f06dc11741d58366075217ac2e705e90bde17382f687d30f541f443e587aa0f92251c48f0945064624a8190831b12540c645f1892617c22f6c4930bd90e7e24985f4873b12441cf439b89220e6a0e0c491073906c60d881c081f3197c07c46818d321a0a310c6990c41198e35b86628ce31aa433844078d66101a336c6bd0cd9187e35e861e8cdf1af433746698d8e1a0232ec65d0cd11876346861c8c331a3430c46578d42195a29cc6b50a71129e34f84a688a31a2422846838d161142340c68508a119b63438450880f1a0420346218d06101a1a8c66d06a103e631080f88c3f187c07c449d891e12725fcc13b031f12540c74bf78862127e247849e97eb005411e43ef886a12241f74bd3827e067a2f9c4930be52dd621e8bd296c306fc5b042f980660be258ec263163907460dc81d0839f06e40e7430b85d60c2a2b1c3dd0ac50afe0de82be820f0f7c08341cb8372072a0e6c1b9039907260dc81c883b706ec0ed43f787b20fda1f8c3d907e10fd61ec83f486bb0bbc1ae430785d60c1a184c2eb06110ea624b83a886430bb419041f9837a07e21d5c49707550e9e24b83a6875b125c1d643af892e0eba2ffc4990bfd08f60df823c847f06fc11f423b837e08ea11bc1bf046d08e60df82388347126c0d1419d89360672576c49b15d9067e24d819e8343126c0d045958b2a2dd25a0c1bd16812c560de8b1495e3126c57841a5893606925f9c31907960d125f8cb49003d2fbe1e6833e97db17ac3014beb84a6095451f4be982c6059c08e8ba29693126c5a4491d8ad624725afc48716bd18362b5860c97cf05b45bc491d87aa121c48e4be582da060a48ec5cd022a247259ec48f1679030606080c7003d1836243860c97c704fc5cb44a1891e12825f0c267053d2f7e24a8137031d2e260dc8b8897bb04245b64bdb8b7616e425f4bd987920e325ebc45b08de17a2335c6b30cd52f5634d8b5f0c73197c31c4bd3827e069c04081608d8b05b457445ef8d8e124c36285ee97a3123c59e8bcf8d1e2f2e36386c5080b16d424982d717950ffe23d85b502de0b6420283ff179b0ff457b4bcb8b1617ba5e4c5b505ae2bca5b8c49b06320f2c5b84b9588722e525e3c0ad003d0f9e1ea83e6978b12045d94bc382122e1e21b8b86978306e413c4bbd822a060a474c279177a09ea306c11511d1000e001868d0c192efe23d816d16ff12545bf4b958b0a2e521f9c3d909160fca574c49505b62ba2318c6910d7a18c40c24bbd808a0732339c6c70ce52eee2758544977300dc0574bb7889e110c0c14b8787b22e1a1f7c3d907dd14de1ec85368d4f1aa435346af87b2122c2c286ae970f15e45c34b99885a2e625cac3d909162e525dac13f0936069c0ce816702c6030408d8ba29767043c0c14bb187b22e5257bc49315ed2ebe093811f003d2eb60b78b8a9757122c2f44ba986a611c231bc6370d321b0257bcaf7031d2e9e0848182974b02045854ba380ea01ac00f4ba18b6619f232cc6bd0cb12e7e188867f8d8e19fc2034b9d8b2a165c25f4b43889e2d0a1f9c43907e52e6e36686758d5219d25ccc10f029d2de624a82db16f12e5e24d82e115d92e5609283f2893b10bc1e2849c9727033c5814b9187ba11c25c7c4ed0a0d2e36573801e971704340c14b8989ae072a5bcc5ad16f22ba25c3c48b07e52e160688b02967b11ec59e4b83819a06ba5c0c11b003d2dfe59e81370d36063c321c65f0c85194e359865296fb11ec2188b3d029e1a4c316c6b30c592dee2c9858f097d2de657a8b428d771af435d85ce9697126c16e8aec8c4b126c16e86248c772d2c31d4b778b8216fc25f4b7587ba16fc2b14b738932170c17085fe96e3033c1d44b6f87b212241f94b6d87b20fca1f7c2fb07dd2dae1e48353071d2da6268853096cf028c0754b6587b20fba34bc6990d2d2d8e285891496c303fc11b4b5f82de060a5aec183100a18aa5adc16d026e19440c74afb95f6053a18dc145063610925acc5730afa2d5e29f8541097d2d562ba857f097d2d4e08788e987aa23a25a8c5b30b99)) (q (ReplayFast.packedGroup 6 0x6e420c841b041e085427a8d490a0603bc6a8c37b16351a3634682e58932126c172468d83ea3542229c46108a617a43464d5184c2118423182c11082348c10a840b04ea114c5b281c30372126424d8d410352315408d801f0e3a1c5437686e1190e1c3a6a3c46308c23542695c46308c2126424d82c505cb0b946954d239a8e126c69188409a8f351c6ae81cc9a8f138426b8d469abb011401d8d211081356e0df81bd05890a3e2c5828e9623126c69441b383662c4262ac419083a315242ec1fb10b9356600580b49aaf00fc1c48d2d986e04aa446c0411a05207e26b80410399058e20e849b081634b40b14813911a204c101881e911b0804106888c9aab2034428820510d1354e2f086029aa30b046954d4f842a0b120dbc55b036d34ae69588b69a9b09c42d44d41893635040d54d4989ae3522690c41d0936102c6904d4b9036081c42e4d4983d235126a3c41b081616a26a2c03b039934de0f18d369a87118423182170589350603f81a89a7f12c42994d3d8ca6210269dc4ef03b534e60ab81a89a5b06ac07181649a57126424d8d2d1a561e4269bc4ed00aa076a57ac04d00c50e7e57a839e9a6b126c699c297035134c621787d09a5f11ec2178cec9a5b0b6c16b878283ab013c0ea4d2b85aa1f2a694c1a91081349e02881d489d313ac24b84990a1615120eac4e903a9139e02884e703a934960b6847b0301348e14d81a89a4305940d44d1f8d1e32262148c888ca7126c0d5428f82760b6c329828e9a3b093c5274d1b8cba186a68cc3bd0381345e26984eb0a2e15cc25f47f787861fda3fcc3b707761fe23fbc3bd078a1fda68ac50b0a5d30de21b848b186d30c62468c3086770cec26a803d0615344e21783b9093d33ae2178cea9a2310bc11746cd8ea20fbc3a943fd877a14f433a85ed07fa100424f8c49073519d636686cf0cea1a5c1cd83fb093d01d621c8075024605822f7c42f078a17ba687c5010b5134362d48165061300f426a833b0611286e28884dd0a65286650d85531431342e02080b49a13002c00b80ae87a3107c2078343067a03a41e84a4b9496081c4bd4d07850203fc11f4d05800a00440954d0389ba0732602c4291809340627081ca99ff2924103897899fb2b9c6164a95945e07fc52c4a2392a6082c52c49bb937607fc0fd8a389383005409849bb94e2082451149a79376270451e8253134d2706128824f138126ee54a89bb04aa28c267dc1fd03f6252267cc959040e288a67bc4dd039533d601f813083131214054818682ff05fc222818899e711dc24f4cf188ee0f0c24f4cef808a01241f84ced991a12821b5c36b0d2133ae23c849e99cb2d946728b6c99d3283c2a68a1299cf2db45b280ff19cb011c0944c8585b632143624537886a14da671c50f06b9338601f804307e1337e03680c901d5030666680c099bb075c10f40c18182068666681a3034205141a34cdb8186032400f4cd980ee01b400f4cd78862128266ac3bd0bdd321e09d816d05b6321c0c74cd388d60e32668c1770341333e20884210685032e18e80cb075133360b98143033d17d62b585f4981f11d46074c0382e6300a665c137194933263488b3c998f05cc2384cc5876a0d2c0e04cc38b7a0b02605c14518152bee0b68afa97932f2432c86c90809330606681a2973f12445cf4cbf8a4616cc2e74cbd896a14ca65dc22b05aa2a5a340c6810d8119f633e83e8997307e410c8c398b8217fa5d0c42d08fe15ac5d08c38996f14a42e74cb3996607ec103895c996732cc5134cb583f6082453f4cb383fa2532658c1fb040e259a657c04517bf13840e84afb826e2bec5ef4c078622301a656c58b168f17cc5a3849e86d719bc1b54cab8b1617be2f7849e995313740e84ca785e60f9a465c697093d2266465885d049622625f2c47b17c932960868682829f04340a7491996ba05322f7c5ef0d1d04ce4028918825b04cc004812c9947043c3414ca196261b1264fcc490739327609c8682991f12046478aea99372c8c31e4c99808202ba304c09b003d0d463048350992f0d4c06b83ae992b144408c4807821e12044034c9396be32465828b3c991f1a444028be4900f201c59e414f8526053a646cb430d1d322e1778470991311d424f4c878c762baa642caf50be5314e6298c4295d32c4c62146cb8846069232ac2d502e21a3c5898bf88ca7195432986410d962ba2641c4dd190301040e8450389fa140c25f4c7f83ae07aa63ec50b097d31ee2e182c098f307dc1614c3d82e230f263bc4db061131d6190842498e7162c20386ca98e30d5c1ca4c6f97ca2c142504c6d812202ba635c5c30bfd31a618c83a698cf112c1b54c658d2e128a038c07102823132631c34b0cd131862c78562860f010c1834c5f8846058a62ec31116a5303623a8429077e0bcc6064c5b8196007a607cc0f07d131660d280d581a6035400f4c578b7a0b242f44c5583ae0172629c63b093d314614e807f02bd1036206842102c91a1e29e8686989f140425f4c4d887e0a740b24b2f89c62cba625c42302cd312633a8694988f04fc0b34c45876a2d4a621c2d502e22fe2620c50b0a6530fe20f83ae987b0b645ef4c3b80860c22310c4930272162c31086cf0bd92e6e1cd8b9b0bd90cc63358330987311fc088856b07d130de2bc8b64986b11ac1ca42ff886a15f417f8b649867) (q (ReplayFast.packedGroup 6 0x26a41268a448d570824103897c8d4725345264441821a12521fdc6a30d5619cc34b84a3045e11041fd839a9ba3124423b8c629b9f03f40944dcd87b20f742c3439d873a07042008c2a9b97002400382ad03f212d411e4bb5822a24aa588c29b176a05cc5884dc9821e12526e3c53d0f95371623c84a29b871a445918dc188f2365a344c57d086e1a221f2c42907c911f6215847c8807122c2014d17837a345a61cc4791872359a6dfc57907dd36b628283429b3711e46cd4d4f827636b2160cd4f0581137e2a18dbc86770cec01e830b09be16a26dec2df18d536ee1de84a2929b082c4a6463b8c76128a6dcc04503a136de0ec81f09b6b14442984db389b2161a181cbdf060607426d8c3df07ba08ea6d7c5431b412e3e26b81e1171d02860fa80a095ef017c35e47cf878a1f3a20dc431026e0b6c2c58ced0836111457b4dad8b162bda6d5c43716dd319663286ce875b0f2c1d64ba9852e2ea21adc3cb06b502c602080b09b530d5c0504c8b87b6322a6d3c15503e136961e287309a6706fc6994da38e762e5439b4b0d80e62c326d0c0d10792367e1a983aa9b3b08646354d9b8cee173a1f2c47507c936661ef83dd047d365e2d98d958a4a173a5d4c08516190fc624b8ba8860b0c141f843c786a60f1c6344b91897e2c3c5c8433187720cc468947cf877a1f3a5c6c41702822e326c9c16d17f131be6858768989711ec637440f881e312a6c8c53b0a7a35743f24c298c0a30a400f43e9821e0fa26c7cae70169363605487c09b17043c6064d89878a0f0c3e64d87879a1f4a6c2c0ff1b0701140984d81878a08ba688c4e3061531161888d110d1e19cc6224d7f808a0722372c11b0dc91a2e21e81230d1535f65d38b6c922f122c1ec85bd0bba0abc48b8b6496bb12045cc810f16b90eb618c83ac9af706fc0de82bc975716145d54d7982122d7a6bbc0cb0c0935d662a87549ae7136c26c8b649ae304245f24c33807e04aa31bc637090a30cc6334637890e14a424286370b9d1ad61e486b496ff0b545bf4d6f896214c26b6c511057d19f628f820b116d11fe23f867c9ad70f3417d838e96ff11e45bf405380a6007a372c1790dc90c1e1be8306890b1214054818486070c0c1fb4d6986a60f241c94ce18a4a140a345c3010d163384677804a98bb028c07843b387663172037c2fb086a2424037833e86630cc4349451d86aa07dc28e4d6788f2128235bc4830d6d35962418cb68b07160c2bb84be86bb146c1ae490985da24226b1c4db09a20cf233ec1110cf913ce0d9804f09e5358606481d719be2d041114d5f8b0615dc5ab40038006193a6aec3cb1601351e041834485b31f1c16c87f29a87086c1d74b2f80922cba228c40708a1073e1358045039d35060228ca89a0f341c13c4cbd895a32f269ecb1508e10db628881f886d30da4220836c97ff0cdc5ff4d3589ba073a68aca051342052c4784ab98a9a2ae2205c40b08e119d633a85f298b70ed467940b1812a02c2062c0c518b51a7624b83190d3930e633b8b5086b70c641ad452f9a2a30e42974d33837209da695c06f068134a627085e898cf110c6334d2383f212ac0e84d2185da0f6c21246e584621b9254aca95041207ec5454c5f841607f454246e5827a041a371c40f18bd01a60a0805c80cf1b8c372801e8003019c00080689a3b0b746684ca781a2307e1e58c1e875b03442a183ac88fb11f46534d0b88f633b265fc483197d32e604d8cb8829f04e40a747f9877a1fe2602c47518090f5e1298d1c81f30f5c07c461f87ae187a56dc49915b532be04a8d0a991f09d46574c8d8466165263fc115191d1a761ec869c98ab0ee4188839a989f05dc24d85bd091a11c2588c1a7027e059c5a48ba295b70f6c176843f0b2210921fec5b507f9227e44f88690496236a33ec56b0cf9232e46586c095b30f3458849c995b2152456d49af934e272412189ae9617333c58542b5856a11c25d6c1fb041229da588c2eb05da020421e833e916f25cc0ff895a8c6311d43188c8890bb05bc2e547e9886e0fc2346c8fd160a2eb2332c0a902fd194e4cd824b13290d6e062835b0751174627d8c4e8b9710b433245038b96110c2e844619a9216a2229cc8d0945106e221844f16fd1066185838c861b176429842e590ba22020d6c49b035a06ac42041ad8832352c0d687a1092e1e7417283bd11790b9620c8d4b01ce2102147c7a505b61dfa0e9c04309b60c320d6c8410a060b940e981ad1a821074205865302cd06b624d81ad1081074e20c8503116e31543f481bf092e1264118846103a6007c383871d0d1a07ac10d853d118d074e588807f08322c4405587e90452140c20e840b03d6074c0b380e7117a106c1478452916f107424d840b007e01dc0b28d2888c31fa4119823118aa06fc281841908c6118445b82c3012a07dc690801f18fe01dc0ec81ea9a43126424d871d05b61bb263fc01f097e00fc03b828109a607ca62ac50308322e060368c7e8fd3140c20c8d2b1a8e083c0f58d3d0d1b038c42045039a6a2102229c49709361e243c683b50f0d106e24b84990fe61fa41da87e08833126c69188411a66348c42084191a82348220cc8411a46070c0e281b90936194c13082751a561a34175841901c6036c04a8c55170206a220cc1b905ca118423182c11a860bac20d856308a6144425f851105d6) (ReplayFast.packedGroup 6 0xd2c340468d935e269c123824b12991956629871d0caa1b7438a87070dc2004c346870108762cf4348880516462dc4300871896e30bac5af8bfd0212043c2b283f50e1d1a3617583b9175e23f43468c37086e1a4437c8719100a16045b84c538caa1c1c2da87150dba10c42c582d718a52ebe5d7870e98a7004c66a4b719af20fd2373ca331ba9195632a86d480333194202401380261b9c243848100311ae62438d96802711e400946558e0e0bac38a86550e3230dc38784750d721c0456c870506960ff4300871c8d730bac32a8719186e1ae45898b4516e2310c3764b71827e10146fd46b98e2a0ee468f870e8cab1c5432a870515b21c0421783b90d721bb423c8c528d7311e42d98b708cab1c54370816f0caa16cc38a83f91ba21ae232ac3b508f216cc32a86ed16e304fc6fd82d71955195632a8c5a8e430b5c2f8471f834e2dc2009c47b08ea004a374c13918e61012033c5b50a7a17c200cc2eb0e4230dc38f401385d6003400e80190026019c61b86e89bdf16f45224c8b827e2b6a4fdc58113f5291624d8177191527ee21c89fa935f269c4d78245049229125e5cbcb0c5d25ce215860c92b7252c4ad820312e537262458b649a23039c0594cef815218c2663c04504de0722307c4c30656183a1a8c25d055a348a189c31106260d425ffc94b03f6256a5e0c6971b8923a65e088e896e304fc7094b4b877a14f46f74a67833a11b45b84a61868a0d0417e8908943f11b41c649fb824a0fd24fbc1251c1d27d609f81a716951a063408cbe8d731ae465f49f1827e27be066819c8c9733bc5ef45cb82da172a0c7c16d17ca192c0c749eb87be331a4edca67143e092c530499984e234020a3c013003a051c69048f9879a0e4a476c039025d19063208c428e8f12046e4405b83fe016a32fc37d17fd0dde02183768c4f135461d44c7826204a4181c43916c9045e19580290a4e1aaa02dc9f30412276c26389f50992016c19183030a3e387c70e81171901183e01988f886070c0c13780331331131e30784c713e1183e10489db0092138c0e8826513e5131e10489db162e131c4f581e11c55131e10489db0092138c0e8828513de09744f9430384de09c44cc89fb11f209c44fd83e304ba09944f7865f13e1016e71688ed0412276c28f8e1f1c3a01044f9805b103e2c5c0e489f713ea09bc132832b133227c40af814b0e8d016e10489db13e6016c303811789ae38aa02dc20913b6147c70f8e1d008227cc71089fb098e38b44768999004a183c4fa8b1b1a220e1c1f083030482097413289ef13e203dc2ad814b022e016c313460f8412276c28f8e1f1c3a01044f98e2113f6131c1f1860f0cba186c71789f10296197c00089ef065609744fb8e3189ae3202717c1e71c55183e012820913b6147c70f8e1d008227cc71089fb098e23e417c832b0a5227dc26b81e703a227c4120825d0296183c4f74e2d8412276c6a48e2b8aa627da0dbc0f7036d38a62c7823a9c4f12d42c34b27964e06ca711c0b31c46389249bce27126e07ec4994e27840e07f44ed4e25927a07f44f94e239c46178429a4e239c3e02cc70e4e2184e22f7a70fc20b03fa27e270ec94303fe24da709c07f1c25386e06a85149c332c5c1fa4e17835e06ac09f8c249c2b302c2124e13887e384a30fc61f0a7137be6f78c889c270a740b34cb7890e32da615cc2b18a90f9e08783e69acb12142278d649c2305dc2384c278572309a1f4c48107d1383e2c08daa9c1b120408781809c17164459b4baf821e11ec2188bd5093d2db65d78b6c9c13122c2384e0782ee04fc0d3819e9c0b10fc14d81649c0704fc16e8c24962310fc5884e0180f605926b5c0cd1a3901be6ff846d08b60f3429b8d6b0d1603f46e780ab00de2eba6ffc46d08b60f3417e80ad071d0b0e0bb85c305c20b0a6fec2e301ae17fc235846f075e10840d24dfb95b61c7205bcb150a2202dc0fc4df9886237de59e86930c5a053a6b7c243155532d60df81bd058d08f61ee823c80af050402b4beb895235ba5c6c3830a692ace09e8b8c949b10dc1854a27996a29340ff8a26947f05d40ce49c39566270a519ca3f048e09445194a3f947e092c5464ab397d62aca5dec48117792f8e0d38be29beb12fc5878575046631826cac4871b2933ce1e184a28cef19dc6794c93821a324a6f9c4870881306660c84be9be30a6c5a64def873a1a3a365c6cb0bfd37b6218814e866310bc18883309707067c5c181a49bd713541854aa386c20ca417a460b87c6182c47c4a4f849209344f446118962141a2b6c4ed00b1016e308856c80b3016c0ed8059084926f64de89ab149e093451949bd954626f412589d2954709541248aa2810f003c003808680e710f4484801f00e60cfa6f4c173033930760a081a7018e0672345c081087a122417d8537079a1a2c19f811d121202ac60e460f81ee0f8c2ad81170c1e15ba6f3c0fd02f9304e0b68c130945379623d8d251bc7201434884a29bc3120c1b5c34b076a148c1b584a29bbf131419580011a360bd26eecb0516bd376e1ef83d9026137662ae8238832305c409d82d50321375e026802300c91aae26281b305ea198c32646a38d561a8a57ec1770b862bf45b94bb188722ec228cc51903f137565518a4f04862aca6e9c285153d0e763398b45073926a612e82ad1b9608f400a8d22929b)))) (q (q (ReplayFast.packedGroup 6 0xa440fe80270a2e09bc1b2827d061a33021b2c2ad1b310c362f28c1a84df081c42d41e389b20c320ccc199035106de2a688be83631534432402d850a21e2013c027109e00b46a48027109e00b401d887f08ca0f741ec83df08aa06dc44281e3102209bc44784cf036209940f2882b1a6a0f8c445839506ca1eec126823b10f5133e013884f10fe09bc68f44cd882a16a2137c3dd07b2138413885dd0b0d097613285a883c7078c013884f005a00ec43f8e21082a102459481e50b51078e013884f005a00ec43f8e21111e22240db8885098a0f64120826f04ba20ac43d83e30066156c39b860b01ca0c9c44341b7804e213c01684e3007621fc5ad81cd04ca09740ef81e310f900b6013884f10fe06dc43e8265005a00d60f38b88805b22242668027109e21fc0db887d04ca104c2048b5b0686133c01a8d41111e00b441544cf9022082c445402d8ffe009c427887f036e21f41328b5b110a0cac1ec83e30c1e1e9c33081dd00591336013884f10fe06dc43e8265190635ba0dbc7ff10fe009c427841708120a442b7882b02ca052c26788890c8a191c4088041099a06dc710874d04a6223a323c645004e213c5ad87ff0c8a133c4448027109e21fc148856f1056052c204841702ca104c442834318260cac1b2874d1116094c4e1888e8c8b133c013884f10fe0a4420484151a99133e3ff8027109e21fc148856f1056052c204841702ca0f6426781e10e921914138888f07c62c5c4424645804e2e24427456f87b20f7c022826f0261133e441887083c7078c43844cd87b2104c2048343068a0df4597430787b20f7c6c1426986462c620f1c28510f5056627085a8825f00ec1ec83df04d60564097403189d600c20dbc3d9060d06c61ec83df04ce0564476405586561aaa01ac269138500b65938870804f009c43e802d0b42223a016c20704122044445802d0482095468e882a805b00b4266887f004e21f40d886450c8e2cc435680550b920b4412b826710f600d4415405587b2074c442805504ae099c43d882b0ab60f8c2b7405587b2074c4428d1d10560f8c2f087bc806b2fec0db403187ba0f6c2688c7c805b0f6401a802d110a074c408402790723354441887107b235e40138055116e00dc071882b00620824059888b06be0e0c0e98887110a133c0d886490cce0bd419183270112078c44440279af2335401387fe860f0c8c195832d110a0c1c4434027804e0f64104888b03a634444428887099e0ca40d886490cce186417a804d06be208406d80b2809b01340324d11870634426bcc207102135be2a9888a9a3f105420485a89a3b00fc6ed49c38bca270a441c883050a21ec1ee83df047e0aa443f48b787b20f7c01c88b691070a244414cd58482090c6d8887a80a700dc1ed83df0122014a45bc1550255102e204840a8cfb19f445b81fd14ed28b666a8207041607f45164cd5928e25440fd8964928f07fc10489469983081c105886693a709446b749c389b237321ebc9c307ae26ac12889d2856f1f5417987ec856b0adc15a4cab8c06167c2f4422f9b3608ba5ffcbff040e07f45124c7b82ee31ea17bc32b05ed1106240844095fb0b8457e46ab80521aaa609c0291bbd2bd623d8c129547008c57a470788521c1a1f3c42d07cd13262648aa286a331941a841b7849a06da639c50b16d10fa621683e898cb09746e5435d813e0d72344c4890d11100e2198402818310bc6c04075827e01d40604c4d970e0424622c13b031d303e01b8c6c9333266470c4c09808a09ac0e449338412082c499430589120c12498c4ab1c4d24a60e581c90956001c0fc4927925224c41238926943328642a4854d142d2ef60668226972f2e5c2118b72975f150c6fe46cb80fe31322fbc2e30a86035c6fe85f70d95107e2a1813f05c6035c6fe81a5083e302248ec42912392536098801f02821a1238cc10903111c1e0878c0e8ceb04fc4a64655891637ba0a3c1470e290e7e16d858b073e1b121b5c6c50c7a20145de4147828e1954382871d08ee1c1c30087190dc202a41b54655975e051c36a86550e0a1c1c1da8477069631142c5853d0ce931161da81771ad60b4c2f5847705d6069c25186e10dba1a443498b830cf218b42118c450e1e30dc3014c45827210c408783e9173230342b282910e022cdc3784655828e1c1432a86fd0daa31942c887070c0236f429d87190a460ed417582ed188a0fec2ac84f70e0210ec1a180830de1319638386ed076a11dc629c4a30d1e2d0c38e43b3885e0eca615ce171a39051e0a386d49767162c5224147828e2ebe32a86fc948b14f46154147948a004c0a387070e3a2d0c3478dba948b29143764147948a051c3764ad989121fa20a3c6e100261c1c52283bd09461a3c58985910932364c56c8147084e10dc21d84910e021b74387813b06220f54651828b0cfd2b6600987070c020ef4251869116461a3c33985911b7a14ec56c87010e322dc662a844b1b2918ee1de863a948b35ac17783db189e05dc38381a716e216442e182e116e6291429d84891706104409a86e10dba1c6438783bd021e301465183fb0aca0a442d484f70a4a15625b8c2ef07b6313c30149af88f62eca31cc1090aca18e24d3c1a7027e269a361c1a7027e2e9231cc48716be18e43618b50876733c462483b2934f0b8c660494d834e3302340c5b30922) (q (ReplayFast.packedGroup 6 0x26a644d8cf4922b2454524485390a6269410489d290a7090c1238a228f4f1e9c4914827904e214c126886c90532154414824d10dd26964a4820b147125c669d821e92cf33ec67c495d97fe090c123884e92872634126896c9267001400780b4858b16f4162491d83fa29f2279c32b09e524560fd8a7a91db27840fd89f2874f0bb417783a7028d233e0f3881e916b25c41058aae914f08c40b44017802e3562440c98103fa2a0a40dc88103fa206a452c8a5114e07f44be48a794fe229610581ff12b9226e00a80090169223e12989e891170f6470448899652072401d80ea910f28c41048a92910b03540d04883807e0104346487f8872192a43ec3c105e60da243dc05b10f6016c4fc487b83f6279a43cc93313ce081c4a1464b89162d6c3258dc887ef122c1fb4873848e21c64b3820b151521ae0fe81ff125d1d363a68c6503a121963258b6490bf04140be4839975a20e2427c95303fa28ba426c009020a2cd241cca2503fe290a415c67703fe26b2410cbe5102332843174809802a002405747ff800e27023f4c09512351ef612388528f77082c52147a783fa26923c4c25503f626d23a6c4ab095a2fd40fc460789ae181a3a4c4e119011af601d81c88d5b08e411b84b5002a07e2355ca9304962aea33bc9b904122692333c011020231d2331c26d1a01165e2a085971b79196e0a08b0c8c9b08cc2b1463d891210dc5b2422981c62d320c7c77f0b920b3c326875f0f421e5c0b68487027616cc16a8c43031e18f4084865916460a9411484cf16a21d142b2829b04f519363ca8b3b0f2d03b62448c70807b11b422d80ad0792033c1c7803d01d919261a98bd88c8f0f0c5c546458532020c35e464188f62f5457542bf857e34f2307c0fd1bce0b24098460b92b608141068a248bf72b9c48d45e7852e3802278c2e118f5075603184f103a917362548d3e8b5715c42b1456f891a0e4a279c02309e508d611a85628ab7016c4a189f90402279a2a3c4370849130621d833e86cb2a1c4c2820114a90bfe23d8de302fd09be672812c844306ec0de822084d320145d3422f878619dc65f419f845e09a40cf85bf0b6e170c23782cd0a8e156c2fd8239197609bc3c68bd305d7069c39c426f8bf608ac65d816f0b5624742fd8a970bf210fc243846b08b227f42b7826f06ca1a4454684a31ace0a241d8842f14c60bac3c283bd18d21e22175c1bb08b20bac21f8467093204fc0d384c11b4a0bfc5bb456f93fa1e2c0d387368ab7151c2db85c3059a08bc134819f0ab61ed421f816f0ade1e0462182d5169e18f413787b28adf069c396455b88de17ec5e98a0905aa1e022a5c4290c19151e0cf85470b8616fc11c85910b6e0b3411782690b8211bc2d584590bf217ec65d854b0eb21e345d0825d17061fac2d085a7028633922a5ccbb1926247436e86d90e861d5c5c184370842050c672859f0afa12fc27a81d90e89151e1178269033e05bc3a587b5100e1ecc21b826f1991129608a810d0ead11fe0038c22853f30745f8419f8b861eac1178269033e170c14f874f087e05b4243846b0bf21f1c63f87c504de1a4424e8dc50f7e0ec41de8c690f850a7e0b685c3094a20143488b3d0f8d067e0cf85c30f8d067e11785b70b860b343c1819f053e069c397429f845e170c6fc874e833f16fc2e1846f0bf608e45e98a09033e27f43a7813505063292117c75f045e1cfc21f85910ec21b842e187650dbe16dc16682690b7e170414e85d10b5215942fc877108f22d443608697047211e41158a9d1542152c251422f84d216fc2e085b70b8616ac0a48761059a1b7c3b286e108fe08e414f822b0ba22a743b884310bf208bc550447f8ec216dc2e182cd04d21d943b884310dc21b7c2c881490b7e17042d58459187211fc2b2876f086e16a45b28ce70ba22c84519425d85260972088c1110edd133e0b88b7e84d316dc3b9854704d204fc2db846f0bf6067c0d3873a84d316dc3c784cf0b6e170c2d582690f91151e2a384cf0b6e37e43f845478b6e1d6a134c2d504d22bca175c2eb15b605443f444cf8b6e1eda117c54b0a8e08ba0b0cba302c10d960ab8c0084df121c2d58459100a2c8c0c18bdd0b9909a6320865a847b0f7c11e425d84562a3212bc2dd18b106de2d281ea83630a64687402d805a07f40138cc104de06c426885110bcd06c6103802d04ae06c2001c051000500b612e802d04ae06dc46242658416230212ec409005a09c420a825c805b07f401383dd04d2133c4d4827104ca35241058409082e0594051836507b220cc40488cf113a236445683e302961d240f0802c899f09a412b82f991821524462426983fa009c50d835f192a0c342768d4904ae0f642f085d910ea200441788c51192008c0ea804f0c9a193c331861905f209a21edc511122906c60d8886a86cb11941ec8455165e2c6419b8392861b06f41ee83db0a22137425f425786ca07f401382570426081c426425786ca0c340fe802704ae081c42b425784de095c1038853051a085c42f436583fa009c10b836484d3019413488b886cb0d94132825903fa009c1098897116a0a3443a436583fa009c18683dd06ca229c45289a90426224c146887286cb07f410b8026861b07f4013821703fa009c186820b06ca0f741428289116a26a444d436586ca084c43a4365842621e42f08c94861b) (ReplayFast.packedGroup 6 0x348a315c93d040e2782314c38515f5169e18886128b2732bc4db40fb81f61ed224ac20b12750e5e599853481f70bac3f9810d052612543c6873905a20b2c0a485dd0bc60e5c2d380fb0fd610b41ea84950f1a04e42c58493173218a43158b450cfe20141878bb702fe1a1c05487e50c421f7207dc10d052612543c6814901f50e5e16885e30bc21774165817709361fcc2de864b025a20b44e284710a4e1f741a983550fca14f44e385451466164c27583968c970b442f185dd059605dc24d84370c9633941558a2e8c970b2c16885bd0bba178424583d90c962d941bb8200892b0b6c24a436b840e1eea175c2eb0f1a1ed43f98b4306d61faa5a1c2eb0f1a180c3f98b43170d18961e483531aee0fc2175c7590fe61ed41758bc90c4a1f1a4a8c951049625b260dc0ff19e930665f387b6979b149429387de95f72c9429946518ca2063224ac13702da125457d84431799304e5c387b2968704240b68c0f168618bc5db4c0f85b6353a1b5c16d06d530066e387c281870eec06143a1874210925facb450d0d2f562918752945f050c0b98b828b070d4c1e480cb17a914765178597091a2bbc62b8d5f0a3a160a12bc17704ad2fc60fd81fd13c2320c49e49fd82ae369a4cccb6f16350e7629e839c928f0bc41f3447d821e11f203ac1a700e906c62bf81b08a3b171c28e46e78416251a262c0db18d90bde26282f68d4b331c4cc465f85221b9a10ac215197119362e189fc8b8b171432645ab8b1e16aa06cc0d9181d0f9e24083e6899300a4264443988721a92189c0430cbd0ba61748312956735ec61445d7883a2aca29bcd1d0bad089e29b827307dd075e0bc860519b6075c1134bdd98162dfa5ecc12706092f5651180ee97a71a446e24161827e069c5a48160978f2ddc2ff46e38786378c24246bb81061a82062c0c51ab90bfe1e182fe8d33159434c45738ae62e82184c29b087e160409289f713f6057c37183088d4b048c18246138ab2184c352844b0d7515f62b9857d17412f060d88bad991a2e863868dbc93d316445d743a985ba035c4f483a896db10dc2c08b6c96ff05dc16e8b7e96c31a245b78b61173716543864b8b886e160409289fb05362e2a184c3090b512e2e4fb8d0c96ff32d462c4b7987b21a242448b71961e30625b5c11d0246035259ac3b5166a33125abc3bd193e128a4f8c45b02d635f207dc0fb170d027e32a82c9013d0b16245857919c9027e2c0817707b2126c2de809f091630dc1c28afe84b7069c4f8409f8b7a05dc1648d5b0936122c0bb83d90b7a11c45c38c37008e15e421b82c91506315c08f8c77164a35cc5bd84bf063613e400f85a9013e096c1624b359892128a598c3a9028d18e629b863907dd2c360dd81bd043d2bce4d3860281f7339407d8a3295432c942984a97819e27a4310447d890211f2546c14719b512462488c62950f162c6424167821237c2035c14100d6059a541c5bd0b1e08cc2d54a7f891a2daa522cb7b0b51238e06b8e0283d706ec0dc81ea88fb238c23e4a3382ee0b745c14a2f8aee32322f3c1210bcd2896578823a910b0b8c5128ccd028e2212512c2e3175e035c21181a294130b8c11249fd85c205dc16349c1882e2b9a483c373070211c209ec011027a31d23f1c1bf0016006c0dc812b04f91c362a1814716ad1c2645d88bf0aa223022fac1150be91ae65db8d948d6b16442bf857516ae17fc11381d916ed188606786b48bdb031c02e45b385c230aa085c10b094d0bfe05482fe8a7317b4054852718cd0bf659188051ac905660b78484818710cc188853d0b16188205dc159018602ec39b89a70e1e1c2c3f78bc916221eca0acc0bb02b21e2c3f68c430b66326c6ca41598c0205620bdc45908d60e3a0acc78b07fe1fba061c0bb0eae030c59e86911646180435c87ec81871d5c05d8bd10fdd02ee3b780bb0f890286055835702f6030c05040bb85fa02ec3c589f50e6d044e27f8df4817b135c0ac40bb85fa1f6c09d816d08f627043f68a090b220b7c6de85430fc60ef42518af50d1e1a4405e80bb0ce62014591811313fa1e7a089c7370fda1c3438481490f66060c089810b0a72185467082d104a61e7c031829d00fe241a4e0c9c108f6162c6768c85085e14ec3e883c70a7a1f8a504c7ef16f21fb24e1c3af028d1e4e1a98543187e36f2360cbc10d810e761de839c85fb0bf44e187570f261f124fcc5910bfd1e4e3ed876f0f2605dc3f682dd170627e45044a2381562f1a504c17705ba2e0c21184110e161c3c3f7859716e614fc5aa8c8d16ae06c43cf49f988422cf43478b450b1616b42f6853b0d0e325c3f147938ede1fb44fc87930f3e2cf43488b230d1e19cc3f789fd8b2e170c387870b0b220a642ff853b0a8614fc3f18b55166e2dc43e8479385a60b7c3c949f988361e2a4f4c42118491e4e5df879293a716b46ca42fd8fb6270c3b787570f8a0b2417e89c18c021fba17ecb3d0d1e106c2c585bd168a19cc246870b0e1e1e2c0bb82dd1706104420b8421028a050c62783f118520d243f189c1148a02e43e88c2b05fa01e45f749c38ede1d5c59e86930c5a37b43d949c18a7a34624dac35d056918865cd84470c41158624d823b046e36c42b08e10894b1d843a587af0f6a1eb46c587b282231294088873e92b70a4c3a2460b81960d4c49942018c1629dc4ad82011485))) (q (ReplayFast.packedGroup 6 0x9a60b68cd70d2220145e28be50212383c05d425f9bba359a038c0710c0507ae3a987e30ea1054e4fa873c80e301c43f88771090e0b3c03883970e26054c2c8829b087e16a42bf811a82a701c43f884f70a4a16443898dbd023614ec2a184ff0fca15643e9407180e2054c3d14071872e0a6c038847903d61bac36f816d0c6e1c0c4fb870b04be2bac2b2869104d2172a0f5c2cf02a607aa12fc5250c6e140c48180ba83d716441cb829b087e01c46de811b0a8615fc05e85a918e613fc3e7877f0ebe11e42518691100a05b40c281830146042413e82ad145905ae2148d3082a70e5c14b81530da601fc0f541538b220e5c21f81b1059e046e2c88ba10aea2eb2038c2e3072e10fc2c8829b023616a42bf857517f6054c0388ba10f2d046e1cb8c8b17f6054c038813f053610fc0b581650242046c62c81770f2d05ae1cb8bfb00e204fc2c8829b087e1e5c5b98c25043231cc13880d9145901c65fd8397191610fc09f85e700e21f1c37285c316fd054e0df81bd02d501c61cb843f027e179c5fd8c8b0b220a6c17181530b5209cc12f80711806112c70d816b8c9a1bea0a9c41f05c610fc09f85e70b2206c438f8c8b093214146d283d302a60424139811b02d61b7c5d6876482d711ec2518691100a060c0b586d318b1054e28284fb053638145a680711a6e0c840a988cd10ee0a244544609887e16a42b28c38889706f43048514872f0e5c3d0839708961d1231bc52501520f0c31b444b8ca21a943b9878f167a1a44402844a8d4b0e5c3af86510862359c3488b23100a11e40d483970d7210dc3528d95089e2edc0c281090146383c29a88788ca30e5c32887448e8f0f141de87470ea119461cb87a30ca20e5c3af8591072e2cf435c86910b0210dc17e85a917c21ff6707879a8fc7127c39183bd0e8f2e4c3aa4651872e1d141cb87a3072e19443af86b9967a1a444028b2305fa02ec08786b88ca316045fd8591175e194436f87650eda2eb45b984ff0d1214ec3b483b30ed519462c88baf028e0b8c21b858108f20e5c24c8b3d0d2220144f882cf05fa170c6468597196a2de43cd45a788622cf434888050b4d172e0df81b904f9169e11784338a5202ea1cbc3970eb21fc43b885a70f1a0b3c21985650b02172c3f5443382da121c09c859105322cdc3e984330fc61fac1ea810f0ffa2d743a38bc50ca21f74145862f01722e7c3c987e48fc732342c88713086e1afe0d88ba08b4f0e5c3f88771090e16443ac87130b4e15942ba857f0b021fac1f4867b0d7e2d445d087c68b4f2f0416745598776169a294c16f135d0e5e5fd83970eb61f243b98b3d0d22201433c844b0f1e2f042b2858107d21fb2225c16d17ca26bc24281090fda383c3ef439797f616441cb874f0db2112c2ba857f1741112e39f84790b220a6459b88cb0ea233ac21785250d1e1a4429487230ce62c8c3a985cf089636f46d7853b1ae90e5e2c882cf072e15942ba857f0b022e8438587070dbd0e5e1678bc1035210c423c859105322cdc6de85430f9e127c34a86a7028e170c24c8559081210dc2d187e3175a07141cb8737086211e424f86911646201429285cf0e4a113c4d74397970207b40f9821300ee21ec49b8605072d15662c88dbd0a760a640d885a9175a13dc0de805b0ab12f0616f85c30b2205dc5198cb508222f02465c59105322cdc1e28750865f10dc197863c80f701ec025426796ea099c361468188f237041de88ca8a5314a40548487093e1a443378b2318ce32da241c4830d0130a60518c910309303e6e18b3c8ffb05b423e465182da1942230c109170e04421f0c3e1021e1ff2138c27108c1110e2218c0e97972f2c0c44b0b885a043c0a643ed966e14141f68b0a98470a4c3d846e989261ba260eca230721293e202874e9403293c500825513b92f565ea875a982b0b5c3a74bb585b61e3a5ccc21919a12d963a982270ea12d7609b816d16b92d0e17886b78cde2c8c35b4b3187861cca587c18b03511fde09b843118290cb619687f6943f047c35742f780520bda486c103046d1fde564890d06562b0233bc7f70ced27460fe8978939b050c6f442ed85da0bbc59849cb90b6081c40c4981812230ba495c92b12ee0f8c4c049c79a122bbc05949c3835628424d8c1a9142102be002800f015d26ae04a8c989277116c50f490b886e10ec58c48e788b230d23fec1110e95151e26b8b2a897312e4177870d0ff910966838238865b1094561832d121510961938329121d05761ec854682a705740a984249193126c70a489998160692418c04100920e52416c02d103120ae46488b907c620ba3fec2ed13851fee0de8b0f0a311fe60738a108f77136c61d46778ff21fec1e087fc85470a8c238464b8a461f722c9c4ad096a14c2175c82b03f619da02ac7b50c0603ec175814900aa04b423f83d9091630dc2bc843716b6011c6738dcf1132164c57f85e90a32289a314c05b1421164e2e984db0c51015617580fb0c061ce4086882f10622e1c3f585930bbe174c2ec805519062b9c4d589bd109a07ec11b89b704760ae45998cbc80ab1e842c987f3176a02a410381fd0fba26ac4db852b16b632a44e58a7f00ee1f94473853d13a2151410984fb136201544e64593939e192c104820b03fe12344d585931769192e4e78209041607fc4d58bb5136e01043a4809515fe) (q (ReplayFast.packedGroup 6 0xa6424d848f0d1e1a4434988050cde19e4335862d072e1bf437d87cb0272162c0bf87c507b2122c5c38437024e047c04782cf054e02dc05442cf8af60a642dc85bb05a217440e28a44815330dc178851f059e1f041e180a906d10b3e21b848b1ae630dc1ec86fb0dfa36fc1ba852b07121efc5838b7b078a0cbc18788c882ff043c1f38325029a0bc457b87be826b04d43f68c0f0f8904d659e8691164620140878529176e36543e44067859e05fc2de8177003228cc21181350822356c300809f0af61d1400c817705ba01c459e86930c5a1a4433c868f0862123c37887a50f3e162c651832505221e6403385a882ff0b3c0bf82e98e9e05bc23d86010af61d7460a85b5149e162c36486cf0bde201434b81eb08521d5c5c387190d9905fe0bf8796859f0b3c1718602859f1e8c3a28b3d0d220bf4167829105d228cc09a8683194604243fe80ba85d30a4459e869105fa0e6464e8581086e04245b7879a859f1d1400c8b3d0d220bf4517879b059e28cc6bd8411084605143018dbd175e0ba408d8147035e15fc05e8a230b5231cc35142cf803210c46b38691164633842b28399086e1a245ec839f039a0b3c2d4855f08490e7e21b80190d120fbc5ec8507039a0b3c25984248733169c3cb432183b2084c5e342e9972e2e64161411388c6044a168c0191a0d0b3e00c88e8859b006429b42cb81ba260207dc01901f502be30580ae85932e5443f42a780322eaa13fc01904fd09ee00c827a850300641404279803209e213bc01904ed0a9600c82d084e70064165426980320b32133c3890f7508b62dc85aa844f006468e4221803234ca0ebc019165106b600c81ac8323253409441898442075a0c3cb0d0d6905c60368bf6802b0054426413d87be04f20b3c0191111044e1ef866681af09443c440d588ee2cd2065ccb1109d030e2e285d10b51023e06b814701a901c62e38c7880cf13e408940198032019c3b8403d86a60f2406583f102ea05cc01e801e80cf01c430080710032019c5ca87eb09020f5416487c702de1fcc24985b5011e1f7405481590a4e18bc31a84910cd219c43f2834910fa1f4c6538738811f006439c8067011e006403882c90f8e1fcc2da8267170a1e343f2853d073d023e00c873900e200643e982c90f8e1fcc2da8067172a1fac240808f0f1a0b3c1cf8171030d023e00c80670e261c54588406780e2180403880190eb20b243e387f30b6a019c3ee81590c5e2c4c5a28c3d0f1a023c3e98739019a3644390408f80e20b2400c87c702b218d4338852701521d640b7847d07821fac1b482f1186d019e03882c900321f1c3ac816f00ce06bc04782270fd62f1442e86330aca19ec1f382f10c8a1e82047c067035e00643f987d300e2123416480190f8e16d43ac87130e2a178404787eb170e047c19080c280cf01c400c87f30eb20b243e3873902ce1e341678c3d0c861b442da85f100ce061e29d819082cf00643f9801900e20b243e380cd0eb205bc0b387eb170e04240c38bcb0fb9061e0388b87023e0b2424580190eb21f1c2da87130e2a089c3e981870187030c3f2418787920c846ab80f082cf01c416480190f8e023e087842d09020f5416b85b5092605bc38884050dd21b2440286590cf219b40c48187054e0a941f483e70692142404787dd014608b417884cb091a0e3c1748d86803301c4300807102ce00645ca876f08ea10a4164876505b21dd200cc16700e209a43b582c9003218043ba401988ee0f0c00c876484d310040b3877500e20b240b3876504d21dbc1138769179e0302134c07102ce1cfc21882c90eca11d416c416782ce11ec03882c904e61e0c0b682690dc61f02134c16700e20b243c18269172a1f14575868f1626180436287ca84d30d7c0b3807105921e0c23d82690e9d09ce038816702de09cc5ca8399080e0ffc30087e108061fba203c7870f16100e1e18cee873309cc0388601172a0d7c05d816715d60e643478ae90f210e660388b9506be02ec214847b05b109ce038816702fe1d0c1ff86010eb905fe59e8b05072d059e038817f0592059c3978071059209ca0b3c16702fe01c45ca847b0e6e0e64200c60100e10e6621482d90e79059e038817f172a099c0b581a702de04fc23d84a10d2220140b38182872f05bc23d815903062f0c219417f80e20b240bf8601073105fe038817f05920e5c397417f80e20b243008399019a11ec200842f09421a4c316866b0d2219e4402868f168a19cc038848f05920e5c37d86fd0e9e0f145d9858b02721f0c19287c5170e100c084811f00be05fc2c18d8c864b0f5408783e70cfe0c940a6440180e20b24300840107330e643e5440180e20b2420083970e9e2cf43488805080e2e1c6df81090cca1f02203cb3d0d2219e4038857b05921e5c3e289470c890e5e5e88396880301c423d82c90ea21efc21882d8873305bc23d875d167a1a44402852903062f0c3f743338b6a0f1424e85ef0d261624200866b06650e5e038858b05921d3c2da8c1502de11ec2f78a4f0d921b3c402869703d610a43ab8b870e322d920f5ccf103d50c861a983c91ad2032c51142d9982210120b8c42b02e10b3e16c878c82e304ec2c583d5092605c4603429786220cba13ec9f504e71bec37e8b1084e3195c30b41919b421f920b8c13b07aa05c42158311080e114431f83990321) (ReplayFast.packedGroup 6 0x19e128899480af01a402b806700fa01d40bb80a7186e2e1c32a8601008e047438d80890e79029e033805700d201f403a813f093611ec301859117c616cc5b9815d017214ec1d2830f16ae1cd203ec06700d201f4053860102a5029e03e806900ae18043e5407d80ce01a402b80750c0616445f185b30e6e1cec2fa872d00322bf203ac72f134e1f2a034c06700fa2fb403485bd02ee0b744718cb500e901f603485eb00ce029c03e40a9822a3032053c9f50da501d65f6806900ce051c09f8c37170e011c08e825680d3015c37d85eb0c061bf4033813f08f61cbc03e81a716922e1c08e812300ea096c5b5801f174611b405387c3063a350c03440a7834e04fc5a4858b0df61bf403a82d3170e0474091801f0d0a0f6421f80a70b3a0c6a053c5eb0f7e10bc1dc8dc7168d01f6033807d11c601f403380a70e6e1cd470180b91695029e03e89f500cd01f6033843f00fa015c09f847b0dfa1cbc3e287ab034e045412d845b08d211bc0b981610262029c067803d023e1efa053c58b08521f0c05387bf1bfe1f0462d868f0cea2d141698c010be5029e689808f8d1e19cc5a28bb2811304fc0d3829e80fb180c2e4805700ce11ec13e872f1b46162c03e8429169614f41de80b9168e0b4c615407d91c61cd2038c125053616044fd89f716360a0202bc0a70112180403e80570b2205bc033813f0e5a1cec03887370c721a7439981270e6901f6300847b1b4a128c3488b231b821cea02bc067027e16440b78b8b0216015c033813f1c0a01f414d865b04422b6c3008591171610fc39b842905c6145404780d307be232419a86090e75015e033813f0b222e2c0b7810b00ce04fc2c88b8b0c020a6c21f82a109363814110833b00ae15942bf857508f636940b5849f0d222c8c5fe8679100a05bc39b818501460f9415b87df05c62ebc38685ff07a605ea02bce05053610fc14085a903d2015a044c0a702de11ec07c860301522e1c0848089030502a60b7847b01521cdc214811505b21ee207cc0a701f2180a085c10901510226044862e811f126c690808f1c360694234831a81f3019c5ca873715d61a3c044cb45011103560df81b904f102a623d818302661cda044c4050e79015e14d843f1c0a0a0413d803b0112004411f83dd0b1e015a053c067134e029c1508067015206e425d871b17921bd414d857b05a102a60538067027e069c23d8e13015203545e487a481ab1ee4202858b05ae16d436785ef0d2e1eb406a87b1019f033c53340d587fa0ef41a58c890f5e36fc3d940a9887e069c184829b0af62c4438786c3188e1c74380842900be0b5c19940a795e6019a052c00500220642034c13f033a01a41a34067814a10c46fb8066814b0184391406780ce01843964071822a1902030c0611bf202942c88baf0db61b5c052859100c2019c0cf847b0eaa01c4300875b077a03540bb82e116e614ec1fd8dc50d1e1a443398805164603e43a98bd5015237843238b530d6e140c2d885af176e00bc05384c3062e0c5408540f9886e0f6436e86d909360d7c244847106920d5c0e08c5501721d443668af111320f3403c859f14c1035605286010eb61d3c3aa83bd1b863712038c061014a11ec0888757085218043ad856b161201c2030c0a500ce043c0bb80610bee1ec2030c067014a043c2c88b730a7618043db874b167a1a5435380f90f5e191c27b852307860b84348866f0d1e19cc23d80d500c20ecc1a58b5301721ecc3d68367061e3344612843705e2333c074833c81f3019c0528591021e2dcc29d86010f6e0b840bb819f093603e454b87b081f31d2c59e868f0ce60ef403087b307b210dc2448471069231541cd87ad061e0f341f782fb0d3d01863a58139167a1a4c31686910cf21a3c339869b08621bcc37b848f07c21c1c65183e70ad2159c0a68565052200a43ca8b370f5a0c9462a80610b1a0a1c226834d069e03e4253410f80ce1d2c09a87ab02de2cf43488805021d04d63d58b3d0d222c8c40287b717fa2d7c65f85a70aca04246d587ae824f120c1fc822e821f11ec0878182814b049c2188067167a1a4c3168135029e033459e86911646019c5e887ab146610440a189d30f6e04e437986f50df21bdc59e86930c5a10c40878c9d029a1e5402f80a51846160c5f982c5094902962188b3d0d2618b409c814d193a162c34888050d1e2d14339847b091e0ef429e839d17661a1c5a3844f089219fc18b81811bae0a0c01180a50c3e1852087c109021e304a09ac14f0f71049e033874b0eba2f243a78a330842049c23081350eaa188417f8752826b11ec1de84a30d1e1a445a28805176e1a1a093c47b0eb616b405487470c4237143aa8bf50d1d047e60687c081531d6c5ea87530b9e0f0c3604071893a07aa033c01900ce02a416e8a331af61044211807109e208cc35f40718152019c51984230842104400c82dd1af628bc0bb8071023e0bbc00681470dba1c7404783a9075e162c59e8c2b07620f2429d868f0d221c145a2866f0a71047e14c80c30af6180a054c067015218042c88baf023e2cf4349866b0d2220142188591053204d42c08e0b0f9e049c3e487c30f7e0bf4188832f0f81049e2188c0f02b21f9c3ea82970fbd047e2c88baf028e180414c82e30e9e1d6c3aa87230d02033421781871c161d42054c0670c060ba459e84310af6))))) (q (q (q (ReplayFast.packedGroup 6 0xa92007c0cd001e02ac0ba8da9042e0d1a030c4dd0c4501560bb82dd198500f601e806100ae1e840e1805480c3180c01e8061009230dc0208a7f013e05ac3b887750eda1da40478c88813f027c3bd83bb0ef1027e1e283bd0eed0186301803d009230dc0208a7f007601140048007000a12340dc83cd16ea1134197838f068213741a484f90a0a130419d81cb061e2a0c030805702d61f1c3ac87f307aa10b4374403d8c0600f41e6843b013e15ec07c8b1701060a6436340f9879a027c2bd81b901f21914681409f96b61aec0e4406182d61d943b887750eda11d41fe403d813e12340dc803d01f207245ef806106ae02ac1ca406180c21c7c1d4848280c3123403040f9891a00642bd80618bd22f5c05288e701ba039c05583a9033900f604f8c37037213746a9852b0bb2174c65481cd07c20a640ae803d06f20d5c1b88061003e0ee406380ee80c306e465484dd039a14ac1f0829902ba00f41ab83a906a60dc41bc83a7046a0e6422080f91466109c58a817f02121aa40dc83a909ba073402f80df02e211e4169853b062e05ac03087710f8e1d6409c848102de2462030c06108ea32b43ba417f885605ae3b780570fd500f6246849b007a11c40ba8173003d057620483dd089100f614c83a70a56123424d8d0504f600f4238840b0186366201ec0c70022003c234817703f208fc259803d032e337201ec03d0a8a358207cc41108da27ba04fc49b16320f642448603013e0d5c0ba84710ba60dbc0bf409f9632242c30184e30372126c1d4816b16b62c5c04f80f9059e08b4153833b0a560c7c0ae436f87b20dbc627837b121606e45ad8b17059e0a9a0b5c1b9163212241f48b5a82d305a42a9816a82bb0f840ae4483946609ca0ebc48d162e07340eb80a51a5111f605581751b5111e60ef836d04451186020803b01dd114602b87f0889f2d6c1c6438f893627ac0dc801f07ce0e3a226c46b08b201041c7c049071d0f9647b83e481a710dc2c080d304f60a0428280f8889728fc00f4449873211061f085a88867009c0fd885a85ef2a644808a63153a0bdc59386608857220449581fd136e0f8c53c44259256082c4e78ac507c62b5220fcacb04122922203ca110412278213cc20704f1064628b8334801b00340c84405801a2f7201ec00d00790c860068320859f003416740c3801a030a201c00d138d100600687fa87f7003431243f9801a22621fac00d0a390fc60068b70831300340c443e9801a2db20c3c00d030d0f9e0068a2282e300340b843e1801a2dea1dcc00d19b10ebe0068b5880df003403743a9801a302a1d3c00d16210e9600685d6873f00345594073801a01ca1cec00d1abd0e6e0068b90873300342e84397801a30c21bac00d1a2d0dae0068604834300340d04369801a2f6a1b3c00d16a90d3e0068ba2869b00345ce434b801a2dda1a3c00d0a290cee0068aee866b003425f401f801a007a199ca951072091c4dd432f801a3072192c92900e9011e094812d008e372218ec5e105490c6e210841117dd0c5e3e787d307761f92127c59118d5019e0338317049e223a18bca0704aa277a033c067134502a617f87a10f3e02a43cc42ff85fe1e8218acda50e710bfe05d82fd98fe1dfa177c2ed10ae22c4125889285db0bb43de886c85db090c12888a0854710fc2d4423d847a25d41258968847b090c128896e81af08f415140cb945a2ffc2f280cb01ae094c3d342e98416256216bc7ff059211fa162c2c50cf90a5614a82d71526093455d42d980321d3216bc29504a6091455542c5858a091c4c681fd15150b164b681fd14e10af610880ea852b27644df8247138909c61388294856f094c54a429f84a209544e2429790a207fc434428790c2218c238427d9982202a13cc2790412254213cc2091319097e429888706d625d4125894a84b728dc52b82471481095e4ae8966845f082c4aa41bb98be257a0c0c71303761c5c37a81bd037e0604375822f16761bec16f82a5057908be38981bb0e2e0604375871b17ce1b7a0ddc71303761c2c11786010e3508be36f842900ae342c37541bb83761b7c38980570dd615e4300825710221c6a0ddc6df0e26015c37586f50036002c0dd81bf025211840d4822f13360a344cb42579ae20fca117c6df0dea006c00581290db237cc2208717170e1c2a0a3c1bd037232ca052c45919a501d667b81c90082229200ec00d001e0292009c2eb1376093454a400d8daa051c00983c9097a003400e822e802701d438a80130e0a1b841e180570dda1804629422f824e0bb203ac60300ea1b52110c05b14222fc44f9421f86aa2c941c641eb823615fc05e828083830a4c66540c38532030a0d1c1af034506460fa8bdc82d305a40b541858a4e1f720c0c0570dbd05fe05583570add05ae4e4854f0aaa2b7a0b4c54d0aae2b720b0c8131aa9019e033899c82b3049c11240f984c603e20a9cb5b10c9053e218842f0e8104d62448302826714ec543412781a22a32062c0c5028e0f2c1d34075897a01d2092c4fb1b6d048e5068557141d047e02b8054822b36c4112821f09de34ec02c80111c51043e256823a8217339c0b48ce481a70a04069827a81f309844cc83f480eb051c068807481a7098470c40cf8a16289a053c5030aca04245a183f4811330e434c825e80fb04244104075895e12e2034c019114d) (q (ReplayFast.packedGroup 6 0x22e445f8897104621d401982e701ee023400184e687ff0ffc04f4427988213d21ffc3ff07e9106620284090826167c1a1440587fa027c00c882b080a0e9c073883e880b0f6439b43ff810a32ba1fec09f07eb0064416409f882a102404f840908260d0c2828b88875320cc46c824d113903b60d788450aa6210a042c41308120e9c1e683a907ea2ca464084d7068602140d780ec87eb0ea4232841308aa10241ca8ca919ee00ec6d643a9874e0f34232841308aa10241fa839509ba0ff41a18d45010a0ea21fec019078e009c27c830c87eb0e9c1c18019079a26ac18e43ef878e009a1eac817102a0a1440743c783fa20621e1c1af107d0ea60d7803b08ca11540768395107e006465443a78826102419f8d4906790e76170803c81db03b41ce8c83003220fa076c835107e01f41138273054a03b441282ad04aa016c42485e510890e764d5805b10890e464bd854d12fd0e3e518885500390e364e88a7a820b041407e827a86e732a4227436f86ce2c9455085330ba62cca1b3c5df071614d21aec3df01fa0e121abc05b1a29017620b841307be01720e4c59b0ad9043e26e8045039900260e481cb0012043a0afc037007e057a1a5c0b90fed0d261098a26865f0d746718a26864b11dc67942b389760aca0aec0d502b9027e12b809e801b06f40064191837a0642165c0410595035606a8180802b0f7c00a431d804e0c3e0ff88c0825704ac13f405d80ba007a176c2611a810b3659f8b1509561062159c3670b890a46488820911e9099e02b875e83670c3c55340658366193c30c804f06560192117c5dd054906ee2c98ad91b65045e0ff822f0376258c08b88de84b705dc139419189d6064212bc1e50d7902ce19285fa80731ce402b8724803b0a4400e823d0d1a02cc32f82a505221a3400e8039047a0bb432f824104e604b46e785bd186e122c1bb85e1134902ce0aa89dc803b0a4411e801d04b623cc51e868d0cbe02cc12b888304ce155451c4267859a0d7c1c48a35099600a419482f50cba186c026898f098a277212bc29104b6095c07782190a9e28ea059c2910d1a09041598c2d01661ffc23f809507de04d413389ba803b0a44120865f05da1a3400e82b3847a269418e865e803b060419780e7003a0acc3f482cd13750ace055838106e60e0c1f389bb01fa11c41598518865f30b405987ff08fe0df409a423d8486094414882ed0cbe08f4441820903f62aac5398be91ada2d041598b32864b122c4d4423d852208f218fc31f04a2090c451431f90de091c42a43159166092c42c423d840e08f2187c54d15510c162c8857c85ef1b2c0d542cf853a0a8a11ac155035d071e622877e815301f4054875e8343280432989a2833b0dfc359417f88ce36c4163417182fe05c418a417f87861ce20b8c171029e0f1c59841718fba0f1c0a7416b869a36f20a7c739077a1cd209cc07d18fe02ea07cc3c3077a1f62076c835104a092441d409f807602f40e8407d80fa00643da407d8032023c3dc80f900ae027c03e8c870f6501f603e859101f2015c04f816d08f603b400c86010f6e04e40c188050d22371426f83bd0f6104e608480190c021edc21b80ed02721ebc1e18145814e2f4a09cc59103021a242b98daa814f2c8c1e18523014d01f607c8057013e00643dc8139028a01f45c3414580321ecc3dc80f90852015c685809e827300643dc80f900ae306404f40f980321d82076c019027203e407687b907fe1d8209cc09f0032015c3b040f980321eaa076c60104d1027e00c8780801f0ea42f6801e800b003c01e854105c603340dc849b013e13740308cf70e1a0d2c0e6848d07ea0f7400280b712e1027e04f800f162e00f429f82e3019a04e40dc814501da02ac05683f908b611b407c40ed962e00f417180cd15e2269c02b88a507222c540fc83b1079a03e400380ed029e11cc24681cd0256127c2708691084a2c8c3be8dc10ecd051604f800f162e00f417180cd15e214fc4d3813900ae06e42e182c309e228cc0bf800d163a10440228425060a1dba007c03d011e06e4066803d05c614fc578814500c205c40bf82130a8204e402b800f008a012456c81750341003e01e859103720334171853f15e20514030817102fe084c2a089a70272015c0b580a1001e10440ce80bd0e1a07440ba859504c2383c7058b19034310943b7419d83ce079414c8bdf16b604a4356863d084a0bdc3b3822b0ec505ae0b581f882ff02ac0568b3f02d705dc1fc4139807a06e406682e3134e150429f8af1013e04e40a280610bf205c4109817502fe05ac05580ad080a2cfa0b5c8b505322d6c31e812d02d505fe3f88525157e0a245354175837213842d0859f06ce07c401d81d082e3229466e83e6828b00f42db848d0a8206e40a285e909c20e7438681d10e92157441888a509e22c520a2c03d091a0b8c0668af103720cec1ee85d90b2a0514654846106e215820a2c03d0b6e123417180cd15e206e424d81c307ea02dc23e8cdd003d04e601e8601013e00f417180cd15e204e419281cb021e13c209cc061162e027c01e82e3019a2bc429f8541134e06e42fe83670c7a04e407c845b170610440a283e7065e0f342a385a904d605ae21287ea82730b8c0dc846d06ae0fe402081c7114a2eb40fc40f9807a0b8c06681b910620e341ca80e70341027e01e808f8c02) (ReplayFast.packedGroup 6 0x168c2cf82290bc2178c2ea850500fa09cc15682a902862bb4612809f01b205940d780db0195036603e80d90195027e139849b013d050e13982af055a01f400c817f01fe058c023845f092e05840a183171c26039c14388ab040623520bfc05905ee2d320b1c273013f0abc1568162803b045428284fb0b4a167c114801d0032060403e868d05de019c15285e10bc61754116839904e6027c1588238813f00640c0847107e2146c1ac8677079e17ec04f414380fa06ac425883704a220f208ac11504e5047e00c890c822b16942cd85a30b3e08a400e8019011e354c30185e30baa050c08f811482c709a4516411584860abc15684eb022a107422e8161045e12d40bf816300b105fe00c86b0822b090c15482af055a00640bf824305520abc15684eb0032144c23883a30229090e63081910471050e04780190486047e08f875e827f050c09f826e8487023c30185d50bc6354c2d2859f045201f4121826504d6083411e8a5b0a922962135c265055a0abc516807d038e09a600c82271836099e1bb8c3684cb01f418f82ad04ca21a412888da84cb080c0ff8850840709441018890848708a42cf85a5011e354c301812b04860ab441c424380fa1a34084820b0aaa1e843af8de50efd08e641c807d041a2a52117c545092e0e842384229803a01f400c8035054a181c0e88c81045e1784003802f06a200ce14a820b0065071e15b82ea806700cc4934067863e099202cc07d0352019a00ec5a500fa134c26b8019095a08a435882ef0212135426884a90b46166c28084ff003a090c11c86ab0aaa099402c89db038e2a44133875f0f3203743cf82f305fd099e61b863d04d2180c26f83ce84cb0c5444a424380fa0074177810910b201644ed807d071e071e3d0875f01ba0a340e3401d85de083418f801d00b2090c1428a2084732ad41258a8e845312b426b84d3003201f434682390476099426882ad145a040c2d1850104ce08a40b2426780fa1a34156895b1071099626b84d100fa134c34682ad101228b2122c1ff145508361288247071d045e33e82c503fe21cc1744033806625bc12289748067094c126896880570a540f381dd022e00ac019891f15c229bc0328ad6822f275c4ea88eb09e626ca019c02b049a2a945538a6500ca2412017c01916b608bc03e802f022e21ac0ff89431306263401982530cfa095c472820d12ae019401a8986841b07740044117845e00bc00c8b5b00fa25944388925049a094c4ac867d04ae00240f381dd022d00be03e81fd041600ba04fc36504ca083404f402f84822a2c13389b91b7212b4663802f0cfa091c3588a70805f2d6c5428257005e23fa133c24116b62a14129824d14ee29c412b88ff001200be01781e703ba2a240328a5e84cb253c4c2820312c108061178749114906fe5178128825716f403e8019115e22b452185dd0bc62aec14f824b15260ab407f82af04020ddc0598cf5026a2b9200dc29b1c0a3524140400b853606fc005801b025508160dc81bd144d053e2ce840e828b1f9c1dd87d4817b0b7c00c8d7b0b22046c2bf84ab028a030c06e81450b22137c16f80191af6046c2bf81ab03520a6c59c80bd09fe134435180e7062e107a0a2c411087e28cc0d4405d8e4a00e4394816d0356053c39c872d028a1cbc26782d50e462d3c02e4145839e00e439487250b921ce410281cf029e00e42c887250e5205b439c872d0da604240a28737100e1c8c14d843f03d5053e0eb873b0e4a00e4394816d0e72152c59d87370e5e09940a2c73b0212073c2c884370e721b4c18284df16de053c0a2873284cb1ce401c8729039e1c9439d8205988a2f941698805049e1a442a1814f1b89075e30081cf80721ca439c872508f61cf42298a8702e314ec0b841b589321364550416b8b7a1462097cbb50fe903ee0de81f702d503de02081d681db0ab413940dd84ce1e82067c0d7057d02c64a1892e80a7014c39e409f945608144a740858a2e033a02ec3090e6d014e029807d0e4a015c02e87290e7631fc16d8c4d0e6d0176029872500ae2f9c39440538bd603ec393402d87ba0f7c11d83a88007000c00c8084800700b42cf802d013e02c400183d9165e119422a8b1700a601744d585d9072502c600183d9013e02c40e98708816300b400184e307ba0f642c3827507e9027e016808504ea000c1ec8b2f06fa0fd2042cb5b000500b604285a5000602141ec80b106720794590812f013e23440168555103a074c46b409f87b2000c0f28339164204bc04f85530aae234a058c00309c60f645978413082e10241a283cd01622c840e78e05078502c600183d9165e104c2048345079a0dec14e80ec813f074c1fa40858006347c1ee84e3162e13f402e830d03220be202ec3d9004e0c740e983c680a7104c20483cd1a8d000e0298003013e006402e810f04ca206202ec4150812027c001826b00ba104c1a1801900a60f1c0138261010a07140ef83d504ca109c186405d813e000c13a826b008a105426b8b370399014e0018045013e006404281b908261024029831d016202541d380dd01ca01741a1808d83c2207a029c003010a104c204805306860cf445b80e50162388a029c003021e02140dc84130812352401881e1067e286c16582228007027c2028263003210641ff802707fa0c3c0dc8053036a22346a481df105e))) (q (ReplayFast.packedGroup 6 0x59e07381638aae2b2a0b0c00902c2058a0b2c04f03a9058e004815101b6229456582190a9e2b4a0b0c0e1142105560748a1082a716945574151801228420a1c009136100e600480391385048e0048122805b0024016405d8c02017439d413f801233fa09cc009065904d6004809501260b942198b32826300241ee8433037a144419a412b8012122c445840b035a054c1724129801222ea08bc0e701fd04560d580fe809b00247188b5b1586320c5678117159204a408a80db01c62644196890f0052132468d804c825300246418e31159e07fc4d58a7c822f00247188c83159e07fc53e81171355047e0048a0e822f002471880e7141d04560048e311906283c2a98a108223002431440ff801223b2076c29b05450366004840681af002435140cf80122292043c0871771031e0948135026102ce58a8b5b10620e5404a8d22816306a401e81ae81530d54418409f8fce1f7c3f883b30fa9024659f86a2811f1d6c3c787f108361fd203ec74500cb1dfc3d2841b0f41016e0488c6d018e007a029c5550aa62b22023cacf0a9a2b4a019c91d12f500be1c881fd0a9a2a02016ca11041624f2015c51103c5009e5a082bb16650076237846308d2116c15c80b68033170c28c4013807632a2004c2a5005600242f085d50bc6177403e8019004e00b45168033003a004c69c81570936096c133812c803b17742f185d50bc200ac00e8009004e00b40198a95145a01f400c812b008e0bac12a806507e600bc0ad807d04aa28b404f83e300a606ac3c580e706821dbc3f587d102720efc02d8a5480a7069c047805280cb01f401585dd0bc200b400c8009145a178c2ea80270066011c175812b0352126c1bb83f70221011e0ab8b1e80672a54516807d01b20ccc41c812b01fe0944017c29706ed00b601580090bc2177403e8019005a00bc02381570065011e00c8b5b028500ce1648d85022d00be00c802d0bba178c5ad8273008a0b5c0768d7f003a1784004802b004e175461680ff098a039c07182c7006634e40f8821b02d100b600c85dd0bc61784004802b004e17540178b29008213140168033808209cc00c81810936096c5738d8f19320e741fc402d8bc600242ea80190302047c0d54027804e00cc00c830700fa07fc0164033804e01f45168a95044e0bac12a81ff10cd00ae2f085dd00fa00640158273055a00cc113830704f209f2019c009005609cc15585dd003200742f185d50bc200cc032804702a20ac46bf89fd042206940d5821302d2039c033c20b0a92154c4c4406584e60ac415582ad00fa0064023815502ae097c033888303e602cc06b8cfd06ee0d0400683030151011e00c81a9145e011c5194033801200ac13982ad0bc2178c2ee801d003200cc08a8d3902ae0194519403384e60aac156807d003235fc02280b113fa084c0d980cf02ae091c01940cf95c2153457140b1803206fc0d44033956e27f41098ab8805709cc00c80cf00fa17742f08161027e00cc12b8b5b07ee00740b180b100561e8406e879f05fa1d7a0b1c07d0416154c4b5892d049a262a09fc2b10556006406780090baa178c0c08095165201044d584c507f2047e0d483a50d95033e00485e10baa178c2ee80190302007403e8273055a0ac408f82090416209c41480cf06ee139402c81cf0aa615540738a52808f10440234065882204fa000c65d0c360002004c00900c9050e61b812c81af089c573803f120e0df4076405b86c20912004c2730bc61754004814301ae016c2ee801d00fa0ac40b189e5106a20dc0d085fb120e15444f141638012016c2f181630bc200645ad8c81195e12a425586490bc2007450c86010a89058e00485dd00fa01940b1805b012a30b464c81a082c701940a180090baa178c06bc01900b605841568b3f106e2c5406b40658bc221e40b2801d0bba178c2ea85e10012050c0b1807d00322d6c6bf816702c225044a28939127e091c24a825703ba2374032893482cf016c0044165841600220b1c20b019e016c03e8161128a24e4126892082c30ab416c40cf80fa00644a9880d04fa1b9c491824d019e25220a1c209001104ae1578272823f047c0958aab04922762095c255049626fa08fca59135a093451c411580fa17842ee889f04e604ac11e820d14b103b600c81771b9e0c0c3074009801217842ea85e30bba01f400c8a1d108e21144f38255049626844ff80ed0ab62b9c60d80ff123609cc1f5891681ff006460d8303163d00262f085e30bba007400c8b5b0012285c50a80ff140a07940ee88f100ca27b207fca1d00322d6c03e8253048e26844ff804501fe131a032c02900c900262f0801d142e0064004801916521af46638b5b0bc2177403e80b1022a047c27989ed005e08440b3872a823f2b5c4ea824d1549045648f88eb049a2412067c2ad162a033a081c2e3019a040c05e8cd08207040c14c801905c6180429f818705a212b42988a270d4602545be4103853200642c881c50c020b8c2a18005030e14bc70583cf0cee2f3456540fb88a6111422140cb8e7e015c3ac409f94a207fc5144059973603ea006ce07145e003200ec5a50b46167c114807d0032007404f82a50bc2178c2ea811f055a016409f80d880b3047c15782ad020601f402c80cb01b3071c41c40cb883a09a40a8855a80b300640238058813f0a9400e81150b4a) (q (ReplayFast.packedGroup 6 0x1a4090806b04dd022637787a10ebe03743bf80650e8a022c348880502da0224242879a81131e8c37787a10ebe03743bf80650e8a01f40458691100a10fc0b6847b0d161e642178183011204243cb83051b55022e575832501821e7c3cd872b0d161e6203ec07d0f4a01943a2875f01ba1dfc0b687a10dde022c1478be71a1603ec29d8b4f0f4610bc3cf8c37170e1e6418082fb023a031407c407d81ba1dfc3d087a5011605c407d40658ebe1e8459e86911646037403e879b021a019430085910f46137c65f879680fb052406e81370c0201f209bc10d0f421d7c06e877f0fee02e41a9813707921caa09bcc210c0504363d0810d076203743bf875f0e560d2c06e814903521d7c3bf816d0f4211ec61480f0821b1e740f587990ebe03743bf87a111fa1a4c3168691100a05b43958149035204dc10a879b029a06346928e0d021204343cf8e0f0f29063602f80dd0efe1d7c3d088fd0d1e2c4c0c680b9029206a45b3414d886211ec1988b0b029a0bc43cf810915b1085647e868f1626063405c8691100a1e74395835f042a0f3c62e41eb81ba1dfc3af87a111fa1a3c589818d01721a4c3168691100a1cac0a481a9026e10c421d81eb079a1e6c10a80a301d6017c19c8b0b029a1e7c0538c370f4508560b68d251c1a3784084879f170e1e8a0f5c0dd029206a40aa41cb88a21dca0e1c1a9052d06ee06d80fe82eb084c0f841418b2207aa092c76b00ae1f72033c141165900ae01581250056019c27081cb0af600ac64a859f01d900ae00f802b01ad019e0338125819e17642cf80cf00c200be0178032815306a41554067815213840a381250bb6180c64a859f0aea1c340338024824b02a42c081c304da13840a381250c0632542cc859f0236085458a8187072a0e4c107830b067207c2092c57b0153323c5ad8ad9191e2d6c0dd8175091a2f7c01d84e1028e17640548571066a1684092417597be001c2708587126212cc2c781f902ea180c1098dbc8377033c2ec81ba856312ac30842af962e30243318280855b108421184f480a70e6409283e105650026004805281230024048402f801200ba155c0091c490aa600483ee854b00246744033801200ca102c00904090a8e004838c853f002440d40858012021214bc0090c550a56004832e85230024148428d801210ca143c00908550a16004841e8503002421240558012015203ac00900e9051e004814682170024085427f8012272a13ec00911690976004825c84f300242784275801232aa139c009122909c600482c284df00241cf426b801226f2134c00915f9099e0048afe84cb002416042618012352a12fc00905c9096e0048a4a84b300244bd4257801222fa12ac00912ed094e0048a7884a30024505424d80122b02125c0091171092600485e8848f0024563424580122312121c009159908f6004891284730024568422f801225fa114c0091561089e0048a1284430024536421b8012231a106c009148d080e00488f483d300244cf41e380122a6a0eec0091179075e0048abc83ab002440041c9801221020e3c009100506fe0048a68836700244bc41ab801223820d2c00911dd06860048aac8317002453d417f801227ca0bbc00914b905ce0048a7c82d3002447d41678416009209ac00903fe29d2076c025010f154c04340d5804a00241058978818f149401240878012082c4bd4015808a0b5c691400b818e15ec01a852d0ba6002c00a801e801700240058cb2803f0024659400b818e15ec01a8389186e007c00580d4803f00d41c180c70af614b429583e1010e007c0768135035e03fa09ac00902ce0f9a00fc009018e00d404383830ba615ec2d28281007e04d400f8167815e0c5c48a40878a5614b41f08389186e0e0c2e9857b035a123404385a509f20a0419d8c33007e0f745738072810f10ec07685a906820cf414c8037010e02ac4844015835a0f7c00a836e82c70f7c0b9836e82c3002456441518fa6015c3b4414380ae1f9200ac1ad01fa005413f40c7801232cc0048a270012075c0568151030214b42ec85d307060e241728433122a0dbc0a183e7018e02bc1eb83170b4a34aa0aac0091419054e0048cb30706289a0a8c72d001232cc5138383122a1ed41e283bd01fe1eb43d880db1605050e004801501fa26f205fc0090441022e3af8a870f4901460048a02808f002441f40398ec2015c3da4027803a009a012c025007100d60048a26804b00240128ad3006a1a8c2a787f9159500d6004803514d600240b0899300a200945698d270c9e186430e854f008e2b2c05f881f02aa022a05fc009159607a43fc808b801224440b0899312fa03ac0458aa3017e052458740358012009402380091182230c0f084d709da141c21d81c8804b00240128a6b006a050c0f08547001210ec46088c30391050e0048acf004a29ac0a8821302ce229201ac009004a0d245354025801228440048143004a039c35188a5042e2afc1468289153e2abc12c8034804b00240a18161004a03bc6a486a2804b00940048a27042e2afc0a1828902a5009600480e31222050c0b0899300a238c44678241155e058c4e7814b004a018e138806282c700241308dd2828700245088009159e050c48880e902c5050e00481611326139c327861d0c320144508816912fa022c55180bf0292062c0a141698012) (ReplayFast.packedGroup 6 0x540178337010d00be00180cf004a0174077801b843204da00ac00301ae2c6c58c848916b600ac5d8802d000f02c400281a88007000c00f80070036354400d807100060054019807b0656015200dc003000e01741e6801f09ba31040178015813a001c001805d002a038415540158006007c5c784dd002a2cac1114015800e000c00f8b8f002a137402e84fb0c02088c28585450792310200ac0070006007c26e82a9053e01740a3853518e62da45f5859306fe0f2428682b1164a180c0f0859b0b4627e408982230132066c5d0817c800f000c14f801f00ba051c07780f5000e005400d8b1700922d6c0f38075163202245b4850d01a60d740934089803e022404dc0050079022600f8b19059206a203ac01b0006001c00f8505162d006e0018007002a017407a80ef003e022400d807118e605ec30185a50d4213044fc810f081a066200dc05d002a000c0448071000e03d418d85050bb2007c03a810f0c02006c01e81a8802b005429a4089854601ec1948055835607f40b44015800e2d8c00182a3002a01540388089065201ee12a81fd04a5015600a800716c6000c151801f00aa01d408786af0b3e0a1c3ed80cb0a9e0a8a02ac505000d0056001805d01de007c0a3804916b62c6c5978a1f024d001e00180330aae0a8a001c05d0a220054003803901de136c108809b019214cc6da836d02d6000c00e80bd035a2d6a001c00304fd00760a38385017a01241b54007802a144402e8147003a0dfc1bd8371079a00ac038805509ba32542e9807b000e313c03283e1059e06a40a1400789ba14440fc80b7000e06b40e8407b83aa092c195825680ab017400e802b079a005413f80550c0616440328005059e070a02ac26106e20dec1bf85d3016e067415a8c4f017a01940e182bd042607cc0c4815700f5007650d85350bbe098413f85d3016e005465e80bd00ca083c0f9829d0532070c517823b00a90056288801509a214cc0d58207040601740a3802b00ca071c28884d10a662da424681d50ba602dc28283e10b46030c1cc856316b6007453f819d062e008200ac01500e20276282806480470f34299401580ba008c07780eb0a222da42e984d10a6600ac1b881470b4a168c06681f9013a019427d815d072e126c20e81ad04c206a400a86ca819b13440a3851107c214cc0158b69091a01941cc84fb02ba030c6308c4f003a06a41cd841d04c23504365402380ba0c8c0b780f5019a0864068821103520c5c0a481bf048606cc011816482df017404d836d09a214440a380e116d214cc246816b06e200ac032839909f6318400e81c907350546246816b0491013603281ef03e20a64026414f83fe154c0b9404d808232a40268553004905362a485530471050e0d2811f065609420a0c20b035503ae075805c826f15542a48242825b0ca410641218b4a2be208ec00504e904665f480b506ce14d4086c25f051a174c573410382aa0944193811e81bb273422540cb848e0d8c117405d80ba073a062c34d1759030610181fb02d102f60f78064814f03f4619408b83520362044c54f0479015e21d8a4c80070f640018b1880a301fc628814f053a0fb201cc139068201c2002c05705420b8c0028089007201444d380cb145e08dc12e4051811200e405384f700ae27a418b8005054201440608dd91671022603880a701ba13dc02b8601039627a418b800501161c4c2c882e30542126405e83d3011203040d08289037e0764062823f145e10fc09e40c58b2216fc2ba85ff059e16a410e8411034502f61718103017a16fc4fc40c193d20f4c06081a0817b164417180cd020628245de8187017a0c82060c9e907a6022414181e2814f015c0388601039627a418b808b0ee205bc24387130b22029c18882e30542030401c819f0bfe14ec309864b12e61fac21b83af16c1030630081cb00e2015c4f48317000a022c3b88487014e0c4417182a10a4a009430985930a7627e422c846708de17040da811905a1022e4f480a7085e1a02002c005053a0192002c9e9062e0b8c02b82a1145e00140328299007208dc045400593d2015c15083cf07a6001414c8064800b0b8c5178591030200e40cf82370bfe16845cd80050d1204b41354051819606bc1498050817b0714168408b8456078a02bc0570115029e0a1876c811718040e5405780ae1f1c04580a705c209e42e480cd1ad602f42928a250b260092053c7c700af015c3b2859104d20b846688af104f2172405e823b0b26031a044c59105c60222045c59105c209c46ce85b281132ebc1e981d680fb0b8c4fc40718dfe01c403e87d70ea205443c287d3086231ba03ec60102a206a43a8807d0faa1da40a8878501122f9c3eb40898ed21f4c0a887850faa2efc169824f0a8614fc18b8525004a055408c8b8d052d01f63ea81510f0a1d443e984cf0f7d01c60388b1302a21da43c286c500fa1f5a038c68f0c5e1f4c0a887690f0a11ec575816d09461f4439883171b120f640388489087202243ea8ba7170d02263d6876917ce2cec3eb87bf033e0fea03ec5910fa610fc0a887690f0a11ec62187bf09be180418b87d509461cc4348806b100a1eb42fa8be50fa2042405383051b561f32032c07d0c021cac3d186ef0f421d7c06e877f00ca1d1403e816d01121e7c214860d0f2a063c035c29b087e170c16f8141017a)))) (q (q (ReplayFast.packedGroup 6 0x4bc6858b4f01f610bc3f683b5005201c2017c77300ba009c3fa81cb0f1e0344017807102663572017c773004e1fd43f881cb1a5e1e3a014c68b0fbd009e3b987f1004e1edc0e5878f03821d6c014805d01020002014c7730fe2072c3c7847b00e210bc250868f1626310c3e4859702da2fe416980270f6e07043ad819f09321c5c2c8843f13f2137c09e853b00ba027c050834f0001009e02e877303961e3c01387f10e2e00a43ad8bbf0b2210ec16a87c9023606c40324029804e0eb43f387730fe211ec31d81cb0f1e1c5c621806b0f91009e038802706be1dcc3f883c508f610bc250868f0ce62c4c0e5878f02da1c5c09d8c4317f22bd43e482d301721e4c127805d0fce14ec62a8447173e0a2c08d806b0d121d6c65180ba804f1dcc3f8807108f610bc250868f1626072c3c7816d18862fe43e482d3049e14ec2a1809e804307944464011803e00440dd8026802300d425584b1026200bc24c8021004e1434042801f0446089450482df06ce0dbc573817d10be004408081db0d9600a40d480be805f009c01a850f010a12d425b84b1005e305c01a860304e60cec022402f804e045c00f4021805e03f40108035003e00bc1c5889a805f007c01f8027010a12dc25884ab006a049c0ac803109320b7c504802f0712054c1c580ab026205f410f402f896212dc25a802f0a6a00d2017c01f007e00bc01a4031803e00fc01a84b5096e12c4301802f86760462014c29904ed009e01a801f096a12c4201850d010a045403e8602804300d4286850f096212ac098825f08e100660f98064801f07b4032400781ae000e01a8007052202540018bb8800f017c000400381c60362000c0010032000c021838909b6074c00b80b517d2024c04b85350b9a0da4095400380ba00640008367000606e40208c8309ba06b401380e7007200c4046836f08de024c6c78021034e058c0078909000d008600c805d0002009c0738039000606e40188c83035a01041b384dd06de11bc6c7809308da023446780db00ca06a40a483a5005e0eac010807301fa2ea2010c3170042093412181bf00520592017c1b900c213ac19d802f05da08b2013c0190002000c64181ad09ba01040dc836700ba019401381a504a2011c1b7846f0126363c1c1803902aa233c194854f00e2089c27e831b00de01845d280a7005d009e1b3816300b603cc1c18b8d126602d42e989c101b9000e000805d000600e407380ff0002000c01c805d01ce02f410982a48007006401985d90ba600041b3805d00ca000c0de83db070600c401384e903ba153c10d4031825200c42a78244804f0de40568511168206f4268802716660ad41fd805917760622001c01909a200cc000805d051a097c005836f16c611b408b8033001609cc001807118d2011607c87dd076e1f92019c00100ca00645c680390d4214040388db5000500be2ec833b04f608cc42f4003818209cc001832903f6083200cc01900b9006e22f81ad06e500660128001002a00cc0248137001213ac00d80ad0156006426a8deb070e015c0178e31006a0214048821708020dd4085402f804a002409b84eb0a4a08141f48581015e00bc0a281ff008a062a00cc025002a002401980188037005401280010aaa006a024c001002a00cc0128205026e002427580190092189c26a859f005e180a024c015000200940048137040a07fc2aa8285031638c404a806b16f900be1b4802e808b145c5be80c5177500ce00a8065004a1414004401b804a0a140ff8caf0315005600a8025029a0004073804d0426044200ac001062600cc07380250a4e011400a889b179a34b4024401580020c4c01980ab079a0e0400d80350116005408e40498ea602d404a8035119e0d5a022c00100820362019c00101ce019401983cd00a100ce0008025006601340a68213029d00ce000831301ce081400d8035012a00cc0568381002a0e94090403381ce025405a85a502bd006e26b80011c62233c0128549003604d4114809503222df42cf859b0b89006e012854903fe135c0008e310032006c07380330296089c0f4817f0322145c647859b0b8a2cfa019c02503fe0004718824100ca078400c801b0066094c0228176806700942a480011c62090403281e10032006c019809516fa08841238045809e00a4031403389ae38c4467820503ee014a00dc00101ce069200cc025003215540104019804a01c41048019025a0a1200cc00100e200940ff8003012a019410288cf1c62135c09b851700a62df200ac01902d6180a001c2530652062a000c003002a0094292801b11ce00ac017863d0fe2000c01285250002149c0388015085e1dcc0e5878f0176312c0848280805f1234124401b800600942938125000600942938bcd000206140168071085e005406b878703520b243ed876b18fe312c3d781090af60a02000c00300ba000407780cf00360092000c00301ae00040178b8901d900be00180d7005e079c076402f80060094067850502ea0532000c05d079a000c0128527005e1f6c1d88323002a050406b803300020a0402281cd09ae021a000c00301ae0abc13e80250a4e14840a0856500021ea2019c0250a4e14841e683b10646035c322856504da09f40c2800187ca301401482f502960002017c003004a149c292805d079a005421a85811b921f7a00ac003004a) (q (ReplayFast.packedGroup 5 0x56002801504fe004c00f82610052174c05b802b079a07d41e58295003202f423881790a22008c26d89b5000e00841e881a7087a019c1378d39009500ae00a8005003e03bc10880bc80430054002801f0052004c130827f0ba602dc003852d09b600cc1a08ccf136a038461281c2802b001401480130ba601e4040801f04c209fc05b800d803e070c16e800c800b004c26e8005008e0002002c0070036004c26e8147000e00a4002829f05520054000803b1a8a01b401080a915f6064c0294021813602a200ac071002613741648057163204e2002c0070026000426e80570352001401e8a1a8027002c00a801301ae00840284017807e035a00ac00b01ae005c00380711636013c00a803f0099005619380148043020c0004013800e002c0678029049205ac00b8013003703a400040138026035200bc00b019e035c003802900560924133846b0b6e239c05988f9007a2c645ca81a8801700e4003c00b000e0442009c03106b60112003c00b0026001c65780d8800f00040058017000e004c05680ab040a03946a480f70772020c0ef811107be001c07b81c5035a0814014816b02a20a9c0248577191e010c166893b00d20fc408382170559005e00980ad001602ac00d801702a1006e009800b005200d41008b5b049200bc052401797be0362005c013000200b4055800b06da05ac00b83df02f2072459940178156005c1dc8064801700b4009852d0156000401b80e5002e00a4005888d1906006c01083b907be1764082836e805b004c0008037016a2fa40168d490042320c0d68093012e00a42e985d915ce102c266402d8052043200bc041002d004e009802c808f020c6a24013852e004c02380550555015e03f8d44802706b4009800080ab015414b85bd000207d426e8147007635140098cdf07720dac118826501e2067450d40558052174c05b4053832a065c1a340518af63402019c0d1079600ca024c26317bd010e58c858516b501060dc81bd001500ce18c8b01188210ec6b140298bbe122c2468033165e00a40208043009201c40268327009f059c12a404d82ce0962024c48d0052177c000805d08ae010c01680df183e0112021c5df091a00cc000805d195e038c0884041806600fe6a480008067177c02e803301ae00e607180008067177c06c403180e236241e087dc805300a405185df01ae122c2468b2f0052177c01880010bb600cc07480a3005900ce0518737050208d401640318bbe00a405180d4805f039400040298bbe12342458025030a149c09287870ed61f6c0b68630802b03540748014804f01743b981cb0f1e05b43f880270fea1c5c01787e7011e) (ReplayFast.packedGroup 3 0x1dc02e401d81c6017200dc0051b6900660028060802b00143114013800a14c2007c0050a6900361e680708017020c038400980fe0172003c0090049001602e8065000a00fc00980050016007c014826104fe174c05b8007036e004c005801f04c200a413f85d3016e001426885110a66051c10884ed01de0cd41b88c270459001e03f8077001900160038039000e006c0098005003e0984014827f0ba602dc00a807104b604fc1938019001e03bc10880d10192007433b401984aa081c106400f800e037c002813f002a007c00c800f04260c5c6cf80308033004c00f8261005209fc2e980b7000e056c006807700c9))) (q (ReplayFast.packedGroup 2 0x155c12d400b8006001c015801509b6000400e800a8023000c000813f003a048a005c0650206002a001c003007e1344009801b0021000e00b803f000500ae01585570a9e08e2015c1610a9a090a014c005004e14940108025038602a40028c94801b003402e400b80160172011c0e900b90086072805c803f) (q (ReplayFast.packedGroup 1 0x51c30180010006001c006811f0aa600941bd81430012007c44280288017002c0034001800e008c000400b80420002003c003000e00ac00c80110016) (ReplayFast.packedGroup 0 0xa009c000800f018d000600280650016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20766 : (runProg 6 (evenMask 217) (s20766,get4 s20766 0) p20766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h24 h27 h30 h56 h64 h78 h87 h88 h91 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u20 := (R u56 (R u24 (R u22 Z1214 22) 24) 56)
  have u32 := (R u56 (R u24 (R u22 Z1216 22) 24) 56)
  have u8 := (R u56 (R u24 (R u22 Z1217 22) 24) 56)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5994 u30 30),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1101 22),(R Z7351 u16 16),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u43 Z2222 43),(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z185,(R Z6416 u30 30),Z185,Z185⟩,⟨Z1359,(R Z7602 u30 30),Z1359,Z1359⟩,(R u45 Z2336 45),Z3719⟩,⟨⟨(R u65 Z443 65),(R Z6830 u30 30),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1772,(R u124 Z2669 124),(R (R Z4556 u32 32) u96 96)⟩,⟨⟨(R Z693 u16 16),(R Z7007 u30 30),(R Z693 u16 16),(R Z693 u16 16)⟩,Z1984,(R u124 Z2988 124),(R (R Z5237 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z6118,Z35,Z35⟩,⟨(R (R u87 Z1196 87) u88 88),Z7409,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u107 Z2239 107),Z3410⟩,⟨⟨Z244,Z6526,Z244,Z244⟩,⟨Z1466,(R Z7702 u30 30),Z1466,Z1466⟩,(R (R Z2458 u16 16) u64 64),Z3823⟩,⟨⟨Z499,(R Z6901 u16 16),Z499,Z499⟩,Z1833,(R u56 (R u22 Z2747 22) 56),(R Z4704 u112 112)⟩,⟨⟨Z774,(R Z7184 u16 16),Z774,Z774⟩,Z2034,(R u128 (R u124 Z3091 124) 128),(R (R (R (R Z5377 u20 20) u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6260 u16 16) u30 30),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,Z7447,Z1307,Z1307⟩,(R u45 Z2299 45),Z3465⟩,⟨⟨Z328,(R Z6586 u30 30),Z328,Z328⟩,⟨Z1515,(R Z7776 u30 30),Z1515,Z1515⟩,Z2522,Z3878⟩,⟨⟨(R u107 Z547 107),(R Z6927 u16 16),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1886,(R u87 Z2831 87),(R Z4912 u78 78)⟩,⟨⟨(R Z907 u20 20),Z7246,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u56 Z2061 56),(R u109 Z3145 109),(R (R Z5709 u32 32) u96 96)⟩⟩,⟨⟨⟨Z150,Z6326,Z150,Z150⟩,⟨Z1341,Z7512,Z1341,Z1341⟩,(R u109 Z2320 109),Z3632⟩,⟨⟨Z388,(R Z6722 u30 30),Z388,Z388⟩,⟨Z1614,Z7844,Z1614,Z1614⟩,(R u113 Z2557 113),(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨Z613,Z6965,Z613,Z613⟩,Z1955,(R u113 Z2937 113),(R (R (R Z5117 u32 32) u78 78) u96 96)⟩,⟨⟨Z1019,(R (R Z7298 u16 16) u30 30),Z1019,Z1019⟩,Z2155,(R u128 Z3199 128),(R (R Z5767 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6014,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u22 Z1108 22) 24),(R (R Z7362 u16 16) u30 30),(R u24 (R u22 Z1108 22) 24),(R u24 (R u22 Z1108 22) 24)⟩,(R u107 Z2226 107),Z3322⟩,⟨⟨Z190,Z6430,Z190,Z190⟩,⟨(R u27 Z1365 27),Z7623,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2360 109),Z3737⟩,⟨⟨Z459,Z6842,Z459,Z459⟩,Z1780,(R u49 Z2700 49),(R (R Z4565 u32 32) u96 96)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z7028,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1988,Z2999,(R (R Z5270 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z7416,Z1254,Z1254⟩,(R u43 Z2243 43),Z3432⟩,⟨⟨(R u22 Z267 22),Z6546,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1493,Z7727,Z1493,Z1493⟩,(R u113 Z2506 113),Z3830⟩,⟨⟨(R Z506 u78 78),Z6907,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1850,(R u22 Z2754 22),(R (R (R Z4774 u8 8) u32 32) u96 96)⟩,⟨⟨(R (R (R Z826 u78 78) u96 96) u112 112),Z7192,(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,Z2044,(R u124 Z3102 124),(R (R Z5392 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6286 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1315,(R Z7455 u30 30),Z1315,Z1315⟩,(R u45 Z2307 45),Z3495⟩,⟨⟨(R u87 Z332 87),(R Z6594 u30 30),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1552,(R Z7782 u30 30),Z1552,Z1552⟩,(R u49 Z2528 49),Z3882⟩,⟨⟨Z565,Z6935,Z565,Z565⟩,Z1890,(R u56 (R u24 Z2844 24) 56),(R Z4946 u20 20)⟩,⟨⟨(R Z930 u86 86),Z7255,(R Z930 u86 86),(R Z930 u86 86)⟩,Z2079,Z3158,(R (R Z5715 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z6336,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1346,(R Z7533 u30 30),Z1346,Z1346⟩,(R u109 Z2324 109),Z3641⟩,⟨⟨Z397,Z6758,Z397,Z397⟩,(R u49 (R u1 Z1697 1) 49),(R u49 Z2588 49),(R Z4184 u78 78)⟩,⟨⟨Z617,Z6982,Z617,Z617⟩,Z1966,Z2963,(R (R (R Z5148 u32 32) u78 78) u96 96)⟩,⟨⟨Z1031,(R Z7305 u16 16),Z1031,Z1031⟩,Z2178,Z3209,(R (R Z5773 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1186 87),(R (R Z7366 u16 16) u30 30),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u107 Z2230 107),Z3328⟩,⟨⟨(R u65 Z221 65),Z6444,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1413,Z7691,Z1413,Z1413⟩,(R u45 (R u43 Z2393 43) 45),Z3759⟩,⟨⟨Z475,(R Z6852 u30 30),Z475,Z475⟩,(R u43 Z1789 43),(R u113 Z2714 113),(R (R (R Z4569 u32 32) u96 96) u112 112)⟩,⟨⟨Z750,(R Z7140 u30 30),Z750,Z750⟩,Z1992,(R u124 (R u107 Z3031 107) 124),(R (R Z5276 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6200 u30 30),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1286,Z7434,Z1286,Z1286⟩,(R u43 Z2249 43),Z3452⟩,⟨⟨(R Z296 u86 86),Z6562,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1500,(R Z7738 u30 30),Z1500,Z1500⟩,(R u113 Z2511 113),Z3849⟩,⟨⟨(R Z510 u78 78),Z6915,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1859,(R (R Z2782 u86 86) u120 120),(R (R (R Z4859 u8 8) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7206 u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2049,(R u45 Z3113 45),(R (R Z5610 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6300,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1322,Z7470,Z1322,Z1322⟩,(R u45 Z2312 45),Z3553⟩,⟨⟨(R u87 Z336 87),Z6654,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(R Z7788 u30 30),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,(R u113 Z2549 113),Z3886⟩,⟨⟨Z592,Z6942,Z592,Z592⟩,Z1913,(R u56 Z2852 56),(R (R Z5012 u32 32) u96 96)⟩,⟨⟨(R Z934 u86 86),(R Z7262 u30 30),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R Z2099 u112 112) u120 120),(R (R Z3184 u30 30) u64 64),(R (R Z5755 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z6350,Z175,Z175⟩,⟨Z1351,Z7584,Z1351,Z1351⟩,(R u109 Z2328 109),Z3675⟩,⟨⟨(R Z403 u88 88),(R Z6775 u16 16),(R Z403 u88 88),(R Z403 u88 88)⟩,Z1731,(R u113 Z2616 113),(R (R (R Z4276 u20 20) u32 32) u96 96)⟩,⟨⟨(R u45 Z634 45),(R Z6992 u30 30),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1972,(R u124 Z2973 124),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨(R Z1040 u88 88),(R Z7322 u16 16),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2203,(R Z3235 u64 64),(R (R (R Z5781 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6066 u30 30),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1190 87),(R Z7389 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u107 Z2235 107),Z3357⟩,⟨⟨(R u65 Z231 65),(R Z6500 u30 30),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u124 Z1454 124),(R Z7698 u30 30),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u109 (R u107 Z2420 107) 109),Z3763⟩,⟨⟨Z484,Z6870,Z484,Z484⟩,(R u107 Z1815 107),(R u113 Z2725 113),(R (R Z4584 u32 32) u96 96)⟩,⟨⟨Z758,(R Z7175 u16 16),Z758,Z758⟩,Z2012,(R u128 (R u124 Z3079 124) 128),(R (R (R Z5373 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6242 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1302 u91 91),Z7440,(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2272 107),Z3458⟩,⟨⟨Z300,(R Z6574 u30 30),Z300,Z300⟩,⟨Z1509,Z7763,Z1509,Z1509⟩,(R u113 Z2518 113),Z3873⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z6921 u16 16),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,Z1876,(R (R Z2786 u86 86) u120 120),(R (R (R (R Z4863 u8 8) u32 32) u96 96) u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7223,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2054,(R u109 Z3137 109),(R (R Z5616 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6312,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1335,Z7484,Z1335,Z1335⟩,(R u109 Z2316 109),Z3591⟩,⟨⟨Z380,Z6694,Z380,Z380⟩,⟨Z1588,Z7833,Z1588,Z1588⟩,(R u113 Z2553 113),(R (R Z4082 u32 32) u96 96)⟩,⟨⟨Z605,Z6960,Z605,Z605⟩,(R u109 Z1930 109),(R (R u56 Z2861 56) u64 64),(R (R (R Z5016 u32 32) u96 96) u112 112)⟩,⟨⟨(R u87 Z969 87),Z7288,(R u87 Z969 87),(R u87 Z969 87)⟩,(R u109 (R u107 Z2129 107) 109),(R u128 Z3195 128),(R (R Z5761 u32 32) u96 96)⟩⟩,⟨⟨⟨Z180,Z6386,Z180,Z180⟩,⟨Z1355,(R Z7598 u30 30),Z1355,Z1355⟩,(R u45 Z2332 45),Z3708⟩,⟨⟨Z429,Z6800,Z429,Z429⟩,Z1756,(R u124 Z2662 124),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u109 Z663 109),(R Z7003 u30 30),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1979,(R u124 Z2984 124),(R (R Z5160 u78 78) u112 112)⟩,⟨⟨(R Z1093 u86 86),(R Z7328 u16 16),(R Z1093 u86 86),(R Z1093 u86 86)⟩,(R u43 Z2210 43),(R u128 Z3239 128),(R Z5791 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5996 u30 30),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1102 22),(R (R Z7353 u16 16) u30 30),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u43 Z2223 43),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z186,Z6418,Z186,Z186⟩,⟨(R u27 Z1361 27),(R Z7603 u30 30),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u45 Z2337 45),Z3722⟩,⟨⟨(R u65 Z446 65),Z6833,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1774,Z2670,(R (R Z4558 u32 32) u96 96)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z7018,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1985,Z2990,(R (R Z5258 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6134 u30 30),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u87 Z1197 87) u88 88),Z7412,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2240 107),Z3412⟩,⟨⟨Z247,Z6528,Z247,Z247⟩,⟨Z1477,(R Z7703 u30 30),Z1477,Z1477⟩,(R (R Z2459 u16 16) u64 64),Z3826⟩,⟨⟨Z500,Z6902,Z500,Z500⟩,Z1837,(R u56 Z2748 56),(R (R (R Z4741 u8 8) u32 32) u96 96)⟩,⟨⟨Z775,(R Z7186 u16 16),Z775,Z775⟩,Z2038,(R u128 (R u124 Z3095 124) 128),(R (R (R Z5380 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6274 u16 16),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1309,Z7449,Z1309,Z1309⟩,(R u45 Z2300 45),Z3467⟩,⟨⟨(R u87 Z329 87),(R Z6588 u30 30),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1516,(R Z7777 u30 30),Z1516,Z1516⟩,(R u49 Z2524 49),Z3879⟩,⟨⟨(R u107 Z551 107),(R Z6928 u16 16),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1887,(R u87 Z2833 87),(R (R Z4927 u32 32) u96 96)⟩,⟨⟨Z923,(R Z7248 u30 30),Z923,Z923⟩,(R u56 Z2063 56),(R u109 Z3147 109),(R (R Z5710 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z6328,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1342,(R Z7513 u30 30),Z1342,Z1342⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z390,Z6725,Z390,Z390⟩,⟨(R u87 Z1618 87),Z7849,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2558 113),(R Z4166 u78 78)⟩,⟨⟨Z614,Z6966,Z614,Z614⟩,Z1956,Z2942,(R Z5121 u78 78)⟩,⟨⟨Z1025,(R Z7301 u16 16),Z1025,Z1025⟩,Z2175,(R u128 Z3200 128),(R (R Z5768 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u22 Z1111 22) 24),(R (R Z7363 u16 16) u30 30),(R u24 (R u22 Z1111 22) 24),(R u24 (R u22 Z1111 22) 24)⟩,(R u107 Z2227 107),Z3324⟩,⟨⟨(R u1 Z195 1),Z6434,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u27 Z1367 27),Z7628,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u109 Z2361 109),Z3739⟩,⟨⟨Z465,(R Z6849 u30 30),Z465,Z465⟩,Z1781,(R u113 Z2708 113),(R (R Z4566 u32 32) u96 96)⟩,⟨⟨Z724,Z7029,Z724,Z724⟩,Z1989,(R u43 (R u27 Z3018 27) 43),(R (R Z5271 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6182,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1255 27),Z7417,(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u43 Z2244 43),Z3433⟩,⟨⟨Z277,Z6548,Z277,Z277⟩,⟨Z1494,Z7728,Z1494,Z1494⟩,(R u113 Z2507 113),Z3831⟩,⟨⟨(R Z507 u78 78),(R Z6908 u30 30),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1853,Z2768,(R (R (R (R Z4789 u8 8) u20 20) u32 32) u96 96)⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z7193 u30 30),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,Z2046,Z3105,(R (R Z5598 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R Z6288 u16 16),Z87,Z87⟩,⟨Z1316,(R Z7456 u30 30),Z1316,Z1316⟩,(R u45 Z2309 45),Z3498⟩,⟨⟨Z333,(R Z6596 u30 30),Z333,Z333⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z7783 u30 30),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,(R u49 Z2530 49),Z3883⟩,⟨⟨Z579,Z6936,Z579,Z579⟩,(R u45 Z1892 45),(R u56 Z2846 56),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R Z931 u86 86),(R Z7258 u30 30),(R Z931 u86 86),(R Z931 u86 86)⟩,Z2082,(R (R Z3180 u30 30) u64 64),(R (R Z5716 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,Z6338,Z172,Z172⟩,⟨Z1347,(R Z7535 u30 30),Z1347,Z1347⟩,(R u109 Z2325 109),Z3654⟩,⟨⟨(R Z400 u88 88),Z6760,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2602 113),(R (R Z4214 u32 32) u96 96)⟩,⟨⟨Z618,Z6987,Z618,Z618⟩,Z1967,Z2965,(R (R (R Z5149 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1036 u88 88),(R Z7307 u16 16),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2196,Z3211,(R (R (R Z5774 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1187 87),(R (R Z7367 u16 16) u30 30),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u107 Z2232 107),Z3337⟩,⟨⟨(R u65 Z225 65),Z6494,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1416 27),Z7693,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u45 (R u43 Z2394 43) 45),Z3760⟩,⟨⟨Z476,(R Z6853 u30 30),Z476,Z476⟩,(R u43 Z1792 43),(R u113 Z2718 113),(R (R (R Z4570 u32 32) u96 96) u112 112)⟩,⟨⟨Z751,(R Z7141 u30 30),Z751,Z751⟩,Z1993,(R u124 (R u107 Z3033 107) 124),Z5302⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6218,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1287,(R Z7435 u30 30),Z1287,Z1287⟩,(R u43 Z2251 43),Z3454⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6564,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1501,(R Z7739 u30 30),Z1501,Z1501⟩,(R u113 Z2512 113),Z3861⟩,⟨⟨(R Z511 u78 78),(R Z6917 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1862,(R (R Z2783 u86 86) u120 120),(R (R (R Z4860 u8 8) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7211,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2050,(R u45 Z3115 45),(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6306,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,Z7474,Z1323,Z1323⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨(R u87 Z340 87),Z6658,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1572,(R Z7791 u30 30),Z1572,Z1572⟩,(R u113 Z2550 113),(R (R (R Z4010 u8 8) u32 32) u96 96)⟩,⟨⟨Z596,Z6944,Z596,Z596⟩,(R u109 Z1918 109),(R u56 (R u24 Z2853 24) 56),(R (R Z5013 u32 32) u96 96)⟩,⟨⟨Z936,(R Z7263 u30 30),Z936,Z936⟩,(R (R Z2100 u112 112) u120 120),(R u128 Z3186 128),(R (R (R Z5756 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z176,Z6362,Z176,Z176⟩,⟨Z1352,Z7586,Z1352,Z1352⟩,Z2329,Z3680⟩,⟨⟨(R Z404 u88 88),Z6782,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1742,(R u113 Z2617 113),(R (R Z4429 u32 32) u96 96)⟩,⟨⟨(R u109 Z657 109),Z6997,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1973,(R u124 Z2975 124),(R (R (R Z5155 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7323 u16 16) u30 30),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2204,(R Z3236 u64 64),(R (R (R Z5782 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6068 u30 30),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 Z1192 87),(R Z7392 u16 16),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u107 Z2236 107),Z3359⟩,⟨⟨(R u65 Z232 65),Z6502,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u124 Z1455 124),(R Z7699 u30 30),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 (R u107 Z2421 107) 109),Z3764⟩,⟨⟨Z488,Z6871,Z488,Z488⟩,(R u107 Z1819 107),(R u113 Z2726 113),(R (R Z4586 u32 32) u96 96)⟩,⟨⟨Z764,(R Z7177 u16 16),Z764,Z764⟩,Z2017,(R u128 (R u124 Z3083 124) 128),(R (R (R Z5374 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6250 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1304 u91 91),Z7441,(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u124 (R u107 Z2276 107) 124),Z3460⟩,⟨⟨Z315,(R Z6578 u30 30),Z315,Z315⟩,⟨Z1510,Z7764,Z1510,Z1510⟩,(R u113 Z2519 113),Z3874⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z6922 u16 16),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1879,Z2787,(R (R (R Z4866 u8 8) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7238,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u56 Z2055 56),(R u109 Z3139 109),Z5626⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6314 u30 30),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1336,Z7486,Z1336,Z1336⟩,(R u109 Z2317 109),Z3595⟩,⟨⟨Z381,Z6696,Z381,Z381⟩,⟨(R u27 Z1591 27),Z7834,(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2554 113),(R (R Z4083 u32 32) u96 96)⟩,⟨⟨Z608,Z6961,Z608,Z608⟩,(R u109 Z1931 109),(R u49 Z2902 49),(R (R Z5019 u32 32) u96 96)⟩,⟨⟨(R Z986 u91 91),(R Z7294 u16 16),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u109 (R u107 Z2139 107) 109),(R u128 Z3196 128),(R (R Z5762 u32 32) u96 96)⟩⟩,⟨⟨⟨Z181,Z6406,Z181,Z181⟩,⟨Z1356,(R Z7599 u30 30),Z1356,Z1356⟩,(R u45 Z2333 45),Z3710⟩,⟨⟨(R u65 Z434 65),(R Z6809 u30 30),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1768,(R u124 Z2663 124),(R (R Z4514 u32 32) u96 96)⟩,⟨⟨(R u109 Z664 109),(R Z7004 u30 30),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1981,(R u124 Z2985 124),(R (R Z5173 u78 78) u112 112)⟩,⟨⟨(R u24 (R u22 Z1096 22) 24),(R Z7330 u16 16),(R u24 (R u22 Z1096 22) 24),(R u24 (R u22 Z1096 22) 24)⟩,(R u43 Z2212 43),(R u128 Z3241 128),(R Z5797 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6006,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1105 22),(R Z7358 u16 16),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u43 Z2224 43),Z3317⟩,⟨⟨Z187,Z6422,Z187,Z187⟩,⟨(R u27 Z1362 27),Z7614,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u45 Z2338 45),Z3733⟩,⟨⟨(R u65 Z449 65),Z6835,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1775,(R u124 Z2674 124),(R (R Z4560 u32 32) u96 96)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z7023,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1986,Z2991,(R (R Z5268 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6170 u16 16),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u87 Z1198 87) u88 88),Z7413,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2241 107),Z3418⟩,⟨⟨(R u22 Z255 22),(R Z6534 u30 30),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1489 u30 30),Z7714,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R (R Z2460 u16 16) u64 64),Z3827⟩,⟨⟨Z501,Z6904,Z501,Z501⟩,Z1841,(R u56 (R u22 Z2749 22) 56),(R (R (R (R Z4758 u8 8) u32 32) u78 78) u96 96)⟩,⟨⟨Z776,Z7189,Z776,Z776⟩,Z2041,(R u128 (R u124 Z3096 124) 128),(R (R (R Z5381 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6278 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1310,Z7451,Z1310,Z1310⟩,(R u45 Z2301 45),Z3488⟩,⟨⟨Z330,(R Z6590 u30 30),Z330,Z330⟩,⟨Z1517,(R Z7778 u30 30),Z1517,Z1517⟩,(R u49 Z2525 49),Z3880⟩,⟨⟨(R u107 Z556 107),(R Z6930 u16 16),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1888,(R Z2834 u120 120),(R (R (R Z4942 u20 20) u32 32) u96 96)⟩,⟨⟨Z924,Z7253,Z924,Z924⟩,(R u56 Z2066 56),(R u109 Z3150 109),(R (R Z5711 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z6330,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1344,Z7518,Z1344,Z1344⟩,(R u109 Z2322 109),Z3637⟩,⟨⟨Z392,Z6727,Z392,Z392⟩,(R (R Z1621 u91 91) u96 96),Z2574,(R Z4168 u78 78)⟩,⟨⟨Z615,Z6967,Z615,Z615⟩,Z1962,Z2946,(R (R (R Z5138 u32 32) u78 78) u96 96)⟩,⟨⟨Z1029,(R Z7302 u16 16),Z1029,Z1029⟩,Z2176,Z3202,(R (R (R Z5769 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1114 22),(R (R Z7364 u16 16) u30 30),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u107 Z2228 107),Z3325⟩,⟨⟨(R u1 Z206 1),Z6436,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u27 Z1371 27),(R Z7688 u30 30),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 Z2363 109),Z3756⟩,⟨⟨Z471,(R Z6850 u30 30),Z471,Z471⟩,Z1782,(R u113 Z2712 113),(R (R Z4567 u32 32) u96 96)⟩,⟨⟨(R Z746 u16 16),Z7032,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1990,(R u43 (R u27 Z3019 27) 43),(R (R (R Z5272 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6194,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z1267 27),Z7419,(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u43 Z2246 43),Z3434⟩,⟨⟨Z286,Z6554,Z286,Z286⟩,⟨Z1497,(R Z7735 u30 30),Z1497,Z1497⟩,(R u113 Z2508 113),Z3847⟩,⟨⟨(R Z508 u78 78),Z6912,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1856,Z2777,(R (R (R Z4828 u8 8) u32 32) u96 96)⟩,⟨⟨(R (R Z828 u96 96) u112 112),Z7198,(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z2047,(R u45 Z3108 45),(R (R Z5608 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6294,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1317,(R Z7457 u30 30),Z1317,Z1317⟩,(R u45 Z2310 45),Z3500⟩,⟨⟨(R u87 Z334 87),Z6606,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z7784 u30 30),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u49 Z2531 49),Z3884⟩,⟨⟨(R Z587 u16 16),(R Z6937 u30 30),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u45 Z1904 45),(R u56 (R u24 Z2847 24) 56),Z4982⟩,⟨⟨(R Z932 u86 86),(R Z7260 u30 30),(R Z932 u86 86),(R Z932 u86 86)⟩,Z2088,(R (R Z3181 u30 30) u64 64),(R (R Z5753 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,Z6342,Z173,Z173⟩,⟨Z1348,(R Z7536 u30 30),Z1348,Z1348⟩,(R u109 Z2326 109),Z3665⟩,⟨⟨Z401,(R Z6766 u16 16),Z401,Z401⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2605 113),(R (R Z4216 u32 32) u96 96)⟩,⟨⟨(R u45 Z622 45),Z6988,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1969,(R Z2970 u60 60),(R (R (R Z5150 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1037 u88 88),(R Z7316 u16 16),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2201,(R Z3232 u64 64),(R (R Z5777 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6058,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1188 87),(R Z7379 u16 16),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u107 Z2233 107),Z3351⟩,⟨⟨(R u65 Z226 65),Z6496,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1439 u20 20) u32 32) u60 60),Z7695,(R (R (R Z1439 u20 20) u32 32) u60 60),(R (R (R Z1439 u20 20) u32 32) u60 60)⟩,(R u45 (R u43 Z2395 43) 45),Z3761⟩,⟨⟨Z478,Z6857,Z478,Z478⟩,(R u43 Z1801 43),(R u113 Z2719 113),(R (R (R Z4572 u32 32) u96 96) u112 112)⟩,⟨⟨Z752,(R Z7173 u16 16),Z752,Z752⟩,Z1994,(R u107 Z3037 107),(R (R (R Z5342 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6234 u16 16),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1290,Z7437,Z1290,Z1290⟩,(R u107 Z2270 107),Z3455⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6570 u30 30),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1506,Z7752,Z1506,Z1506⟩,(R u113 Z2515 113),Z3866⟩,⟨⟨Z512,(R Z6918 u16 16),Z512,Z512⟩,Z1873,(R (R Z2784 u86 86) u120 120),(R (R (R Z4861 u8 8) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z7217,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2051,(R u45 Z3121 45),(R (R (R Z5612 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6308,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1327,Z7475,Z1327,Z1327⟩,(R u109 Z2314 109),Z3578⟩,⟨⟨(R u87 Z343 87),Z6660,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1584 27),(R Z7792 u30 30),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R u113 Z2551 113),(R (R (R Z4012 u8 8) u32 32) u96 96)⟩,⟨⟨Z602,Z6946,Z602,Z602⟩,(R u109 Z1924 109),(R u56 (R u24 Z2856 24) 56),(R (R Z5014 u32 32) u96 96)⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z7274,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u45 (R u43 Z2103 43) 45),(R u128 Z3188 128),(R (R Z5759 u32 32) u96 96)⟩⟩,⟨⟨⟨Z178,(R Z6366 u30 30),Z178,Z178⟩,⟨Z1353,(R Z7588 u30 30),Z1353,Z1353⟩,(R u45 Z2330 45),Z3684⟩,⟨⟨(R Z405 u88 88),(R Z6784 u30 30),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1754,Z2626,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨(R u109 Z659 109),Z6999,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1975,(R u124 Z2976 124),(R (R (R Z5156 u32 32) u78 78) u96 96)⟩,⟨⟨(R u87 Z1082 87),(R Z7325 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2205,Z3237,(R (R Z5788 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6082,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1193 87),(R Z7393 u16 16),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u107 Z2237 107),Z3388⟩,⟨⟨(R u65 Z237 65),Z6518,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u124 Z1459 124),(R Z7700 u30 30),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R Z2456 u64 64),Z3769⟩,⟨⟨Z489,Z6872,Z489,Z489⟩,(R u107 Z1828 107),Z2731,(R (R Z4588 u32 32) u96 96)⟩,⟨⟨Z772,(R Z7178 u16 16),Z772,Z772⟩,Z2020,(R u128 (R u124 Z3085 124) 128),(R (R (R Z5375 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6256 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1305,Z7442,Z1305,Z1305⟩,(R u107 Z2277 107),Z3462⟩,⟨⟨Z318,(R Z6580 u30 30),Z318,Z318⟩,⟨Z1513,(R Z7770 u30 30),Z1513,Z1513⟩,(R u113 Z2520 113),Z3875⟩,⟨⟨(R u107 Z542 107),(R (R Z6923 u16 16) u30 30),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1884,(R u56 Z2795 56),(R (R (R Z4867 u8 8) u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7239 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u56 Z2057 56),(R u109 Z3141 109),Z5641⟩⟩,⟨⟨⟨Z139,(R Z6316 u30 30),Z139,Z139⟩,⟨Z1338,(R Z7492 u30 30),Z1338,Z1338⟩,(R u109 Z2318 109),Z3613⟩,⟨⟨Z383,(R Z6715 u16 16),Z383,Z383⟩,⟨(R u87 Z1612 87),Z7837,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2555 113),(R (R Z4084 u32 32) u96 96)⟩,⟨⟨Z609,(R Z6962 u30 30),Z609,Z609⟩,Z1939,(R u113 Z2928 113),(R (R Z5020 u32 32) u96 96)⟩,⟨⟨Z1017,(R Z7296 u16 16),Z1017,Z1017⟩,(R u109 (R u107 Z2140 107) 109),(R u128 Z3197 128),(R (R (R Z5763 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z182,Z6410,Z182,Z182⟩,⟨Z1357,(R Z7600 u30 30),Z1357,Z1357⟩,(R u45 Z2334 45),Z3713⟩,⟨⟨(R u65 Z437 65),Z6812,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1770,Z2664,(R (R Z4516 u32 32) u96 96)⟩,⟨⟨(R Z665 u78 78),(R Z7005 u30 30),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1982,(R u124 Z2986 124),(R Z5181 u78 78)⟩,⟨⟨(R u24 (R u22 Z1098 22) 24),(R (R Z7344 u16 16) u30 30),(R u24 (R u22 Z1098 22) 24),(R u24 (R u22 Z1098 22) 24)⟩,(R u43 Z2213 43),(R u128 Z3242 128),(R Z5818 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6008,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u22 Z1107 22) 24),(R Z7360 u16 16),(R u24 (R u22 Z1107 22) 24),(R u24 (R u22 Z1107 22) 24)⟩,(R u43 Z2225 43),Z3318⟩,⟨⟨Z188,Z6426,Z188,Z188⟩,⟨(R u27 Z1364 27),Z7619,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u45 Z2339 45),Z3735⟩,⟨⟨Z455,(R Z6839 u30 30),Z455,Z455⟩,Z1779,(R Z2677 u120 120),(R (R Z4564 u32 32) u96 96)⟩,⟨⟨(R Z696 u30 30),Z7027,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1987,Z2997,(R (R Z5269 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6174,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7414 u30 30),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2242,Z3420⟩,⟨⟨Z256,Z6538,Z256,Z256⟩,⟨(R Z1490 u30 30),Z7723,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2505 49),Z3829⟩,⟨⟨Z505,Z6906,Z505,Z505⟩,Z1849,(R u56 (R u22 Z2750 22) 56),(R (R (R Z4763 u8 8) u78 78) u112 112)⟩,⟨⟨Z808,Z7191,Z808,Z808⟩,Z2043,(R u128 (R u124 Z3097 124) 128),(R Z5384 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6280 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1311,(R Z7454 u30 30),Z1311,Z1311⟩,(R u45 Z2306 45),Z3493⟩,⟨⟨Z331,(R Z6592 u30 30),Z331,Z331⟩,⟨Z1518,(R Z7779 u30 30),Z1518,Z1518⟩,(R u49 Z2527 49),Z3881⟩,⟨⟨(R Z559 u91 91),Z6933,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1889,(R u56 Z2841 56),(R Z4943 u20 20)⟩,⟨⟨Z929,Z7254,Z929,Z929⟩,Z2076,(R u109 Z3151 109),(R (R (R Z5712 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z6334,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1345,Z7529,Z1345,Z1345⟩,(R u109 Z2323 109),Z3639⟩,⟨⟨Z394,(R Z6755 u30 30),Z394,Z394⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2579 49),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z616,Z6969,Z616,Z616⟩,Z1964,Z2952,(R Z5142 u78 78)⟩,⟨⟨Z1030,(R Z7303 u16 16),Z1030,Z1030⟩,Z2177,Z3204,(R (R Z5772 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6046,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1185 87),(R (R Z7365 u16 16) u30 30),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u107 Z2229 107),Z3326⟩,⟨⟨(R u1 Z213 1),Z6442,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u27 Z1386 27),Z7690,(R u27 Z1386 27),(R u27 Z1386 27)⟩,(R u45 (R u43 Z2383 43) 45),Z3758⟩,⟨⟨Z472,(R Z6851 u30 30),Z472,Z472⟩,Z1784,(R u113 Z2713 113),(R (R Z4568 u32 32) u96 96)⟩,⟨⟨(R Z747 u16 16),Z7071,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1991,(R u124 (R u107 Z3028 107) 124),(R (R Z5275 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6198 u30 30),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1279,Z7421,Z1279,Z1279⟩,(R u43 Z2247 43),Z3451⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6556,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1498,(R Z7737 u30 30),Z1498,Z1498⟩,(R u113 Z2509 113),Z3848⟩,⟨⟨Z509,Z6913,Z509,Z509⟩,Z1858,(R Z2781 u120 120),(R (R (R Z4849 u8 8) u32 32) u96 96)⟩,⟨⟨(R (R (R Z829 u78 78) u96 96) u112 112),Z7200,(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,Z2048,(R u45 Z3111 45),(R (R Z5609 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6298,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,(R Z7459 u30 30),Z1321,Z1321⟩,(R u45 Z2311 45),Z3505⟩,⟨⟨Z335,Z6638,Z335,Z335⟩,⟨(R (R (R Z1569 u78 78) u86 86) u96 96),(R Z7787 u30 30),(R (R (R Z1569 u78 78) u86 86) u96 96),(R (R (R Z1569 u78 78) u86 86) u96 96)⟩,(R u49 Z2532 49),Z3885⟩,⟨⟨(R Z588 u16 16),Z6940,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u45 Z1905 45),(R u56 (R u24 Z2850 24) 56),(R (R Z5002 u32 32) u96 96)⟩,⟨⟨Z933,(R Z7261 u30 30),Z933,Z933⟩,(R (R Z2096 u112 112) u120 120),(R (R Z3182 u30 30) u64 64),(R (R Z5754 u32 32) u96 96)⟩⟩,⟨⟨⟨Z174,Z6344,Z174,Z174⟩,⟨Z1350,Z7562,Z1350,Z1350⟩,(R u109 Z2327 109),Z3672⟩,⟨⟨(R Z402 u88 88),(R (R Z6770 u16 16) u30 30),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2614 113),(R (R (R Z4274 u20 20) u32 32) u96 96)⟩,⟨⟨(R u45 Z628 45),Z6990,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1970,Z2971,(R (R (R Z5151 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z1038 u88 88),(R Z7321 u16 16),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2202,(R Z3234 u64 64),(R (R Z5778 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6062,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1189 87),(R Z7388 u16 16),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u107 Z2234 107),Z3355⟩,⟨⟨(R u65 Z227 65),(R Z6498 u30 30),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1453,(R Z7697 u30 30),Z1453,Z1453⟩,(R u109 (R u107 Z2419 107) 109),Z3762⟩,⟨⟨Z483,Z6863,Z483,Z483⟩,(R u43 Z1802 43),(R u113 Z2720 113),(R (R Z4582 u32 32) u96 96)⟩,⟨⟨Z753,(R Z7174 u16 16),Z753,Z753⟩,Z1995,(R u107 Z3042 107),(R (R (R Z5363 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6236 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1301 u91 91),Z7438,(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u124 (R u107 Z2271 107) 124),Z3456⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z6572 u30 30),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1507,Z7759,Z1507,Z1507⟩,(R u113 Z2517 113),Z3868⟩,⟨⟨(R u43 Z519 43),(R Z6919 u16 16),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1875,(R Z2785 u86 86),(R (R (R Z4862 u8 8) u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7218 u30 30),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u56 Z2052 56),(R u109 Z3134 109),(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6310,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1334,Z7477,Z1334,Z1334⟩,(R u109 Z2315 109),Z3585⟩,⟨⟨(R u87 Z346 87),Z6674,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1585 27),Z7828,(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2552 113),(R (R Z4081 u32 32) u96 96)⟩,⟨⟨Z603,Z6955,Z603,Z603⟩,(R u109 Z1925 109),(R u56 (R u24 Z2859 24) 56),(R (R Z5015 u32 32) u96 96)⟩,⟨⟨(R u87 Z968 87),Z7283,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u45 (R u43 Z2115 43) 45),Z3193,(R (R Z5760 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,Z6378,Z179,Z179⟩,⟨Z1354,Z7593,Z1354,Z1354⟩,(R u45 Z2331 45),Z3686⟩,⟨⟨(R u1 Z414 1),Z6787,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1755,Z2628,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u109 Z660 109),(R Z7002 u30 30),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1976,Z2979,(R Z5158 u78 78)⟩,⟨⟨(R u87 Z1083 87),(R Z7327 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2206,(R u128 Z3238 128),Z5789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6088,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z7401,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u107 Z2238 107),Z3403⟩,⟨⟨(R u65 Z239 65),Z6520,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z7701 u30 30),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R Z2457 u16 16),Z3773⟩,⟨⟨Z495,Z6879,Z495,Z495⟩,(R u107 Z1830 107),Z2734,(R Z4676 u112 112)⟩,⟨⟨Z773,(R (R Z7179 u16 16) u30 30),Z773,Z773⟩,Z2021,(R u128 (R u124 Z3089 124) 128),(R (R (R Z5376 u20 20) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6258 u16 16) u30 30),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1306 u91 91),(R Z7444 u30 30),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u124 (R u107 Z2278 107) 124),Z3463⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z6582 u30 30),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1514,(R Z7772 u30 30),Z1514,Z1514⟩,(R u113 Z2521 113),Z3876⟩,⟨⟨(R u107 Z545 107),(R Z6925 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1885,(R u87 Z2828 87),(R (R (R Z4911 u32 32) u78 78) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7244,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2060,(R u109 Z3143 109),(R (R Z5708 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z6318,Z141,Z141⟩,⟨Z1340,Z7497,Z1340,Z1340⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨Z384,Z6718,Z384,Z384⟩,⟨(R u87 Z1613 87),Z7843,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2556 113),(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨Z612,Z6964,Z612,Z612⟩,Z1943,(R u113 Z2934 113),(R (R (R (R Z5078 u20 20) u32 32) u78 78) u96 96)⟩,⟨⟨Z1018,(R Z7297 u16 16),Z1018,Z1018⟩,(R u109 (R u107 Z2141 107) 109),(R u128 Z3198 128),(R (R Z5766 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,(R Z6414 u30 30),Z184,Z184⟩,⟨Z1358,(R Z7601 u30 30),Z1358,Z1358⟩,(R u45 Z2335 45),Z3716⟩,⟨⟨(R u65 Z440 65),Z6814,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1771,(R u124 Z2668 124),(R (R Z4554 u32 32) u96 96)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z7006 u30 30),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1983,(R u124 Z2987 124),(R (R (R Z5198 u20 20) u32 32) u96 96)⟩,⟨⟨(R u24 (R u22 Z1099 22) 24),(R Z7349 u16 16),(R u24 (R u22 Z1099 22) 24),(R u24 (R u22 Z1099 22) 24)⟩,(R u43 Z2214 43),Z3263,Z5978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20766 ok20766)
