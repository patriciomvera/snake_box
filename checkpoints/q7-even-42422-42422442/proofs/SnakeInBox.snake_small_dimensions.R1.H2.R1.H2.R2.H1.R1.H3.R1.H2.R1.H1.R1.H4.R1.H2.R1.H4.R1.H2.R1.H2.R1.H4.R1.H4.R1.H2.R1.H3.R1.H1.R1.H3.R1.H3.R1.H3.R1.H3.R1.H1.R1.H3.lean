import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s41884 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 8191210140627843104910) (lf 107215269593152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325175) (lf 7527172404258653405242) (lf 17114325175) (lf 17114325175)) (node (lf 1843423) (lf 8781532962685419290638) (lf 1843423) (lf 1843423))) (node (node (lf 40133852209157) (lf 3227955) (lf 40133852209157) (lf 40133852209157)) (node (lf 127554490237064) (lf 7600869289869380583448) (lf 127554490237064) (lf 127554490237064)) (node (lf 12101532535098123534344) (lf 1004410478975811604) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 6912794663) (lf 855785095008075832) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365063) (lf 3539297) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061901273753084066) (lf 113261912113206) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15101190289) (lf 1071979319209607224) (lf 15101190289) (lf 15101190289)) (node (lf 69826438291535) (lf 9002866893062316474424) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 1409059) (lf 10671562903) (lf 10671562903)) (node (lf 66524816023577) (lf 8855274911780210950174) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826967) (lf 720654015100207116) (lf 1826967) (lf 1826967)) (lf 8121147507))) (node (node (node (lf 1335435) (lf 3244301) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079184) (lf 112159850332176) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1153027620231119008) (lf 1008922872817385556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17248821409) (lf 8560027921910960783380) (lf 17248821409) (lf 17248821409))) (node (node (lf 110511187435657) (lf 3522881) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 7822320290746845429784) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772262603) (lf 129756533358700) (lf 15772262603) (lf 15772262603)) (node (lf 13282196226605860044900) (lf 1071984265401319528) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 26939175837705) (lf 3211631) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852171285) (lf 112163071557696) (lf 7852171285) (lf 7852171285)) (node (lf 1080987069697294480) (lf 140753462091886) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 9372026984762366017742) (lf 1153055658179723332) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84628054252196339615170568) (lf 12885450816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8254906427) (lf 7084369478396991160372) (lf 8254906427) (lf 8254906427)) (node (lf 15101272277) (lf 855771899526365196) (lf 15101272277) (lf 15101272277)) (lf 13872496543863466033208))) (node (node (node (lf 9463472261) (lf 3473689) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 7379535378184181071888) (lf 11611185285) (lf 11611185285)) (node (lf 55531042086981) (lf 1062972116733624328) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 90170691289124) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3440973) (lf 13624270987) (lf 13624270987)) (node (lf 16040419471) (lf 116558836432926) (lf 16040419471) (lf 16040419471)) (node (lf 130305886871693) (lf 1004396186532397094) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846282987) (lf 8560172045895129923620) (lf 16846282987) (lf 16846282987))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 123158993305676) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 1152999579059339272) (lf 134704738771093) (lf 134704738771093)) (lf 141303419347177)) (node (node (lf 6789122479188201341064) (lf 17046986878) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483381) (lf 7527172400960118521908) (lf 483381) (lf 483381)) (node (lf 614427) (lf 9002839847275296391180) (lf 614427) (lf 614427)) (lf 1007733))) (node (node (node (lf 4764852231) (lf 3211559) (lf 4764852231) (lf 4764852231)) (node (lf 15503646887) (lf 116558433779736) (lf 15503646887) (lf 15503646887)) (node (lf 1630279) (lf 122606285078542) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 801734202898137130) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828891447050372) (lf 3408215) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 17047060606) (lf 1466419) (lf 1466419)) (node (lf 12322920488879339945998) (lf 122608297689136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307900154029) (lf 140749836845104) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235091) (lf 3441023) (lf 117108257235091) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 16107110512) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778311) (lf 738665108900970504) (lf 778311) (lf 778311)) (lf 8121131123)) (node (node (lf 1302559) (lf 918833285130780707) (lf 1302559) (lf 1302559)) (node (lf 12953575611) (lf 8855274924974350483510) (lf 12953575611) (lf 12953575611)) (node (lf 1810525) (lf 140748226936846) (lf 1810525) (lf 1810525)) (lf 141304358887615)))) (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 106113677910169) (lf 1144030866671910996) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581121) (lf 7822347331036307374138) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1153051256509267982) (lf 1843297) (lf 1843297))) (node (node (lf 9740205143286557491204) (lf 3424567) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1342104577679573002) (lf 810731503863889944) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13490512009) (lf 122606553661476) (lf 13490512009) (lf 13490512009)) (node (lf 15638257831) (lf 140749837697080) (lf 15638257831) (lf 15638257831))) (node (node (lf 13892722831) (lf 3309923) (lf 13892722831) (lf 13892722831)) (node (lf 1482805) (lf 12214796342) (lf 1482805) (lf 1482805)) (node (lf 13758963857) (lf 1071979319612260414) (lf 13758963857) (lf 13758963857)) (node (lf 16175194347) (lf 1153049060304551992) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159251) (lf 12080021539) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 9371873817837565493278) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002143725928598) (lf 7010402336126691033100) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523800631))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 131951059927056) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 14965956656) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 140747420860436) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3227973) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 8265096191712208519192) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 17181696160) (lf 1679437) (lf 1679437)) (node (lf 16175145189) (lf 1099008062188847212) (lf 16175145189) (lf 16175145189))) (node (node (lf 1225005488064790536) (lf 3408241) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 99517816152213) (lf 131954281152576) (lf 99517816152213) (lf 99517816152213)) (node (lf 942163) (lf 630578717843881992) (lf 942163) (lf 942163)) (node (lf 62129856913457) (lf 1153052362060709992) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911276699) (lf 7822239241346715402292) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 1098966279404814348) (lf 15101272217) (lf 15101272217)) (lf 2056315))) (node (node (node (lf 10000375941) (lf 3408159) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 9371783738148436525072) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 140751649439752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 882795697656070180) (lf 1990819) (lf 1990819))) (node (node (lf 1206973497100812292) (lf 3408207) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040583311) (lf 139648580960286) (lf 16040583311) (lf 16040583311)) (node (lf 15906611405) (lf 1044957720237375526) (lf 15906611405) (lf 15906611405)) (node (lf 15772246187) (lf 9003074047650059616292) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930775) (lf 116562057658446) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406084) (lf 765699906710355976) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153054011731837160)) (node (node (lf 7969822190145161576584) (lf 819741998096760862) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244535) (lf 9371846808334429126708) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 8781532961585907662860) (lf 1810635) (lf 1810635)) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3162411) (lf 10134560903) (lf 10134560903)) (node (lf 12416508069) (lf 139648178307096) (lf 12416508069) (lf 12416508069)) (node (lf 15503794375) (lf 1004403881503293454) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 101165807632432) (lf 15638241445) (lf 15638241445))) (node (node (lf 17043571204103) (lf 3539287) (lf 17043571204103) (lf 17043571204103)) (node (lf 92487031319405306755432466) (lf 109963242962996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16040714383) (lf 129756532932656) (lf 16040714383) (lf 16040714383)) (node (lf 130307497500845) (lf 1099005860212703280) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 1597475) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 819749700785061918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 974871) (lf 8560054936911655288840) (lf 974871) (lf 974871)) (lf 8121131061)) (node (node (lf 10551960982613777399822) (lf 954870335466537012) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 9371810780636921724982) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 8781388847497343172622) (lf 6241820749) (lf 6241820749)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 9371630615761105649680) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362543153) (lf 8855365002464456196160) (lf 4362543153) (lf 4362543153)) (node (lf 193520556818524) (lf 801728704534691860) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 110511187370119) (lf 3244349) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550774955) (lf 9371765728147973521432) (lf 12550774955) (lf 12550774955)) (node (lf 128106595131529) (lf 14161281072) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1071961175657136190) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 7852171315) (lf 112162668904506) (lf 7852171315) (lf 7852171315)) (node (lf 16175079625) (lf 1062977070374420584) (lf 16175079625) (lf 16175079625)) (node (lf 17114734831) (lf 1153055657374416952) (lf 17114734831) (lf 17114734831))) (node (node (lf 6715326495144419672198) (lf 12214255651) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 9372026940224896368670) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120901717) (lf 6051198665889813790732) (lf 8120901717) (lf 8120901717)) (lf 17114783927))) (node (node (node (lf 2483101701) (lf 3522833) (lf 2483101701) (lf 2483101701)) (node (lf 1368227) (lf 6715425569931664982032) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1004384089891045384) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9002839851673342902292) (lf 1925349) (lf 1925349))) (node (node (lf 2885902347) (lf 3293511) (lf 2885902347) (lf 2885902347)) (node (lf 129753983303820) (lf 11544018974) (lf 129753983303820) (lf 129753983303820)) (node (lf 12249052438445024641036) (lf 1004403882979688484) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925227) (lf 140753864228980) (lf 1925227) (lf 1925227))) (node (node (lf 9731956873) (lf 3506545) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025317) (lf 113263120072776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 1152998479547695112) (lf 1990867) (lf 1990867)) (node (lf 1657386792662138928) (lf 1153055660998295662) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 101715631349909) (lf 14228414548) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 9371765743541136310324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761939) (lf 7231862344203410636812) (lf 761939) (lf 761939)) (lf 1007675))) (node (node (node (lf 13221666949) (lf 3522847) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 11543969816) (lf 1368103) (lf 1368103)) (node (lf 117111478853765) (lf 1004393985764278284) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1098968479770247204) (lf 7315726437) (lf 7315726437))) (node (node (lf 95117487743115) (lf 3539279) (lf 95117487743115) (lf 95117487743115)) (node (lf 130854635782286) (lf 12886310976) (lf 130854635782286) (lf 130854635782286)) (node (lf 130306960629901) (lf 122606955397162) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742797) (lf 9003056034351061729318) (lf 7315742797) (lf 7315742797))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 139651802185806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 855771899257929736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896691)) (node (node (lf 2080595979) (lf 1144021518340046878) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956087) (lf 8855364995867386429492) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 1153055654421626892) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014))) (node (node (node (lf 11208351879) (lf 3309867) (lf 11208351879) (lf 11208351879)) (node (lf 15637880999) (lf 954857689203769368) (lf 15637880999) (lf 15637880999)) (node (lf 8486430125394151096454) (lf 1062972117136277518) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 129753110380592) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789794823) (lf 3490139) (lf 43432789794823) (lf 43432789794823)) (node (lf 102816485367955) (lf 123157382692916) (lf 102816485367955) (lf 102816485367955)) (node (lf 13893214409) (lf 134155384815664) (lf 13893214409) (lf 13893214409)) (node (lf 1080994217999302828) (lf 140753863868464) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 954862087250813074) (lf 837748699420712976) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772813337) (lf 6863008537417445982238) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777863) (lf 1153022668803866632) (lf 1777863) (lf 1777863)) (lf 134705544077493)) (node (node (lf 88521357615247) (lf 900827140340645946) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117023) (lf 9371864823832450269238) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305037) (lf 1044913185855242254) (lf 15101305037) (lf 15101305037)) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 1204359) (lf 1204359)) (node (lf 123708011454609) (lf 100065222246416) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744801) (lf 9371900862525073948744) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345474209) (lf 140748226986004) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10268778629) (lf 3350935) (lf 10268778629) (lf 10268778629)) (node (lf 129205167038635) (lf 8855301930079440338968) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 122608298491966) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 1071964474192019524) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 7852204085) (lf 131953878499386) (lf 7852204085) (lf 7852204085)) (node (lf 1080987069697327304) (lf 1099005867393450088) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 140203773452495) (lf 9003056050843736145988) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759285257) (lf 12483584058) (lf 31337759285257) (lf 31337759285257)) (node (lf 1531963) (lf 1008906383632629814) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 747685508469276684) (lf 6510288921) (lf 6510288921)) (lf 66528306077753))) (node (node (node (lf 4630618117) (lf 3326229) (lf 4630618117) (lf 4630618117)) (node (lf 1315106070263537698) (lf 8855247882485865283600) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 46734412161093) (lf 1004393985495842824) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 1153049057888632852) (lf 1925351) (lf 1925351))) (node (node (lf 11476770955) (lf 3457353) (lf 11476770955) (lf 11476770955)) (node (lf 11476983951) (lf 105563719991326) (lf 11476983951) (lf 11476983951)) (node (lf 12249124504285601103884) (lf 1062972118612672548) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040960235) (lf 9002812838871671652388) (lf 16040960235) (lf 16040960235))) (node (node (lf 10805715085) (lf 3506547) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 13422755912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 639585917098639368) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16175194349)) (node (node (lf 119309428007061) (lf 15033983072) (lf 119309428007061) (lf 119309428007061)) (node (lf 1126002723126591642) (lf 8855274923874838855732) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 680011) (lf 855760899175481356) (lf 680011) (lf 680011)) (lf 17114816699))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1006706695) (lf 1006706695)) (node (lf 1499303) (lf 105563317338136) (lf 1499303) (lf 1499303)) (node (lf 7822338331541218279556) (lf 1071979316256817164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1062940782262845478) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835717) (lf 3473749) (lf 112711552835717) (lf 112711552835717)) (node (lf 167133284139057) (lf 14228488276) (lf 167133284139057) (lf 167133284139057)) (node (lf 61028197556239) (lf 1071979318270083114) (lf 61028197556239) (lf 61028197556239)) (node (lf 7315693645) (lf 1153055656434892842) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 139652204838996) (lf 101717107957911) (lf 101717107957911)) (node (lf 974937) (lf 1071944681372106760) (lf 974937) (lf 974937)) (lf 16577880243)) (node (node (lf 12550660251) (lf 819754099167117364) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 9371900851529957670964) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056395) (lf 828750301896310798) (lf 2056395) (lf 2056395)) (lf 141304358985975))) (node (node (node (lf 1122313) (lf 3309873) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 6862999526919656341528) (lf 15637717129) (lf 15637717129)) (node (lf 57729259986953) (lf 116009215361044) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 828760198708920370) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593097067841052678) (lf 3440993) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 133603213631667) (lf 102266795671606) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101190345) (lf 1004410480989077554) (lf 15101190345) (lf 15101190345)) (node (lf 69826572574823) (lf 9003056040948131495986) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080579607) (lf 13087473688) (lf 2080579607) (lf 2080579607)) (node (lf 66524279136281) (lf 819742001653530654) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023635) (lf 9003056017858387312648) (lf 2023635) (lf 2023635)) (lf 1103514964915290292)) (node (node (lf 105014166282383) (lf 900827140743299136) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 9371900852629469298742) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 1153022669206519822) (lf 794719) (lf 794719)) (lf 141304291655872))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 918844288233209928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551833759) (lf 7600959380553625829434) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 1153029266276384782) (lf 1827023) (lf 1827023))) (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279761125512) (lf 7822230218754297856024) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12101532535098123517960) (lf 1044957719029415956) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040927463) (lf 882806692772347960) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 116560447045686) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174932113) (lf 1098994319904112696) (lf 16174932113) (lf 16174932113)) (node (lf 13503584177088541573222) (lf 1153025970560024632) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10268893319) (lf 1409187) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719541) (lf 837756400163045406) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023623) (lf 6051171644292049518604) (lf 2023623) (lf 2023623)) (lf 8523817079))) (node (node (node (lf 1597579) (lf 3293453) (lf 1597579) (lf 1597579)) (node (lf 8265006124671624741008) (lf 113259361976336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140750441922720) (lf 9371954912317672259668) (lf 140750441922720) (lf 140750441922720)) (node (lf 9445746397716005191840) (lf 9002749779680795328532) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13490069641) (lf 3547567) (lf 13490069641) (lf 13490069641)) (node (lf 95119232770189) (lf 9371846792941266337816) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 129757338665068) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 1099005863165591656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740197) (lf 113262583201856) (lf 101716973740197) (lf 101716973740197)) (node (lf 1080987069563076752) (lf 5239505895649074839560) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1974385) (lf 9003074085033454960744) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028832560988168) (lf 13087801408) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3959840811) (lf 7379517383576880857140) (lf 3959840811) (lf 3959840811)) (node (lf 14564368585) (lf 1044923083876270092) (lf 14564368585) (lf 14564368585)) (lf 113643491687329514818043960))) (node (node (node (lf 10000343173) (lf 3490073) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 7600896307069098344464) (lf 15369347237) (lf 15369347237)) (node (lf 46734412128261) (lf 1071979315988381704) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 801730904363253796) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3457357) (lf 13624500363) (lf 13624500363)) (node (lf 12819161231) (lf 123155906297886) (lf 12819161231) (lf 12819161231)) (node (lf 14832738501) (lf 122606686961702) (lf 14832738501) (lf 14832738501)) (node (lf 16040943819) (lf 8781532974780047196196) (lf 16040943819) (lf 16040943819))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 131955086458956) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510330671253) (lf 720657313366704136) (lf 121510330671253) (lf 121510330671253)) (lf 16175177961)) (node (node (lf 7969714099905612644488) (lf 17047249022) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 532533) (lf 7600959377255090946100) (lf 532533) (lf 532533)) (node (lf 1007643) (lf 1153022669072302092) (lf 1007643) (lf 1007643)) (lf 958573))) (node (node (node (lf 2617434119) (lf 3227943) (lf 2617434119) (lf 2617434119)) (node (lf 12282290311) (lf 123155503644696) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 1004392886386851854) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 855777398426681386) (lf 15906709733) (lf 15906709733))) (node (node (lf 918828891648401540) (lf 3424599) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 32439284441139) (lf 100067638165556) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920488879339913230) (lf 116011630624816) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823949) (lf 140750239547440) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117110136283283) (lf 3473791) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 139654083887216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778263) (lf 7231862342004387381256) (lf 778263) (lf 778263)) (lf 66528306159669)) (node (node (lf 34636696870935) (lf 918833290969448500) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115691405471) (lf 9371783759039157452854) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321749) (lf 6125057700878335901710) (lf 6510321749) (lf 6510321749)) (lf 9445881521099734106334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954585) (lf 1144046259834699888) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592313) (lf 8855364999165921312826) (lf 4362592313) (lf 4362592313)) (node (lf 1585320401457348696) (lf 1153055654555844622) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432583) (lf 3506487) (lf 84122371432583) (lf 84122371432583)) (node (lf 1342130966965346338) (lf 7084369463003828371480) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 14564270277) (lf 122606687879206) (lf 14564270277) (lf 14564270277)) (node (lf 16040911047) (lf 882809991307231294) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 3825639475) (lf 139650191573046) (lf 3825639475) (lf 3825639475)) (node (lf 16175079629) (lf 140752455188542) (lf 16175079629) (lf 16175079629)) (node (lf 140203907735783) (lf 8781713129760258621496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719513) (lf 8265096195010743402526) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777753) (lf 8559928838321111941132) (lf 1777753) (lf 1777753)) (lf 17114783987))) (node (node (node (lf 1089541) (lf 3375377) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 9664659472) (lf 352291) (lf 352291)) (node (lf 565315) (lf 1004379691844468744) (lf 565315) (lf 565315)) (node (lf 876647) (lf 6789203541226405904404) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3260741) (lf 1006739467) (lf 1006739467)) (node (lf 95119165653132) (lf 954846691940007960) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928551710789) (lf 1004393987374891044) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638241481) (lf 140753327358060) (lf 15638241481) (lf 15638241481))) (node (node (lf 79724190736521) (lf 3441009) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 12885884992) (lf 134702322573477) (lf 134702322573477)) (node (lf 679955) (lf 7010393326728413020168) (lf 679955) (lf 679955)) (node (lf 62129722695729) (lf 1153055660595642472) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 101715094462613) (lf 13691805772) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001528610987) (lf 8264961099116549947444) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564270233) (lf 140748226920460) (lf 14564270233) (lf 14564270233)) (lf 1040507))) (node (node (node (lf 11074117765) (lf 3440927) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 9371900831738748370960) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 1004380791624548364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1044925284241702948) (lf 1597603) (lf 1597603))) (node (node (lf 1207006482650996746) (lf 3440975) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 104465014505614) (lf 12081004596) (lf 104465014505614) (lf 104465014505614)) (node (lf 14832738445) (lf 1062972118746890278) (lf 14832738445) (lf 14832738445)) (node (lf 9224444023324234301610) (lf 1153051257985663012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 34638307680295) (lf 123159127523406) (lf 34638307680295) (lf 34638307680295)) (node (lf 8117540287063797563540) (lf 87970057420808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1990771)) (node (node (lf 7969822190145161560200) (lf 837756396606275614) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244511) (lf 7822338320538517733428) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 9002893890470824935436) (lf 2056413) (lf 2056413)) (lf 69827243663423))) (node (node (node (lf 11208302727) (lf 3195179) (lf 11208302727) (lf 11208302727)) (node (lf 11208532105) (lf 7822131139562495524888) (lf 11208532105) (lf 11208532105)) (node (lf 13490512007) (lf 1004407180038225934) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 104464342564912) (lf 16443613413) (lf 16443613413))) (node (node (lf 43431850270727) (lf 3359067) (lf 43431850270727) (lf 43431850270727)) (node (lf 102816619602099) (lf 112162266251316) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 129757338239024) (lf 131405532717199) (lf 131405532717199)) (node (lf 1080994218402152652) (lf 140753058463792) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136283269) (lf 10939924496) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 927836091842150430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 855758700152225800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 66528305913909)) (node (node (lf 10551960982613777367054) (lf 900827140072210486) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 7527172402059630149686) (lf 140200686117047) (lf 140200686117047)) (node (lf 761941) (lf 8560054940210190172174) (lf 761941) (lf 761941)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 86871082516496) (lf 106113677861009) (lf 106113677861009)) (node (lf 1441187619047669808) (lf 954868682172563520) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818520) (lf 828750302298963988) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 13490004103) (lf 3277117) (lf 13490004103) (lf 13490004103)) (node (lf 11611234443) (lf 8264979098121896673304) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 14966587440) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266164902) (lf 1098982773421408318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706439) (lf 3309929) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 113262180548666) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101141137) (lf 1071984262045827155) (lf 15101141137) (lf 15101141137)) (node (lf 16175194319) (lf 1153049060707205182) (lf 16175194319) (lf 16175194319))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 819754099771097140) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 7231790286609372577804) (lf 5973385241) (lf 5973385241)) (lf 16577781943))) (node (node (node (lf 4630585349) (lf 3178773) (lf 4630585349) (lf 4630585349)) (node (lf 1400995) (lf 6862999522521609830416) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 87970057707528) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 1153022669609173012) (lf 1990885) (lf 1990885))) (node (node (lf 5033517067) (lf 3375433) (lf 5033517067) (lf 5033517067)) (node (lf 1062944631225090188) (lf 98966650126366) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124496039062568972) (lf 1004407181514620964) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 882795691481890852) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715087) (lf 3359091) (lf 10805715087) (lf 10805715087)) (node (lf 134702591025301) (lf 116561655005256) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 720654014831771656) (lf 1728659) (lf 1728659)) (lf 1657386792527921200)) (node (node (lf 119307817394325) (lf 14227767363) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078634) (lf 7379535397975390371892) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 761931) (lf 8560027917512914272268) (lf 761931) (lf 761931)) (lf 8523833403))) (node (node (node (lf 13221798021) (lf 3178789) (lf 13221798021) (lf 13221798021)) (node (lf 1324087979878400006) (lf 98966247473176) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 125908377247941) (lf 122604942131212) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 140748495519780) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 3375445) (lf 112711552835723) (lf 112711552835723)) (node (lf 130854635749518) (lf 13423181896) (lf 130854635749518) (lf 130854635749518)) (node (lf 8707854107422429315212) (lf 1004407181917274154) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1153019372550635562) (lf 7584194661) (lf 7584194661))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730988573316399126) (lf 123159530176596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 729171) (lf 882793497022201864) (lf 729171) (lf 729171)) (lf 16846332147)) (node (node (lf 3959676955) (lf 107214598930486) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 9371873829932193398836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 9002677718788222386190) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102))) (node (node (node (lf 13355835527) (lf 3178801) (lf 13355835527) (lf 13355835527)) (node (lf 15637733513) (lf 1008900884732313624) (lf 15637733513) (lf 15637733513)) (node (lf 1646665) (lf 1071979316391034894) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 130852622024752) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961376916589078724614) (lf 3318163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 133603213615283) (lf 131953475846196) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101190349) (lf 17180549168) (lf 15101190349) (lf 15101190349)) (node (lf 1957999) (lf 9002839868166017318962) (lf 1957999) (lf 1957999))) (node (node (lf 954862087049461892) (lf 837748700024881168) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136309) (lf 7084369466302363254814) (lf 66524279136309) (lf 66524279136309)) (node (lf 2023641) (lf 8560145008904202862600) (lf 2023641) (lf 2023641)) (lf 134706416615636)) (node (node (lf 105014166282395) (lf 954865381221548067) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819325111) (lf 9371873831031705026614) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 140747018207246) (lf 14832804045) (lf 14832804045)) (lf 141303419248833)))) (node (node (node (node (lf 1335431) (lf 3326217) (lf 1335431) (lf 1335431)) (node (lf 864779649745617040) (lf 102264245534736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 141300197695649) (lf 1144024264971583560) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821465) (lf 6567779561946705330196) (lf 17248821465) (lf 17248821465))) (node (node (lf 110511187370117) (lf 3375425) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550758539) (lf 864774699392434200) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 122608701145156) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 1098986071956291652) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 12483231802) (lf 64325255864341) (lf 64325255864341)) (node (lf 1008919579920498832) (lf 1071986468652433516) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718439) (lf 1153049061109858372) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428896601853558792) (lf 13087752250) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228341811) (lf 100067101835318) (lf 4228341811) (lf 4228341811)) (node (lf 8120901705) (lf 87970325856268) (lf 8120901705) (lf 8120901705)) (lf 66527500640313))) (node (node (node (lf 2483200005) (lf 3375385) (lf 2483200005) (lf 2483200005)) (node (lf 1315106069256880132) (lf 9371756716550672252944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 55530505183301) (lf 1004396184519131144) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990887) (lf 9003074038853966594068) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3490121) (lf 13624254603) (lf 13624254603)) (node (lf 16040419495) (lf 109961766567966) (lf 16040419495) (lf 16040419495)) (node (lf 13758980293) (lf 1071979317867429924) (lf 13758980293) (lf 13758980293)) (node (lf 16846266603) (lf 1153019372147982372) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296319124) (lf 139651399532616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762089264516544363790356) (lf 7010402333927667777544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419363561)) (node (node (lf 101715631349897) (lf 16107724912) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227823600260169882) (lf 7822284277342989189172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007699) (lf 882782497342357516) (lf 1007699) (lf 1007699)) (lf 16846315707))) (node (node (node (lf 2617319431) (lf 3309861) (lf 2617319431) (lf 2617319431)) (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (node (lf 8412634141899923931268) (lf 1098994316951322636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1071947981517602854) (lf 7315693605) (lf 7315693605))) (node (node (lf 774698310208405636) (lf 3490133) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 167133284016144) (lf 15033794656) (lf 167133284016144) (lf 167133284016144)) (node (lf 61028197523471) (lf 1099000916034355242) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429734148749317144652) (lf 1044936275599491120) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10182981059645284720658) (lf 3359103) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 135802102669491) (lf 131956428636256) (lf 135802102669491) (lf 135802102669491)) (node (lf 729111) (lf 1098966279136378888) (lf 729111) (lf 729111)) (lf 16846315699)) (node (node (lf 12550627475) (lf 878301994975412276) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 9372026952319524274228) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 882793497424855054) (lf 1663131) (lf 1663131)) (lf 141304358985967))) (node (node (node (lf 13745036271623) (lf 3326257) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637880969) (lf 7084360455804573614104) (lf 15637880969) (lf 15637880969)) (node (lf 57729259970569) (lf 1004396185324437524) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 855781796473192498) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961593097067773902854) (lf 3473761) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 133602945163411) (lf 105565330604086) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174932169) (lf 1071979318806954034) (lf 16174932169) (lf 16174932169)) (node (lf 62129856897103) (lf 1153049059901898802) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 3691192343) (lf 107213927677976) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 9371765731446508404766) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 1153049057083326472) (lf 1728663) (lf 1728663)) (lf 1103514964915290292)) (node (node (lf 105014032031895) (lf 918841539252813888) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325179) (lf 9372026953419035902006) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 8560145012202737745934) (lf 778319) (lf 778319)) (lf 1157564758318907584))))) (node (node (node (node (node (lf 90119) (lf 3260675) (lf 90119) (lf 90119)) (node (lf 8191210140077751713934) (lf 109964249989192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 7822320309438543102010) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 8781695092272004923406) (lf 2089183) (lf 2089183))) (node (node (lf 9739988966106397196292) (lf 3326259) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698213000) (lf 8264952076524132401176) (lf 127555698213000) (lf 127555698213000)) (node (lf 13490512069) (lf 1062972117538930708) (lf 13490512069) (lf 13490512069)) (node (lf 16577798375) (lf 1062950677867495480) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671497359) (lf 3195235) (lf 10671497359) (lf 10671497359)) (node (lf 8929061900174174208146) (lf 123157516910646) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101173961) (lf 140752455139384) (lf 15101173961) (lf 15101173961)) (node (lf 13503521126143666995278) (lf 8707908139066776682552) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282175639) (lf 1409091) (lf 12282175639) (lf 12282175639)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 1630359) (lf 6124958620587021942796) (lf 1630359) (lf 1630359)) (lf 8121147495))) (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 1008911880453030032) (lf 116557896908816) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1153027620231119008) (lf 9372026969911710318676) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 843877) (lf 1153011674492731412) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3178821) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125925) (lf 7600977376260437671960) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 130856850292846) (lf 13893197963) (lf 13893197963)) (node (lf 16175145191) (lf 140753058922600) (lf 16175145191) (lf 16175145191))) (node (node (lf 1225005488064806924) (lf 3342703) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 101716973740181) (lf 116561118134336) (lf 101716973740181) (lf 101716973740181)) (node (lf 696403) (lf 720652915320127496) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 1153051262549065832) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560971784) (lf 13422362659) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8254873643) (lf 7527091336166825705524) (lf 8254873643) (lf 8254873643)) (node (lf 14564368537) (lf 1062937482385784844) (lf 14564368537) (lf 14564368537)) (lf 13872496543862660726840))) (node (node (node (lf 11074084997) (lf 3522841) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 7822257235954015617040) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 1098994316682887176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 828752502127525924) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040583335) (lf 131951999451166) (lf 16040583335) (lf 16040583335)) (node (lf 15906480325) (lf 1004403883113906214) (lf 15906480325) (lf 15906480325)) (node (lf 16040943787) (lf 9003056033251550101540) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 13691191372) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 738678308946083848) (lf 134705007206549) (lf 134705007206549)) (lf 17248952557)) (node (node (lf 7969822190145161576596) (lf 94568940027934) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 173727132631092) (lf 7822320306140008218676) (lf 173727132631092) (lf 173727132631092)) (node (lf 104576584825608356753915930) (lf 9002866868873060663308) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 893021))) (node (node (node (lf 4765048839) (lf 3309863) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 131951596797976) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1004396184921784334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 140748898172970) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3473751) (lf 1171471) (lf 1171471)) (node (lf 63225610018867) (lf 102266661453876) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644899552838074382) (lf 122608700391472) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823917) (lf 140750642249776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 3506559) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 17046683768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974919) (lf 8781388844198808289288) (lf 974919) (lf 974919)) (lf 8121131109)) (node (node (lf 10551960965571011592206) (lf 918841538447507508) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 8855301946572114755638) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321741) (lf 738668407435853838) (lf 6510321741) (lf 6510321741)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 106113677910161) (lf 83572547584016) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592305) (lf 9371873833230728282170) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457348696) (lf 738678309751390228) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9731907719) (lf 3522871) (lf 9731907719) (lf 9731907719)) (node (lf 1342130965958639626) (lf 7822239225953552613400) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 15638012101) (lf 122606956314666) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1044939577892864062) (lf 16040911015) (lf 16040911015))) (node (node (lf 113810124955787) (lf 3178857) (lf 113810124955787) (lf 113810124955787)) (node (lf 3557187621) (lf 105565599039546) (lf 3557187621) (lf 3557187621)) (node (lf 15101173905) (lf 1062972120760156228) (lf 15101173905) (lf 15101173905)) (node (lf 16175194343) (lf 9003074058645175894072) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282224791) (lf 12080144436) (lf 12282224791) (lf 12282224791)) (node (lf 12416639129) (lf 954849990474891294) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 8781289767206029213708) (lf 6510288981) (lf 6510288981)) (lf 16577880247))) (node (node (node (lf 872488965) (lf 3440913) (lf 872488965) (lf 872488965)) (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 581699) (lf 639585919447449608) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 9002812830075578630164) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 2885787659) (lf 3293509) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303844) (lf 1008889887468552216) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551661581) (lf 1004396186398179364) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145161) (lf 1099009161700474990) (lf 16175145161) (lf 16175145161))) (node (node (lf 88520417992845) (lf 3457393) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322573461) (lf 139650862661696) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 7231754255613330292744) (lf 1745107) (lf 1745107)) (node (lf 1657386792662171752) (lf 1153052362329145452) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101715631349911) (lf 13826023502) (lf 101715631349911) (lf 101715631349911)) (node (lf 102816351084699) (lf 8855256909476329340980) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008925627771322520) (lf 6125057699778824273932) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1007731))) (node (node (node (lf 13221601413) (lf 3473695) (lf 13221601413) (lf 13221601413)) (node (lf 125905692565637) (lf 9372026932528314974224) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840344261) (lf 1004384090159480844) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1062939682751217700) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1207006482449645572) (lf 3457359) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 130854635782310) (lf 12215222326) (lf 130854635782310) (lf 130854635782310)) (node (lf 15906480269) (lf 1071979318001647654) (lf 15906480269) (lf 15906480269)) (node (lf 1941613) (lf 1153055656032239652) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 131955220676686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 801728703729385480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7852679219)) (node (node (lf 1269787) (lf 918841536971112478) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8855355988668131672116) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 1153049057351761932) (lf 1810587) (lf 1810587)) (lf 69826975227967))) (node (node (node (lf 13355786375) (lf 3244331) (lf 13355786375) (lf 13355786375)) (node (lf 15637733541) (lf 8855148807692109463576) (lf 15637733541) (lf 15637733541)) (node (lf 15503843527) (lf 1004410478573158414) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 107762877497392) (lf 15906676933) (lf 15906676933))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617462112403) (lf 113261777895476) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 130856849883184) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080994218402152620) (lf 140753326932016) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 810731505810817156) (lf 13087408144) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 1080958479173025822) (lf 1515577) (lf 1515577)) (node (lf 1777875) (lf 1098953083654111240) (lf 1777875) (lf 1777875)) (lf 7852433461)) (node (node (lf 86441664369572064459407374) (lf 954870335600754742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 7600959378354602573878) (lf 12953575583) (lf 12953575583)) (node (lf 761933) (lf 855761998687109134) (lf 761933) (lf 761933)) (lf 141304358904033)))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 11543904272) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389089) (lf 9371864833728054919240) (lf 106115691389089) (lf 106115691389089)) (node (lf 17248821469) (lf 855771900063236116) (lf 17248821469) (lf 17248821469))) (node (node (lf 84122371432581) (lf 3244351) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772000427) (lf 7527136356769936703512) (lf 15772000427) (lf 15772000427)) (node (lf 15638012041) (lf 101165807853624) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 140750240350270) (lf 1908841) (lf 1908841))) (node (node (lf 13892837519) (lf 3342697) (lf 13892837519) (lf 13892837519)) (node (lf 3825639461) (lf 116560715481146) (lf 3825639461) (lf 3825639461)) (node (lf 16174882961) (lf 1071984269629177960) (lf 16174882961) (lf 16174882961)) (node (lf 140203773485263) (lf 1153052359242137662) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759301653) (lf 13087719478) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 918833291573428276) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 9002677717688710758412) (lf 6510288969) (lf 6510288969)) (lf 1144050111280365750))) (node (node (node (lf 1409392645) (lf 3277077) (lf 1409392645) (lf 1409392645)) (node (lf 1466531) (lf 7379508356586416799760) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 116009215262728) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 1153029266679037972) (lf 1876163) (lf 1876163))) (node (node (lf 9597722763) (lf 3408201) (lf 9597722763) (lf 9597722763)) (node (lf 129753983254668) (lf 100066161770526) (lf 129753983254668) (lf 129753983254668)) (node (lf 12249124504285601153036) (lf 1004410480049553444) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7315742763) (lf 140748494602276) (lf 7315742763) (lf 7315742763))) (node (node (lf 88520417976457) (lf 3391859) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 6051171642093026263048) (lf 1744981) (lf 1744981)) (lf 132507192107241)) (node (node (lf 101715094446217) (lf 14228676692) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078618) (lf 7527109350565335220276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007709) (lf 8781388846397831544844) (lf 1007709) (lf 1007709)) (lf 17114816755))) (node (node (node (lf 7231862348606289805445) (lf 3195173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114369164140578) (lf 100065759117336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 117111747289221) (lf 1004410478438940684) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 91270202916902) (lf 7047258181) (lf 7047258181))) (node (node (lf 95117487743109) (lf 3391829) (lf 95117487743109) (lf 95117487743109)) (node (lf 62126769446929) (lf 13691617356) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1004410480452206634) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 1153025969620500522) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (node (lf 105015777091763) (lf 131955623329876) (lf 105015777091763) (lf 105015777091763)) (node (lf 778329) (lf 1044923083607834632) (lf 778329) (lf 778329)) (lf 16443662515)) (node (node (lf 10671579283) (lf 109964250415176) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 8265096207105371308084) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056403) (lf 738678309348737038) (lf 2056403) (lf 2056403)) (lf 14093884494345342271550))) (node (node (node (lf 13356032135) (lf 3211569) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 94568201519128) (lf 12416491657) (lf 12416491657)) (node (lf 57729259987013) (lf 140751649488910) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 134151156957232) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593089371192508422) (lf 3375457) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133602810945683) (lf 12080578612) (lf 133602810945683) (lf 133602810945683)) (node (lf 16174932173) (lf 17181597744) (lf 16174932173) (lf 16174932173)) (node (lf 69826572574827) (lf 1153022671622438962) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954862087250813060) (lf 918841536031588368) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558553) (lf 7600878300367170224158) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777815) (lf 1153025967338799112) (lf 1777815) (lf 1777815)) (lf 134706416615604)) (node (node (lf 88521357582479) (lf 954870335869190202) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 8265096208204882935862) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160135106764) (lf 9002812826777043746830) (lf 123160135106764) (lf 123160135106764)) (lf 141304291786976)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 1008894837821472912) (lf 105562780467216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115624272032) (lf 9371873843126332932172) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101272225) (lf 6789140490831622602772) (lf 15101272225) (lf 15101272225))) (node (node (lf 13490004101) (lf 3440961) (lf 13490004101) (lf 13490004101)) (node (lf 15772115115) (lf 7527172385566955733016) (lf 15772115115) (lf 15772115115)) (node (lf 7181279307) (lf 127557510103144) (lf 7181279307) (lf 7181279307)) (node (lf 66527500738633) (lf 140750643003460) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 26939175854093) (lf 3342701) (lf 26939175854093) (lf 26939175854093)) (node (lf 3557072917) (lf 139650460008506) (lf 3557072917) (lf 3557072917)) (node (lf 1080977173958426768) (lf 1099008065611399276) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16040911055) (lf 9003074065242245660740) (lf 16040911055) (lf 16040911055))) (node (node (lf 10330573011789929414664) (lf 12885426211) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341803) (lf 1080966176693944378) (lf 4228341803) (lf 4228341803)) (node (lf 5973286937) (lf 801728703997820940) (lf 5973286937) (lf 5973286937)) (lf 13872496543863466164312))) (node (node (node (lf 4630683653) (lf 3408153) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 6863008529720864587792) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336097181701) (lf 1004407179635572744) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 1153055654958497812) (lf 1892547) (lf 1892547))) (node (node (lf 10403045515) (lf 3375437) (lf 10403045515) (lf 10403045515)) (node (lf 12819193999) (lf 112160789856286) (lf 12819193999) (lf 12819193999)) (node (lf 15906480331) (lf 1099000915631702052) (lf 15906480331) (lf 15906480331)) (node (lf 15906726091) (lf 9002839860469435924516) (lf 15906726091) (lf 15906726091))) (node (node (lf 720655664502898824) (lf 3375481) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098977826827436180) (lf 113263388508236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 8559928836122088685576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175194345)) (node (node (lf 119307817394313) (lf 1335416) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362559541) (lf 864790092555223092) (lf 4362559541) (lf 4362559541)) (node (lf 679963) (lf 140746883989516) (lf 679963) (lf 679963)) (lf 16846250171))) (node (node (node (lf 4764803079) (lf 3326245) (lf 4764803079) (lf 4764803079)) (node (lf 1892519) (lf 112160387203096) (lf 1892519) (lf 1892519)) (node (lf 8412670170696942895236) (lf 1099000914021089292) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 140748629737510) (lf 7852564549) (lf 7852564549))) (node (node (lf 918813498284261508) (lf 3539285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369155863667154960) (lf 16107536496) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 12322920488879339946054) (lf 122607492284464) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873101) (lf 1062950674377408560) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10182981059645083369476) (lf 3383707) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015642841255) (lf 15033368672) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 140748226887688) (lf 680007) (lf 680007)) (lf 9224480056519836713138)) (node (node (lf 12550627467) (lf 900818892459933748) (lf 12550627467) (lf 12550627467)) (node (lf 11732696719620923932726) (lf 7084387493895012302902) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056347) (lf 1062937482520002574) (lf 2056347) (lf 2056347)) (lf 141304358985919))) (node (node (node (lf 40133852209159) (lf 3162419) (lf 40133852209159) (lf 40133852209159)) (node (lf 101166211170440) (lf 7379508360984463310872) (lf 101166211170440) (lf 101166211170440)) (node (lf 12101532535098123534404) (lf 122605479002132) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7047274535) (lf 1098976176351641650) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 109963377180726) (lf 133603213598867) (lf 133603213598867)) (node (lf 13893181585) (lf 1004407182856798264) (lf 13893181585) (lf 13893181585)) (node (lf 69826572574799) (lf 9003074055346641010738) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691241495) (lf 878301993096364056) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023605) (lf 7084387480700872769566) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 1153051256106614792) (lf 1827015) (lf 1827015)) (lf 134705476960436)) (node (node (lf 8191075032088930599054) (lf 954870336271843392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551866527) (lf 7822284280641524072506) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 1153025967741452302) (lf 1040479) (lf 1040479)) (lf 141303352131776))))) (node (node (node (node (node (lf 548871) (lf 3293443) (lf 548871) (lf 548871)) (node (lf 88521357598865) (lf 116561319755860) (lf 88521357598865) (lf 88521357598865)) (node (lf 9371810785588751548574) (lf 8855337977568157040698) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1826975) (lf 1153049057485979662) (lf 1826975) (lf 1826975))) (node (node (lf 9740205138888510980100) (lf 3359031) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127555698196616) (lf 8855247886883911794712) (lf 127555698196616) (lf 127555698196616)) (node (lf 15638012103) (lf 1098994317488193556) (lf 15638012103) (lf 15638012103)) (node (lf 15638257863) (lf 1098979474886524984) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124972175) (lf 3228003) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 131953610063926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16174915785) (lf 1004410481794383934) (lf 16174915785) (lf 16174915785)) (node (lf 140203907735787) (lf 9003056044246666379320) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 1597612) (lf 10671546515) (lf 10671546515)) (node (lf 101717107974297) (lf 9371810767442782191646) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023575) (lf 639588116121894924) (lf 2023575) (lf 2023575)) (lf 8121147447))) (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 140750441873568) (lf 1144030862041350228) (lf 140750441873568) (lf 140750441873568)) (node (lf 876645) (lf 1098959680723877908) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3195205) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 9371864807339775852568) (lf 130303739125901) (lf 130303739125901)) (node (lf 8634004080183119200394) (lf 17181179987) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257865) (lf 1071986464424575084) (lf 15638257865) (lf 15638257865))) (node (node (lf 1225005488064806920) (lf 3375473) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702591025331) (lf 123158187999296) (lf 134702591025331) (lf 134702591025331)) (node (lf 680003) (lf 6051162634893771505672) (lf 680003) (lf 680003)) (node (lf 62129856946225) (lf 9003083092232709718120) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520954929301) (lf 13423108168) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911276715) (lf 7600878312461798129716) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1071944681640542220) (lf 15101272265) (lf 15101272265)) (lf 13872496542763149099064))) (node (node (node (lf 13221568645) (lf 3359007) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 8855274904083629555728) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 1099000913752653832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 855774099891798052) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3359055) (lf 1155085) (lf 1155085)) (node (lf 16040386703) (lf 10604183582) (lf 16040386703) (lf 16040386703)) (node (lf 13758931085) (lf 1004410480183771174) (lf 13758931085) (lf 13758931085)) (node (lf 16846250155) (lf 1153049058962374692) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 139651667968076) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704470204565) (lf 747685508200841224) (lf 134704470204565) (lf 134704470204565)) (lf 17248952553)) (node (node (lf 7969822186296669536392) (lf 107213927727134) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 8855337974269622157364) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 1153025967607234572) (lf 1827037) (lf 1827037)) (lf 1711434936395595868))) (node (node (node (lf 9597689991) (lf 3326247) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 10201530392) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893181639) (lf 122605076348942) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 97867272699952) (lf 15638241477) (lf 15638241477))) (node (node (lf 43431850270731) (lf 3490135) (lf 43431850270731) (lf 43431850270731)) (node (lf 92484965266054652776169490) (lf 105565196386356) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 13893165199) (lf 127558314950704) (lf 13893165199) (lf 13893165199)) (node (lf 132507057627309) (lf 1062977062656868400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3539327) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 810742501530304542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 581655) (lf 1153011673687425032) (lf 581655) (lf 581655)) (lf 8121131093)) (node (node (lf 10551960982613777399830) (lf 954862082686615587) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 864791192066850870) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 7231862345302922264590) (lf 794717) (lf 794717)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 123705863954577) (lf 6641512492847125954576) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356228145) (lf 8855392020763685584954) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 87970862727188) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 10268778631) (lf 3178813) (lf 10268778631) (lf 10268778631)) (node (lf 10994736881380117200906) (lf 819738703118647320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13490495625) (lf 10738098224) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 1062953976402378814) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706443) (lf 3211625) (lf 13892706443) (lf 13892706443)) (node (lf 3557187605) (lf 109963645616186) (lf 3557187605) (lf 3557187605)) (node (lf 16174915729) (lf 1099000917779185732) (lf 16174915729) (lf 16174915729)) (node (lf 140203907735759) (lf 1153051259327840312) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282159239) (lf 13087703092) (lf 12282159239) (lf 12282159239)) (node (lf 12953526453) (lf 9371900839435329765406) (lf 12953526453) (lf 12953526453)) (node (lf 5973385289) (lf 1152999579327774732) (lf 5973385289) (lf 5973385289)) (lf 17114783975))) (node (node (node (lf 1409359877) (lf 3457297) (lf 1409359877) (lf 1409359877)) (node (lf 1351843) (lf 837764098355052560) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 1004380791356112904) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1153019371074240532) (lf 1892581) (lf 1892581))) (node (node (lf 2885804043) (lf 3342661) (lf 2885804043) (lf 2885804043)) (node (lf 1062944631225090188) (lf 9372026936926361485336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285601153092) (lf 122606552743972) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1080992019110461640) (lf 140753461575790) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 101716973625493) (lf 112163608428616) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 8781280757807751200776) (lf 1728707) (lf 1728707)) (node (lf 1657386792662171696) (lf 1153055660864077932) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 88520954912905) (lf 14227767331) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 819754096281436212) (lf 138001260109995) (lf 138001260109995)) (node (lf 778333) (lf 738667307924226060) (lf 778333) (lf 778333)) (lf 1007723))) (node (node (node (lf 11074183301) (lf 3490079) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 86871619387416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377215173) (lf 1004392886252634124) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1071946882005975076) (lf 1876069) (lf 1876069))) (node (node (lf 1207006482650996740) (lf 3490127) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 130853293572238) (lf 12483657786) (lf 130853293572238) (lf 130853293572238)) (node (lf 130305886822541) (lf 140752454991910) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 140748628820006) (lf 7584194667) (lf 7584194667))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 13825409102) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 828750301493657608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 111830139851395719213236274)) (node (node (lf 2080595987) (lf 1144001175226966046) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 7822347327737772490804) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 1153051256375050252) (lf 2056415) (lf 2056415)) (lf 14093884496544902529118))) (node (node (node (lf 10134610055) (lf 3260715) (lf 10134610055) (lf 10134610055)) (node (lf 12416508041) (lf 819749700382408728) (lf 12416508041) (lf 12416508041)) (node (lf 13893165191) (lf 1044957718626762766) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 127554087092272) (lf 15906676901) (lf 15906676901))) (node (node (lf 43432789794827) (lf 3440987) (lf 43432789794827) (lf 43432789794827)) (node (lf 133602945179827) (lf 116560312827956) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 134154579509296) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218401956012) (lf 140753461166128) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 954846693886673028) (lf 107213927612432) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737953558581) (lf 7822230222052832739358) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827033) (lf 140746615554056) (lf 1827033) (lf 1827033)) (lf 134706483601589)) (node (node (lf 88521357615255) (lf 1008906378532012067) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114341567) (lf 7600977392753112088630) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 882783596853985294) (lf 15101305045) (lf 15101305045)) (lf 141304358904001)))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 1138823) (lf 1138823)) (node (lf 123708011454617) (lf 98965710602256) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101304993) (lf 1098966279941685268) (lf 15101304993) (lf 15101304993))) (node (node (lf 9731907717) (lf 3277119) (lf 9731907717) (lf 9731907717)) (node (lf 102815948431499) (lf 7822284261949826400280) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 116010826072120) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642343) (lf 1062957274937262148) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7600770206283894702214) (lf 3178861) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825639445) (lf 123157785346106) (lf 3825639445) (lf 3825639445)) (node (lf 16175079569) (lf 1099005866588143720) (lf 16175079569) (lf 16175079569)) (node (lf 17114718443) (lf 1153055657777070142) (lf 17114718443) (lf 17114718443))) (node (node (lf 31337759301641) (lf 12482723875) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 1008905284121002036) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8120967257) (lf 738678309214519308) (lf 8120967257) (lf 8120967257)) (lf 66528440295481))) (node (node (node (lf 2483134469) (lf 3293461) (lf 2483134469) (lf 2483134469)) (node (lf 1315079680977813508) (lf 7822230214356251344912) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1613893) (lf 1004392885984198664) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9003056024455457079316) (lf 1876131) (lf 1876131))) (node (node (lf 10403029131) (lf 3424585) (lf 10403029131) (lf 10403029131)) (node (lf 12819194023) (lf 102265185058846) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939107644646129676) (lf 1044957720103157796) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449960491) (lf 6789203550022498926628) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 828761849185206420) (lf 131954818023496) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135043605) (lf 6124958618387998687240) (lf 64327135043605) (lf 64327135043605)) (lf 141303419363565)) (node (node (lf 119307280490633) (lf 15033720928) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998013082) (lf 7600896326860307644468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761883) (lf 7010510422517748121612) (lf 761883) (lf 761883)) (lf 17114816747))) (node (node (node (lf 1105927) (lf 3227941) (lf 1105927) (lf 1105927)) (node (lf 1324114368157466630) (lf 102264782405656) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412670172896167502018) (lf 1044957718492545036) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 1044926383753330726) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 167130062790672) (lf 13825835086) (lf 167130062790672) (lf 167130062790672)) (node (lf 61028197556295) (lf 1044957720505810986) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584194637) (lf 1153049059365027882) (lf 7584194637) (lf 7584194637))) (node (node (lf 46732801155093) (lf 3506557) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107957927) (lf 14228062292) (lf 101717107957927) (lf 101717107957927)) (node (lf 729159) (lf 1062937482117349384) (lf 729159) (lf 729159)) (lf 16846348531)) (node (node (lf 10671579275) (lf 123158389948512) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 954862085102796852) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728667) (lf 87970460073998) (lf 1728667) (lf 1728667)) (lf 115457101795695841518534718))) (node (node (node (lf 7305658333200028598407) (lf 3244337) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880997) (lf 6715425574329711493144) (lf 15637880997) (lf 15637880997)) (node (lf 40136939708425) (lf 140752454795278) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 17181179952) (lf 1892455) (lf 1892455))) (node (node (lf 9961593097067841052682) (lf 3408225) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 102816619585683) (lf 139650057355316) (lf 102816619585683) (lf 102816619585683)) (node (lf 13893214353) (lf 17181696048) (lf 13893214353) (lf 13893214353)) (node (lf 62129856929871) (lf 1153025970157371442) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1237015) (lf 10939990040) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 7822239229252087496734) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728711) (lf 8781695088973470040072) (lf 1728711) (lf 1728711)) (lf 134706416484532)) (node (node (lf 105014166282391) (lf 1008908577555300387) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 954863184614424630) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826911) (lf 9002839848374808018958) (lf 1826911) (lf 1826911)) (lf 141304291786944)))) (node (node (node (node (lf 1204363) (lf 3195149) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079192) (lf 109960827043856) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 140750441922744) (lf 1144026463994839116) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345441441) (lf 7231862348601457147924) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10268844169) (lf 3506497) (lf 10268844169) (lf 10268844169)) (node (lf 129205167022219) (lf 7600959361861928157208) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893214411) (lf 127558315409512) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 1062977066146562152) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 26939175854089) (lf 3162479) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852171301) (lf 109964048269376) (lf 7852171301) (lf 7852171301)) (node (lf 1080987069697327248) (lf 1099008066416705644) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114718415) (lf 1153051260133146692) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330573028832560988180) (lf 12886237248) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228341787) (lf 1008922876307046484) (lf 4228341787) (lf 4228341787)) (node (lf 8120901657) (lf 828750301762093068) (lf 8120901657) (lf 8120901657)) (lf 13872496543863466164280))) (node (node (node (lf 4630814725) (lf 3424537) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 9371765723749927010320) (lf 12148121765) (lf 12148121765)) (node (lf 55531042054213) (lf 1044957718224109576) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 747687708834709540) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3391821) (lf 11476787339) (lf 11476787339)) (node (lf 16040583339) (lf 113260301500446) (lf 16040583339) (lf 16040583339)) (node (lf 13758980237) (lf 140752454975524) (lf 13758980237) (lf 13758980237)) (node (lf 15906726059) (lf 1153025969217847332) (lf 15906726059) (lf 15906726059))) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (node (lf 1098979476296204436) (lf 116561923440716) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762974708232082422267924) (lf 8781289765007005958152) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 17248952559)) (node (node (lf 119309428072601) (lf 1597560) (lf 119309428072601) (lf 119309428072601)) (node (lf 532539) (lf 9371810779537410097204) (lf 532539) (lf 532539)) (node (lf 1007691) (lf 9002812825677532119052) (lf 1007691) (lf 1007691)) (lf 1144052310303654074))) (node (node (node (lf 2617368583) (lf 3162407) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 8412670172895966150788) (lf 140752454778892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 93469226172458) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891648401546) (lf 3359063) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369155863667154960) (lf 1409144) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 12322848423038629232654) (lf 122607894986800) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057873069) (lf 1098979471933243440) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968418983) (lf 139653010145376) (lf 135801968418983) (lf 135801968418983)) (node (lf 679959) (lf 6125057697579801018376) (lf 679959) (lf 679959)) (lf 2007157)) (node (node (lf 837756402512576650) (lf 900827139937992756) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 7600896327959819272246) (lf 106115691405495) (lf 106115691405495)) (node (lf 9224371956932425629850) (lf 1098966279539032078) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358953199))) (node (node (node (lf 13745036271621) (lf 3195187) (lf 13745036271621) (lf 13745036271621)) (node (lf 127555698213028) (lf 7527082313574408159256) (lf 127555698213028) (lf 127555698213028)) (node (lf 12101460469257547055112) (lf 950360686377500692) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449927719) (lf 140749435043890) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 112162400469046) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16175079631) (lf 1044936275599712312) (lf 16175079631) (lf 16175079631)) (node (lf 69826438324303) (lf 1153055656971763762) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893331) (lf 13087522846) (lf 10268893331) (lf 10268893331)) (node (lf 66524279119897) (lf 7600896314765679738910) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023647) (lf 1153055654153191432) (lf 2023647) (lf 2023647)) (lf 2023543)) (node (node (lf 8191210140627843104918) (lf 1080971125838446656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819292319) (lf 9371810782835944980538) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 8560172033800502018062) (lf 778271) (lf 778271)) (lf 3162371))))))
set_option maxRecDepth 524288 in
private def p41884 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f1a850cf6d127d427e04a808b005142763b587a0a137149421c85389f7f3efc1a6509992ba221a84bc93f0f41425638b908e9f7f3efc4435093a04624f2848c46311bf257446f856aa11f1e2c3c7864ca11b0b841a6508ba04e104a844c5c32039421e3af87a0a10b0fec1da48a191462282841c963119b24bc46650818106068a82cc5ff07b6416283fc36d083941f63b487a09e9b1e1c1b98f4ca0f70f9421150798bf21e1c3d983d70c1f1f44812860e9eb73d6c82550778c0e07641f18105040141d630383fd1e9d15360b4854ca0e7166c838c69f0f49182e2ca860aa0df3cec014506d8aca1202835c7ab203941a6041819ca0cf181c83350598f5641647a2506787c63d3a832c10504493f862968fe0a0c73cf40bc890103ce21464518850a0c30d34444c9431111417e0cf905d91f220fe4a1883ea0b71b5c79750598766407282bc2e107693fde7fb895aa0ab181c1fc8f4ea0a70fe47f950518c0a0fc40ff85dd0fc940b68168846a09f1edc3da864ca09b14c43da875c8c1b17e4306504b8c0a1ee41fe87eaa09314b42f9854ca08f14b42a6454988961522822ce81082239aa821c52d0a9123f647f88fca083052417f4f599eb2067a81fc605080a40f638887e8a0771c5c32650398e2e1c6c3265037810611fa81ac2bb076140ce38887e2a0630bac1d8470b8e0e1c2c326502f86e20d32803c5fd200d40b64ae88f4a05706340ff50078c1e23d44ae884712b6401a814c1d701fa07f2805c5930a4a402a446c8a31119409e47e88ff113d403680688d4a04b23d4811c95d12b540861758364a03f17f43c483d10fa140762fe878907b61f4280dc29d0c9940661fa818d1e9d405e132836aa02b254c4a850138906404646a88b592a622d246bc94311ad403e292858d0a7a3dbc54d500d92a6257a805c53d033e402646a89531079401e0f385690fa140161fd87e4a0071a0c3f15001830a0712427c8ff109d3ffe1e381e69ffb1e847fdc8fd11fe251a7fcc8471fef257444d4ff5830a1e441b24ff383023d3a11dc03f04753fc62f9844b0a953fbe1c0859f0345217e043885f1296204a347c6910d1e16227f6c7b91fd71e443f24fe98cb61b6a48ec2950c99225e4a3884391fe210a431c67110c5038e16b891d10a9037e06f800f01c521be44b892310dd3f9611a8fe49fc719c43ba486b8d6e3f8a312c05f044e21ac12b86250c5608e47ee8fe290d7089c42f886112962534429886b0472189c7f14fe780de1622449c92311253f960a4832d1f293f8e057828c9fc317bc2a64fdf885612b42244fdd90d2214a7edc235064e1d5418148ad91e622b27eccfb110a5130626084d10bbd3f5e33587749fab01240b64fcd815e3f3279cc6b71e713f4e113865f063e08e27e8c0ab023a03227e7c89107893f3611382889f971c8c3754fc98b46162211bc227046d3f1e32b8f348d8701443614911927624427e2c1dd03b600a27e1c3e107613f0620882d8903f253440f4fbf92ba24f23ffc7ff00153ef608e82d69f77076c1da487d90be252c43982d68ddb19bc376480190fa2004419815c88bf10c4267845e9f7320cc7dbc94b10f921160d188119022211248bc62d122e252c4814fb580e616227d9c43108bd01d603a8588923b253443a480b901624727d8c94b10bd218e2a3877c9007200c431490b8c5a202c48544ed886601cc276868b08e13ebe3758fad8d761af42ef4fab85b23ea642f894b10e5099e326802904ce193401487931f4f063c1b44fa58eaa1dd235ac6b505153e8e05682889f4321847cfc94d10d53e760a182e6911f02b41e2828910d2223a7cdc86910393e6621880530cea116a41bc43100a619d422e425584520952404c809106d21a64a5886890ff21844a6887e9f2f15d41b4482391e6208a454c93b11513e563aa83049237246c42bc93b10ad241e40189070c591bc6434894b122d1bbe37786310de13e4e4ae88469f23199c3574f8f8ad6212c4a188e29f1b1d5419587789f171da45e04e21863e0c847104f8980b619f412b4f87850a09f433486ae9f0b030c2ef4f838eaa19943b94f818182177a45cc7830f4a104c407c94112862272406c945128e203440788b9108612042b381a09eff25147bec92f11713396300852d0b421622671cce519c616227bdc3b91ef31ef43dd864c9eef3d4c1028f7583ae00a2361c4310a8e19c422f46c18d861b042ef4f738b56071a7b8c5ab03913dbe47b8f6d92a62352258c49b0961129625284ee9ed708bc1188282919f203c4674f69842e2ae27b3c3931ecb05a40e345638ad2158c3e84f6385220b427b0c291076d3d7e3dc87e6868b353c6a383451a993d7630287910f721fac7adc2c1076d3d66423895d10753d5e2ff81d30f6607a47aac7d10767213c47f896483971b242ef41c1839615d40e043b1876617741d84f53830e07541024f518cca1aba7a7c1d903fd3d36171834c9e97160c2b98f49814a125a7a3c59f06f21e825f3c3cf1e8916be1c981c68aab14942aa85af0a792a6e2fc858d0bc6183a547ca8f1e8e2f9c1b88bbc951f2a6c547836f15113d1e1bd8375175d3d160be81e69e8717e42cc86129e83179479fc5f91e7b16643054f3b816e02ec2ef4f3984560e741454f3782920c0a79ac227047534b679a8037006234b279acdb1005a358a799c04901b9) (q (ReplayFast.packedGroup 6 0x3d1a8a1d1430345452e0298675049d450e41f9142a2933fec30951478aca11f28a2c69f0f4d450e47c8612a2833e4c47a8612a26b4424484869f08fa15943d250ff89361372869c695050d427e12c907985d60d82807c05108b53f7e08290c69f4709641b044bd897a177a7cec6fd09b93dde02180470a953da603685889ecf1d7c7aec1510a9d3d5e027854e92bb1d7c36687c692a70624014494d918e22f24a5c5fb2269250e2d2909e901b1674406488f8456223a4a0c6071eed24ee0e990d29273074c87f49378bc6403a49ac59720f124ce1f98f5c925f0f647ab423b8cc208ea492c6591fbd248e1168f9c923f08ac7d146b584561ad248cc5a51ecd23fe1058f6883d317fc0f442538452094a309c5f90c250ba611682e885cf08b417342578452095a146c22b05190a261158288851708ac145428f84560a3a222c42b0889111e2158446889310ac224453f8a4a14fa11cc2270471137e2fd84de8a7b149429e45398a4a14e2308c5f90c211f462fe87d083db17fc0f641e58bfe07920f5c5ff03d51f4e2fe87d28f9f17f43e747d78bfa1f5a272c5fb09c9138e2fd84e289bb17ec26e44e18bf6138211ec227047923a647f88e8916323fc45848bb91fe22ea40bc93b102d23ae4a688ea914f25344534855929a215248ac94d1231230e49788c2905f24bc417474f92861d3a470c94311c124264a1894091df254c47748e592a6239245fc953117d23c64ae88f091cf2574473489991322492479c899122922be44c88ae88cb23cc232482991e620a240cc8f3103120d649188348c5b252c31647ff92961ffa482c94b123d20964a588248e9f24dc3a7490392721d3a478c9330e9d23be49a874e8c5b240c31648ed921218b2475c9050c59171647785c491d323c42e248e791d61712472c8ed0b8915ae472856a91c723a42b548e191c615aa458c8e70ad52016470856a88cb22c4232400b900a002a89fc783219f1ecc0e990ce8c1717e4305513d82fa079e2ff81e68a93168c2f98548a27706040ff47d58bfa1f527a3c7871e8d2f9e2ff8be6a00718148015041846a41027f9c6071fe521ae115886a9f1b19cc7c64f95846a3e527afc6051ebd129630184a4849f08bc12744578862115a22ec43108b91d76298875c829f14cc0a746238c02188a2a8c52d0aa1152e296854a8a9f14b42a744a7886a129a22cc43108b1116e218845a88e310cc23842a184660a82277c60309dd1fae30287ea8fc718143f147e78c0a1f9a182c23506090c1e11a8306860708d418142ff846a0bfa180c23506013cde11a8f368407181c10141fd8c0e07f20ffc60703fd080630382008fcb18143f247e98c0a1fa2863c3f5218d41363c5904c9ea7181c7a9513982fe070a89bc18d07fe08163038204a07b18141e3903ca26b07942e084dea2671b5c7555131893612ba897c5991e7b17e40d1905d1e7944b62cc8a9b108b2114480512ba1261e82894c17b06a1400e3c79002a1e3055c87851278c06119c2c450058c0a401284fc1c50392058484f50298c0e40a2873c3f5031a0d9245bd0e7116d44964ab88c591fe2312451c8a312ad448e23184b108fe22d645a88bea24318143dc9004a23f404423e40fd81fa0404014511d830241d2869c17921a5446e0d188970f4944661059018a22f0bac19b51158c02082c7f95113927e1e72888c38702d242c2887c5ff02f2079a7fbcff7082544360a89046a21705440e25109928622da883d05d033544163d2893d12b725742fe895b0fa143e6302871121f140ce3029032910324ec44051038f6617f41eb87890fa1401e80391018ab615647aa50ff8b2e1ecc1ec9006a1fb1e1c3d24feb8c0e100c7f550fb818e12d287cc4050fcd43de30385cd080a07fa87ac8c7116514ee292853aa1e706041038607078e041410150f18ed6402a423c517043506960d28846a14f17fc85350ef88723c6a876c463090143ae39990e99282439e4a1892aa1cb08bc19c4807801623cc403495187ee2542831c5ff20c5438e0bc819e9fff17fc3bf85691ffe0d927a2c5ff07b63d12854c6052151438629281510a79236e7be8840914723fc46d4831914620c2416c83f1059231e4ae88c6a1bf1a0c39041a592ba249a0cdc1a50ab6066a829c6010416414a86ed023124d436e2ad855906a1152629685489fe314b47f8492d925e24b24a8c2eb12a13d3e1fa818d03b2181c7a790650409436684c88f4910f221c4ae90d79136104a86ac045067d434e3d88783219d25461c38ff48a9b14b42a6436386c62542868c3f703b23d7486350cf87b23d562fe8f54a173167c85c50cda1421e82865c2eb07620aec1b050c982d6058c01450c78c0e06340ec8204a18b020c861c69f090143062c2858306c93fb63c8860507ee3fb43dc90bd0fd542fe2ed84d2a17b1c443fe50bb8f420c840cf4ffd8b2e2a6c3b58ffc8c1f17e42f387ab0c1d23562f588d4a173067c44b87a0a16f0f7c30087f11fd90d8e4a9893e86c30d842c3836291ab1eac3c185250b221d9c46a50b58fde1082859d06d0f393d567aa81e6a1630614857c5a5038942b62e585cd076942ae29287670a7940663039018a1530fdc7f650a783ce3fe4209502b8b4a41222e3c5cd0b8e40aa810c3f7204142960508f7091ab14f446a88db12a623fc49f895f12ae1e743e790a38e4a) (ReplayFast.packedGroup 6 0x455a91fc0ed247e1382904d2a915b53ffe7ff81ea81d31b5c3e385c30b7e1ec40f284b5078a02ac0749208a5532a6c47c8909159a453456f4fff87aa07942e18ffea54f0a741db52a581da048a912c0ed03c943063b38ade9adb23e441f88f5213205ec0cf81a302a201e419d8285173f0b84128834e94e72b445388b9315b62a6c47b8f6d14a229cc9058aca94e72b445398adb153623e448488f71eda23d47c985eb08e60c245cf8adf0ece46548a6853d244a10dc566819915c22b441f585eb1eda2b7c3b3853d02a240546b692a521823e0c19b826d06c14a960518a14a1830a1c24b8f8d218135b63c883eb06760cfc11a82ef05d6091c50a8d6d130e1a9c827864d0e2e1faa6b6c0a3159e35b46bc87b1236948963d58f6b1fff40547b685eb0a7214f43e3803d078a1b5c3698891115211127b5c1d324492e7e5688a7315b62a6c47c883f121223dc80a88f51f2617ac0bc81a300f22b7c3b39195229a1e9c3d08437159a1a543bf84970b0a10cc2348b9f1e221a5477082870e563e343e385c31ffd2e7e34a8f6b0e461fd420c828706ca091c19582ef0c9a413c76f87eb0e561ae47864b998dae2b525cbc3e7083d29ce50a820d156129c65398a710b322e7a539c5930b1a29ca5c9cad915be0e3c3b3836d07122e4c5cc8b9714e61e1c0bd91d697272a6c47c89090f421e1c53791ef17251c66457885c8e2b1c6438a864ca54711c42c4517182fa45c2950c94f0f8d4a7e07691a4a31714e48c584b8a53b23144b2529b8f62239a93ec909221223843d2848102ee0db493e529983ae042c0fe52979162251a94ac17d252741ac948c78911c22582923d24703c94a3e4838890a51b19947a8928b8c761dd2944c67108ad4a1e4288948a50b251c47e860ca5071d4c3ba528186e61e8293fc7b90fd549f603c81c8a4f706140e45279a052250a93bc08f0306070a93ac5f32092152c3af8437228d49ce4849109228d483636b920d095d49c647e8610a4df126c473526d8ae6161c0e1526b809a1162934c5870389499e07681e8a4cb118c87f51878bc6163421c9186a4c70814930c10b022200a292fc25b00ed497604f81c0a4b701e41b681c0a4b3027c0e4475d85f21d7292bc7eb03e6177a92ac5710b0a071a929c78922f9467e8848909233d494633a8fb29ffb1e1c7fe524f866e3e0c19f524d8b0e0722925c8cd11f549260c081c8a48f159c26f524587aa490e0e9913ca4831bf427184e10ace48fe2e081e4a47b408c463923b8f561bf43e7856509c548e637987eaa46f01ac13f5235886e1d7c82152338b0613ba918c40303fd48be1bf87a0a45b23344b187d4a02710e42f490130a7548ae076892ea453433429e52278de61f3a912c3d9221d488e026845aa4431d6c79b48a391461f1a90fd1d512c5487626e90830f9d486e7bb8286a43320fc8dc49599022256290bc58703fd48560c683ff03fd484e23180ed242646e28add15b0a79484e8848480a423442423f520f896a48362df87c6a41717ac0ab876d0a794826449800aa40f10dc0a8854aa36316743af8551086e120c8d8847ea40b159c0d140eb8f22100c3f540e7824604a407580e705b2201c43c5087a10e411a8b8c1d322e1480e03380a6a4031eac8f3c78323cd47fe0bc894b81da252a8fec0a723f700640b651f9880a47de3dc87e4a3eb25840bd88e0a3e7233442651f182ae402a870c75f21c147be2cc916782ae459a8f6c7ab0f9d47ae1bf819f23d315a43d051e78dfa1f3a8f2c38522ad435602190d4a01340240cd51e38f1a0bbc3ae51e18b7e1f3a8efc5c30fa1477614d83b6a3b73e4c8119089a1123d128ecc79108021f928ebc37f0ed6055c85c490f8d66194435186db122a243a8eac8cd09c1474e3d591d18f061f3a8e7c4750f3947361d785dea39740748498f46a39346a444b90fca38f076410251c58086029a8e1c01f02d9470631d8772a37f120c8ded0110a7146ee46384e2a373212c465894aa36f46a444b8f46a36b1cac3e351b387b6466c80e51b18ace1e640d151af8f6646b63c187d08d831d7c88644eb8d8213ac25350fd86f243f28d5c439232946a60bd83790345469e3c1860ea34b118c26f48eb8d4223ac48751a3808e11628d0c0671eee029a8cfc76721671a7c859519d858e1faa4a9c18f12a5466e4b2884f03d546668c988d2a32f3e4c47a860ca32b178c3b38f6f95363dbc29c51939f2607928c8d0250c19463e10085870bba1faa8c6c4390a7612bc8c5c8c311b1459e2f1876b22cd462607284e0a30f14ec7b688f70c19447e2f48439223e14ea474c8e912c9461626e872d119f233c49848b588fa22d42575177a2ee1faa8c1c463218546060c38028a2ff1e0c8bec7ab0fa145ee2ed84eea2f31b5c39751778de6138a8bac8e112c21f5a8b9c07903394286338845a8efb428429c47778efa18cc3bb50978b261d9c2f5853d20163db42b49096a2e31ecc1ea8f54a2df1e1c2c985250ece17ac7a3893d127e237c7b684770a7145b624d84dea2d7170426f51698bc61d9c8b3c60d1ede14f28b2c187029d458e40388eca2c31e443f2515f8cce116a8aec72509b9456e804819ca2b30964169515784b20da27d3c25f1f4d451e8a3879ca2ab1b5c39651538d3e120a89ac909226a451421b875f0aa1454612c8284a29f1ffc419514d8ece))) (q (ReplayFast.packedGroup 6 0x55c98d93338f0e1e0c58551cb8b3e2c0c5aa933316b205ec3b487ab0f42472c49e8ac12132408c98b9201162a4de45a4539387da4e3e0828202a7174e2c31185730aea414294bd2970f494e2e2e685cb07e2485c1f887e4a70f0e249c38b03271617342888b33271e118c9c8538fa71e145c512538f8a22142c59f938f272313fc5a4538f9666020c24d938f1196137c07280ed15820fb4100538f8b3e4e329c5c7f30a222ccc2858b3f0b3e188c28b84ff0aea28945a4808308c6126c9c584df11964e3641f91a8a71703940768ac127130fb41015387a6ea055c3b59363071e1ddc70b50918bf64242866c76721994e163888748a6eb4dec9ba838f0eee1d9c758456b9efa15aa9c1c49b11c94e0634f8ea4a6ff4c94377537d92121e929bdc38f15dd4dd61c7937515dd4de60ec9377822a08029bac38f07122b8c2c887f30fe20e3c1b6878715ee17ac3b387ab0f4224f449f9023202a1f1c57986d724022bac2798aec9e4310e43b38f20a6e710e474e53718bf6118c94b536f887243368668538a6db05f47a6536b8fe23ac2997c157265d4da625385dea6cf213c445518b8bd210e48c55365861a38329b1c395071e05c27a6c3d51e994d862f5900aa6bf1ddc7584ddf823e377a9aec3ef08453d660be8f5922794d6e3c3931aa6b30a8416093578f6e1faa9aac85710412e0e1eb83db17054d4e0a28190a6a3013c9a4c673049d23762cb93488a7f149429f88d311ba3db446f8811127e068423c87a2a69f05e47ac910ea69b01447d952df810644ba8bac46322e914fe29285550a7e4d340d0883b1022237c4a492dea69b11dc23d88df127a1e8a9a5c5b50c194d262c8859f1551124e2f4853c890f124c2438588a68f1a1c3428588a68b178c29e4aab9556166461053438ce61de2995c8bf09694ca6994932aa6831e240bac1750c194ca61889328a67f05ec0cf532ba65639f299ec19f20ba183299dc78326354ce63b585e9245114ee21c853aa66f1eac3b491caa66b1da4895c7ab22561f42999c7830f0e2fe2998d2850f414bd62cf8909107e1e942b4819ea567167c9594b798bd61db497a900b02f22de2997c5eb25e94cb60578288a6570c347285329863e390a993c5b70b6a3d52992c3e11ec14c8e14882aaa6430a441dc531f8532193298ec88d12cd4c6e2c887670bd648a298cc17b21714c5e1eb8f4ca62b169c31153139e8e4c468499102a61f11ec74e4f9f9f3e21d2986c7872256440a699cd811a6604846eb530b814a0e340c28f70a6130d84194827ca567179c3b492b30c194c1e47c89091adb0de487e8f470d2a1d7c6b6417592b623d20b8c175002205c2982c7670f414bd60bd876d25e94c0e1f2841ea6030f7c97fc383083d4bee2c7918ca5f302fc01452e7822a13ba963c3e90706431c958c2eb06c20ae41d846ed91f224247a3875f071e4ac2074c6bf0dd9039e56880e901ce08445288add15b21fcc558817915be4be456692e7216e4bec57092c715954b9e3f98acf12764b9c57052fd8f224b8297dc3830fe629ca97cc7670bd6164c558817906f2402c0ab8acb25f22b3c96c8ae10f56472a97cc78706f205e41ea92451096242441f88890f4646a41c783510d2a01e497752f78e221f9a97ac37120154bce1c7841ea5e30bcc32652ef84a20a12975d1db11e94aa61a69099107529c621a85de81cf29c40748ad114a22b7456c8adb1302261429285e30bf24aa49758ae10f562a6c47a88f711f224047b69015121220c456f8767232a1e0c29e87c70f421e740aa8153032a066446f847515a613ec283851515ae2b5450a84ad01cd4bb61ef841ea5d72b74974c7ef25cf0fac97152a995b62b649548a50a45f1da491752e58ce61dca971c389083d4b8638887e8a5bf11d43d152dda592183296dc7ef25b30f9496bc7111ebd4b0e8a691bf9ff62a6a539c3e1083d0ece1d987d481d32b445398a5115b214941088ab1043228542f580e9159a2b7c3b392c315c24b5c569869f237d4b0e0bc83890bfe44fc46a8acf02ae0f7c96152d78bfe42dc2828acf15aa1ec40e986d70f8e13e44a7926f15ad46fe2c98179010646fc21c8ad509e6484c56b40e98bd629442c98ab102f226144c08a1515be1d9c1bc878725aa3d1c84b91d7010601fc49e893f02a62b4c7c9850501d22b52539ca7315b54b563b391b6a5a70fbc38f87e894e729cc5388a5115b22b4c54d88f912122b7c3b39169233e06648a252d18b0e0812967c0830d3e4722966c26300514b2e82787e2a5930f545c9c1d311ea3e4c89e4a7395b62b445388b9314e615d42b98a5115b22b7c2f18a9b0ece23d447b88f92046405448492ad229a2b8456683eb22ad4b1e3c191d6a58b222c444884f2113258484452c3a13e2b2a960c1d307b21ecc80352bf8f061e8295ec25904fd4aee1428093013a00a295cc07904f94ade35386ab0c994ad612d827ca5673fec7a34a7394e62b62958c8f912120de43c390fd255f1a546b64a7394e62942955c71f05a5482647688ad088929ce5398adaa1831ee41da40e9917e40540744a73a41229cc08c85eb15a229c45c98a9b11ea23dc47c9023202a242495590c115be4ab457083eb0f221fa43f285dd043a063410282c706d14ab63d587830f8e1e7439287cea55729cc904811915a229c45c9872308321fd43c8821d031a) (q (ReplayFast.packedGroup 6 0x167c3608f46976317b49db4baf8f1241cc49e902314f92e9e2df84dc94fb48045764a318f1216842f78a7d178605ec2cf86fd24024e944b0875f107e4432406ca77175e2eb45d88783101a2e9c90093bd12c217b49dd480d8b3e16842f7850109f228c45d180830d3e41cc406894502a23df42a5843709054ef63c19201276e25849ddcba5121214148398ba2a773080c2ed858509dd1b06360819ea76f1eac36b85a10bde126c900895f117e405425792350f8d4a7624d86fd096a4a743e753b18b4217bc9d787551e6e4ec298cc78726314ed63aa8fd6a76716842f793ada0864eb4823510da21a067a9d8c7750ce2152a9d7d047208605249d6c05102d94eae2e585cd076d421e3c3859f248a074c4258f591212054484353a985220ab29d3c25d0d254e963d590938f42424c3e753a38e221fa43f385730f1e172c2a590470ce2413a9d0c38f15e14e7e290851f273b168c7f8539b8d7a129a9bdc3ed020a4e4c100937b0aea17349ccc049009a152a07ed37901f948861db922107614e5e12d82ca81fb03f47bad379040608040c58f74a6f74de49c981050316080409e81d7012e00a28b3d08f0fd12a1607f810300511e8e04b808d00510ece3d183b3071e2bc43d1838f150a2bd284ac7e5212a1f9a542d37b150a1e8c1c783890ece459c57148ed85d23e241a748ab805e22fc2f385f90dae12742578447114a22ac31688350f5e0574295814111c912762dc849b093a237c476805d08c94dee3d1937aa37f179c2cc85f9225e067c017847908f6237c2dc852b095e1b44476880902b92a2635188f310b92a161c787a307660e541c4836d15122a145418a7711ba1e1c3b391bf0f414e361069392a7171ecc0ba537f83b208029b2c5750b0a125a9b1c2bb0501459e8df8f469ffb195c79a8fd904ad390e33884968f471e8c9b18395076623749bf916726c64dfc3d1839507120db47fe8a549c23384418793649c23384418e8e42a70f04545a45317a2064c7498b5383858208125c7d103171d4dfe1ca83b30f4623749b1838906da1da42f3860d11f224243d08787160542ee30688f9121220fc85d47a38f462d5a99ec7890c1d1e8e9b183950f464cf29bcc1d5030e07fa99ec39514ce0e2458485e30b1a0db499e536d8eda24da99ec17b26794d9e3c4834ca6c70ecc9b18b5c8e331c64222516583aa45929b1c3b3072a298c1d9838916a61dac1b6935f02f62c129b0c29105613c5e188834c96f3083421149139032244a4bbc4e90a3d155602080dc8a7f126c27043b387660db41c4838f072a155420a841b16f208444bb853f0ed21ddc9b0817d1e2e29a49af8b589e2f0f6c78b453f949e2b0455a8ac90b3e4e543b581570f0e17f4805853f0bd22aec2828abca3af4db49b3924492ef0ecc1b68389071e0e549b18555082a106c5bc821904221ddc3b4936112ee293c8eb8ac0a6c32c0c52a91d7a72a4d7a4bbc76923ae25e44bb83c11c7a295c18e87b91ebe3b3452887e50e2e090c84751d782fa1da49af91d714494d7e0ab9360a3af167c0be87870ed23d1c78b8ef1236e475c49e83d5023e3e4c58a8ad903ca1ee47ffc291039a0eda1d9c36d07120e3c1ca8555082a106c5bc8219042210245718a5315664e5450b8aef0b3e4d7c1d98af30eee1d9c96a8ef1259e3d1c08f893d127e3e4c7ff53758f0e0f6c8b892c515ca0d341708acb26df0a441d843b38de61e1c3888af707b60ecc0f580ed0e262bb29afcaef0a4a17fc9af8af326de2bdc7af87e715ca1ea428584ff248a074c5758aed109217ac9c1536f87b6167c3c392c506a2094416980e50a2207ac574884b01064e329afc59f26be2bdc1ed8f15259e1bf457484f915d94d7e5778f5f15ca0f543bb87671e2d4c562ec87e6a31b1bf43ea4e2783b60c0a5bccaf504221e8c5ab8b7914cd1e8e5ab815714cd15569b18395071e0e243d18a670aaa1fc43f98e26a3031d6c181515d83164602713c77716ae2bd45848b6516c2164c0ab87890eda482c3d585eb1c4e234c46b902312aa1f3c39387c68aab0e241c783950f46299c1b68b5715ea2c243b68b5715ea055c2c98555145614342898b45167217a424988d3118e463428b8501223e2d848ae8b4ea31b144c59c846311c714045a7455582f62d5c57a81570b26149498a8b390106068441d883d1022231c7b685550a7a124c2d98b4509e62d3c23188e309be1e24076918ca62b2d5c57a815726f146365b2938b158d3e7624d84631f39457624d915d2319472e0828200954316442cd8aa0a2ab1fcc1f084228f47472c9ba839507120db45308a550b221dac3c387a30a22142c52d8a5d0bd24dba3d1d37523960e54530876b0b220e2452a836d0f4605dc0be8a4f20ce295c9868a691e9b1fc49c547a3872a472c532838914aa1e1c9ba8a610ed616441c7836d0f4629a43d0893d1f264264811931714ae3d3452783e303b20804900811514bd3d361c4839514aa0db41ed901d06a21f542e182510de607b407283e105a51e8e5328a610ed616443f887a30d3e296c282931514ba172c2e6877707821b5c52b937f1e5d1e8e3f8938b149e1e1c3d1893d128a42644968f4d14ae1ee41f28f5f0fca1bcc2b986230be2455452e51cba6ea1da41c49387071e4dd48e5935ea72b05ec0bc8ab4a6f34c542f0900aa3970db420b87f12396) (ReplayFast.packedGroup 6 0x1a8c257890d0da218b251dc5990106184c82e91a891db0e3c02e8a168b630e3c572838f15ea20349d0838f0b623d0c47a902322062bda2d8c787101a4e842cc836d0b6228ec3d245b182f620349d088ed02a216c451dc94711fa3d0a476c80d27420db4518883f11f23d0a2d8c80d274216641b68695071e105420d817b00ba0ecc7a188f9107e46a44c78a3100f216c434dc231045e0a022d8c5b111ea3d0a2d8c36d0f0e05ec44491bf0b3220fc8d487a10ca61d7c29a93a3142e26345798f4301061d8434b88f715d222ac2a48aea80bb10bc1c7805d041a2aca16fc69526c90176217838f156601741d98395071e0fc49bc93930aea1a6c23c85b105bd200602780530a951a6e02e83f10b9a472a2d8c01526f511e631b80130c9205b43ba904685bf263c07e405d871e0e24571838f15ea20349d08599085e0ecc1c7836d0d3611e402e82df235111e60bd8a3105bf20fc23c8ab280bb1e1c08c859906da2acc23c89090f4a22243c3817b0b320db402e85b10a56183449a88f520460b7a23cc20d12c2440c83b8ae480bb26244c6802f0f0e05ec2cc85f90a6a242447087a10cf6017423c865315d2021c2d18f4510361b0457588f30bc21a8c30688f511ee1d8445542df86da46fc20485bb0a521f3c40082df10ee220440188ec9003323c20d8cf285bf1ca416f469b871e2bda217c80d27420e3c51d869b176e0e3c1ca8a5314f220349d085e714761a6c0be8787085e165c2fc83b30a6a0e3c1b6860d11ea23e47c99099107e49148df8a3103462e541e38bb30d82172c3f3842f076614d440693a10bf228ec2cb869b0f0e05f41b685e70c1a23e441f81a311ea3e4c84c91bf14622e541e3838f14f249145d988010d812ece2b985a30fca1ee45dc8ff11765200634d83b30a6a20349d085f91476165c3c3817d06da179c30688f9107e068c47a8f93213246fc5188b95078e054448487a50d2a1e843b0875f085e172c3f285730f161e3c2a78431100208bc33a903a900301e4017924502fa0a04128834f028620041744a79901a4e842f38a3b0d3605f43c3842f0b2e17e41d9853506da183447a88f91f26426441f91bf14f22f0c51881a30b962e541e392f694f328ec40693a10b2e1a6c2f3838f072a10bc30688f51f26491496c8a7897871e1c0be88f5213246fc47c883f1f26165c2fc85350d8228c40d18573207a2e525e0c17d0f0e165c1ed9327176b4bac3064b95805e443c0f585bd03a2073c02c88e102ba10b48a7469b87120e3c571442f87120e3c5718bc3082e106c40693a11476165c2fc83b3072a0e3c1b6878702fa2f4c7f88b95176a168c7a285e70c1a23d447b88f9213222fc484883f237e3d1c87e8a3103461d7c34d86970e5605442a7843715d612bc217876109392ed63c38ff115d12e560be8e6b07aa2e52360c909107e1b025cacc8f0f0e3fc42cb85f90a6a179c30688f511ee23e484c88df121220fc8df842d1e8e43f451881a30eca1d8434b88ab172a2f047c54b959e8a2e545da4ff18b2e45248384f458b4615247f8875f02a24c625e0c7870b2e179c30688f912123d1c839875f0a922ba25cacc8f0f0e165c2fc8535172a179c30688f511ee23e484c88df121220fc2168f4721fa41cc51881a30ebe1d943b08697237e22ac5e085a31e8946fe114822d069d4016434828a972b1c8c3778e710dae2e527a2c29107624eac9d74bd3872a0e3c5294bc9a65623da5e1c80d274228ec1c7838915c62bcc3f78bb78b2e179c30688f5204641ac57b46998d3246fa53ec5b909b928ee1c78af4946720d40ae480d871e2bd44068211071e2acc1d9880d042210541ca838f07120db451981cd03a62b8c529939526e928ce1d98a7d101a0e541c783891786294c2f785a102a22b8c823875f14663d149438f46946717bc2d08151208e2b8c3af8f4706da17bc2d0854b086e0864823867115c628cc0be93bb0b3e24f44a38f93108649140f281a301da047c08d8a3b17a613e45e44a3b8432106c20a8dbd0bde1684823854b0ce2013426380dd08b613e405b93b7176d28ce3af841b141e3d1c49e8f93248a3d145198a3b0f7240143c5877497870db41c4838f072a203420d821915c610545e18a17109620fc0be8787277a2ba42cd8bdb21022a1c27f8a8097b72134466884b0bfe2f6a9dec51115e52f0e7a28bc2a777167c34f80830346236c2414a7d876620341ca838f07122b8c1088ab3082a0db40be8a7d039a074c9bad37515ca2bdc9dbc7b927620ed253ec41b043210541b68a1702fa29f47a2817d14fa0794076924515ee2b948868aec94fb29f44254bdb81da118c47085b909bd2f0e922817d03ca2f0c0768a3914764b5c5194bc397862ee45ed8bd1221b1c7c7af4bc389fe2f4c96b8bb694fb20fc5298a318b3e067a406c3b30b4217bc1c786230fe62bcc1c783b30b4217bc31187f115ee0e3c57a83b306da0e3c1ca85ef0b42188c3f887f30712203451884f909e6140450b8a7d14fe2f045d7c59f259d29f636b85ed0f560ecc1b6838f072a17bc2d086230fe21fcc1c4880d146213e42798a7d127e22fc80a87c70ebe410c82384371f32014425c845b018e19b415a8aca94fb1e248398ae8946316842f78baf1462141453e8961121220fc8868bc3150144362d085ef14fa258441f8909176229fc5e1c17b0d83)))) (q (q (ReplayFast.packedGroup 6 0x23cc3cd865713971ca44e4c6790d451e6e3cd88ef891a335a3cdc473009a0a340548005010e189e08c80dc89233354435828d1e7231b40028d0719720b0c663402b809a133c22f845b0a6a00ac61d849119ad00ae146800902b9000e32f86570cc218a4313864f061200ac0008003006200ec3cd828d10da22044778c811a1e0cb467c83a305d123be267845b100a1b0c68c9327188d2016618849119051f2e113887710e6215c434823b046e08e400080310076193c31386570cbe196c3a782a7051a1e6e66a8c7b19b6133c2a3934c8e9f321468844db86862454184874f0e461e6c43b8857046e136c11c479b8c0a180416c8c5f08121fe23a7c6050c021fd462f44db8cbe317432b8c570cc23154018803b185632dc62643438686245411f830918a6338426d82ad19a231f44298fb110d21d3c67682c50592330c3128c668e9f1adc435828d18ce00141618cb91985136e1a18ce118a6245418482a719d6196c11c88531f620af415b82bf18ce330c67683a180be32e21a1c5d10b9e0f1c7b083428697017c1294343997624541848c53054e33ac32d823910a63ec41a18cc306920d1c66f834b19ba0c9c3e18cf086930954129867f00be33b41608c6686870c241538ceb0cb608e4429829510ba202c11982270c06181430382bb057233b4633825906860d241d08b8907ae2dd21d0c6030c0a0f641ea8bf28693181426c834907b20f540768c93027228fa1a4c6b3120a30a41e386030c0a1804303834916f6273c4e883c9170e4bcc1c7841d02720e8439187250df61484673862d0e964ada1d0c6050c0e2e4438187470cf2339a1a4c3a107360e7c35985f70c0e0f5c3e687010dfa272431686db0bda1f0c3a785c486871acc184865b0472214c61482270c0617dc302860714922e144e58b7f16e21f343e583d10e021bf426d8cf716fa18b45c087470f860e3c6738b8319be1e6c1a1834911de2012524c605192604e460680ed147a0f6c5244c0d8c06181460683db17bd32ee48a823f0612314c1568cd1073a31f44298fb110d23ce4676828b051218ac00280af04ae319c1638cc298fb089c2be857f0b0215bc11d82371fa6338c01d8cf1099e1b0c63e4c859882321468f8d0d196f151c9df4cad80be095a627d00510a5245611f8c4f122a32dc6568cbb055a1cd634186030c0a1ae439a8720995b32b49f68409195e4fbc65993e919114fbe37986030c0e0f1c79c82d1059a21a405a807110e6045c08c82d6a7db0ab43028601197e1d043fd53e1870e072265cc67f04ad32de11f8915189e32ac65c93e1196d4fae39193c2a7d3106465f53e18b9e174499286010c0e0e3c631827f050e08c412e8041191204d410e81af067e0cdc3358755060e007c01380dd197b1b843264cb7847e181430087f9197d32d605a811699571b341564c63870a4af248ac23f189e18143008607195e0a449f08915081210342088c89196632c42038c37870e087a48ac2a7197232dc3288caf0e56180c30082d910ee21d44888803122a318c65d86b30cf21b6c35184a908e6146c06a8137186e11ec65a845b0ce21f0c65e4c6385820aec6318cab27cf017c9f2c67d04ad4f869f08cbea7c7181430087f4a7c3181430087470fe94f7e30086070441401e2f29006a7bb019c08b53db806e08da9ecc5a90c450d4e0be83db258a0d4a9ebc1a926a54f5619c8547066d4f4e0188f349237246c36d53d1891e3e629e7c05f0cfa0b6c7d482569c574f3c715831d1d6d4f3e187830d1c39472e1f691caa28303b48a081e8a79b16a410b81c4a39708348e553cb822a431a9e4c21308394f1e3aa8302a78b18ec7a8490d808204ac48653c38d721baa9e0c4ef0262148a9dfc4910cce011c22e518b8b1e462a9dec147017a00a29dbc5950c254e860c683e9041a080a939c59b0d3e49ca9c9c6fd26f61f3c2ac85650c1a492c26e537b92c6259446688fd09ba155c30653758dfa3e743c4922ca657169404a816703854c9e02386670922116a753cea71ce61cac750531993761a7c4d450938f06424a975c92d11f54b6623986aea50f004406e5077867e40f60a48306a077003c00f816e9dab003400c816e9b27165c9984cf3899a147a5e9c01b003a423a5e1c03b007e00dc6c94bb987463b524c6c8311201262610481fe91db0ecc20f4833a50a1e92406c08f00511ffe57a8b1b05c62c2206dcf3b2732036a2d8c04902e512762f785a10c4510be342879480bb0e3c02e839514a501fe2cb860c80f71f9c3f4878f209d01764768437086216c440693a10b3210bc1d98535071e0e241b6805d1566262c4c68989142e2bd45718a3b0f0e05ec7a18ae911ea23dc47c85a31e8a114484c8909107e1b045758f4721fa46a40cf85cd0bc201fc03d8761093a0d3c1a88143078e05749bc820103fe20cc03787ff015200a2476c80d274216641d9838f07120db44768af515c628ec0bd8f4315d223e42d18909107e3d1c7b3819e976f17943064bb3809a243253cc11f1bc1243605a80dc8b630e3c1c48ae3071e16c457a48ab85720a02329c0b901b916c60bd8415101a4e842cc83b30a6a0e3c1b6878711da28ec2d8898d13123d0c57488f511ee23e42d18f452132242441f86c115d63d1c0cf81a30bc242b43af815105c2153c3b0834f086e43f424ec8bf0bf2194c33e88ab093a) (q (ReplayFast.packedGroup 6 0x1f2e14992cc805700ac5c3479b87b22f723a7c17922351cd619183b487431acc36d40a98236016404240038006031c0548349847e0aaa054c0a90812000c1848293069208fc1c78735057a0adc15f83a1195e319c66187cb19d91cd63a78ce087430e8439a474f8c06181c65993db10aa21d47de82d718d60464090811700ce30f21d0c409057a0adc15f841907411cd620e8c89057a0adc15f93db18c2322c3cd8ca48743348463b8ccf07423ea47de46258f1245c21a4c3c7000602a4979823f018e0ad4302860105b71d143fa40e388e61462054c003018e08fc07182ab01521cd414883850c4902a607182db047e000c06383090c0a181c15582910e9e101c15b82bf057a0d541a48805082232bc0548fd927b520166588c69198a1f2e9ed879b9fb20e823a7c34b1a151cd6206840b19bd1a3611a825904b640f43238028874b18043038393043d038e001823f074a4f7c08c80e285b7000c11f83a527be046416d80e386120d2c67b8cbf01c64f6a2bec5e725810b6e11f8003061217442e786050c020e949ef81190afa12441da8625196633849ed8d0b10aa21d416d87230ff5189630386250cef0f4c1e883cd16e1189630286070c4a2f8c1e58b7a8c4b181430383c9079e2e122bec601074a181c61b857c8aff4d54064457d847e000c063857f0b020d941b382b70555136e682841119ed12462e885cf0c0a181c9908406874b32a41a5c6050c021fe21a4cced082234021a1c3db07ae2df2058c05b197102a63028607080e0adc1a08349198500ae1ea8bfe8007245411f83090686000c0158031046e214c42a8fb110d221d405880a9056a316439a834b18ad02a611f89150686000c0158309006208dc4298fb110d2215443a80b1054e181430083a505ae0b6c204872301521fec69043a5823e0e9416082bd1a12103416c872327c634821d2c6050c0231cc05482d9081231dc39f87fa816301e411382ad055602c41d284910e6a0a02248c6030c0a18043038ccd00b6094c12b83410c560a2c1cc839d1a12101c20482d705b2046426d43a58c06181c1d280b500e2045c08c82c705860b5c2068d08874b181430383a518e6047c7e682d707320e8c1ce840919f634241ae84068163336439a8cd71f12330416282c719a63194206811f05ad00ae0018343122a08fc184802b055a0aac2488cd9188602c40598c730c4a333430186050c02181c1398d150cae08e4429885510d221d47e6839907460e7467d8d0906ba101c20482d909b71c8c67940b38c06181c05944918c06181c39a849119ae30fc26d80b318dd136e39a8625074a3322248c6570472214c42a886910ea124461d84db185e18947e68c39073a0b1461e44db8c02136c39184cd025e25da26dc2d9081a0b2461e40b3816a02ca248c6030c02133439c81370a3d0e9635c86030c0a1a3439c87208057000c48a830900560a9c62c873518ae195c11c88531f620d2e1a582bb18a10d2e33e825700be0b04625402b80060d0c48a823f06120ad41d2885510ea0c24015811905b60e944298fb10152310c058c135194900ae18486030c0200ac16c8723074a214c7d880a91886346c3958d15092a1482054c7230c06181436282bb0e420b0433b868301521cac6388cad199502a66648cad18dd00ae2068409061218143038291074a1044429857d01623ec415e8407057e31cc1a0834a80070d0c48a83090c06181c26d87cb00060a9c05c802b0e9e02a416c8491022e0af4033840d1879124618489150686136c3e58003054e00ac3a780a905b20a442488409081a10442be40a98e4e02a4620449189223f641d2474f823204dc16d8727188115f630286010c0e02c415b8407198a322c1c38222816318043038c99187a02c467e44918de6181430382510cfe0e8412a82d318e20d04393840708120b621d2c227047608dc11c8fd30076195c32d874e816306ec11140a98c06180439187270e52148424a8d1080570c24018823710ba202c42d8819115a02e415387cb005611cc05480b1023204bc16d80870e4e016463840b18c06180428f872305b20b6c08f84090c0a180420687f918ee0af468540a98062180c30384a901ae131c05482db010e1c9c02b8059016102a601886030c02181c08f80a904420874204819305b2022439380570163045c63840a99946326c32d84448057180c3008607005612a406b85210e460b64204822119461acc7f4402b8c06180428d857d0a31000e18489150686136c3e5823f055a000c429885b1f6221a44568819005602a401f80b109220e922fbc6b7051915f6391811905b5124603c86030afa18042b78473092e13343a1851f023204e4097808700b23182058c0a9007e198436687cb074a11cc4e780b0874b124426683a489230b6c08c86030c02133428d43a58c0618043918518816704ac9ee40b1815211cc22384450a4a17a42fb84910d6e0a2c14680b3016212d445e83a511cd124661d849519ad02a624886b719a900ae0018309009a133c336845b08e61e6c4e7802a80070c2411b8003047100ae336804d099e116c47786b708be0c24300860710a621644348835051a02a4000802b100a05a406e811905ae102410f848d193d1e6e1848473139e23bc35b80310f363f7411b49cf8cae1ca433c8a8904711e6e2398309006208dc42d885d1032) (ReplayFast.packedGroup 6 0xfac85a4a339466002a3e5c2d30f960b429f6c6ad27d308fc63152fd8fde4bf29f1c3e523ed4f861f7841ea7bf1fbc98153d78b2e183447c8909107e47aa9dfc7ab02e94e962b991f6a69b19b49a652818f0e4a02255d0151eda17b42c887670a7212ac6904f6f88723dba998c78326614e4e3398774a6bf0ec41ab82cca6b313bc2338522a6af19ac9aad3c326ae1baa7c2c6050f723e141db4cdd86fe3372984c259261112ae25587c6a6a34a0c3ba82f907694aae12c92aaa67308bc19b532180ba0a128a8c38922a14c4604e824504f94b362cf81a30f4a01e434a828484cf0a7414d8266a57708cc12c829d05364adc95d529b87b24e2a934d0e324cf417479f50cf8ae615d45ff4d0b9eee070a5f1c7671a152e160bc90ce96f70f3c1e58be28cef19dc5bd8b84a1e30f4c3d5917f12be258c4b39015125a22843e387330f32104a66eccdd0ad243c24adc6211d0122e61e9895b0ab622e292fc49b01da0794918d1f309bd43ae87587a4a417448477651c9a27239a28cac1790f0646548b8cf93204645c28d9c3cf02f20e046658f47127a25247c988a1236546f60bc838107a6256c8bf896112ca20fc4278fef023e07aa8dbc1790702222c84c8843109e226c7f791b383d6047c2094cd3847e05ec3c389091112334c7a3834d02a21d7c170833c9eb305ec0cf8f591076170c811901ca3573bc43108e74a3531e1c0bc8381127a24fc4a38f9321324054421910f069a30ec2e182e102a21f1c3af833ca24318847384e85a2423a12878c5e921e146963c9846d19c946561c0859f127a20ec3d083211875256e3c183d30826429c44d85c312b545c61e99157a35a170c8875145879a3fdc64d51398c423b82890c6211e1d447e1f99078a237167c1c087a48e9f167c3a750fd84b208fc810849518c542763ce836386c61f1a843c49b08c633aa838c6a50d52413a822c71108020b4a5ddc7690ece2eea81ec25912a60a4c1655021870a08fc13e5013886614bc2c4500581a203540144fe98b4a058489c477d8b221df2773cee71dd61d0c7764ee78e8e1d147734fdd85e2053e0bf814e9f9b15cc9344fc9830601da7dec46b24bd31be0c28c6f03913e2639f82d096f70f2c5bd4f4d87f6448485e927e9e9316ac05281c29e73164484e4d218a4a17a44724d1f936226d40144d1b932a264c0144d198a7e233c3984d15a37a11f267ec16919f934460c293e08dab1b5421d84ae8f3f1e7c2ac87a69a1f1a7c6604d0d8dfa1f54841853e9a1717a42c8869f08721df63be87a69a13074c94d4d07830a027c682c38d03910b7e2c887670a721e9c21b82de98bb164462e4d0188021e440c2838d22ad33f61c9925c99f70cfc19b8755060d33e608784a499ef0f2c1e78a3c99e70294678c393038133b61fc937e99d71e0c3d98ce78dfa4872671c7910f160c0a670c6d70d3e126c231918499bf17b421c90cc99bb167c0ab933899b70f341e48b0a99b306341ff820299af411c606875f086e1e9c7bf847c99ab17f481188df0b7646b229dc5e90a75334e0bd87870b3e242441f8889196e06841a8869500f209441408285047e0e5a5bdc3c9079a2dea668c7832749333e3b6935e999b02fc9ac4ccb8b3e46da664c5952355331e2ca9070998b167c8e44cc382fa46ca660c58f202532fe2c7911e997716548a24c3d871e30f21a1c3d106852aae46e8aaa997316348ca4cb78b3e43f2659c59f235123c629488f0920714a44814465885a11922a3c6710a8d32c63d5901e931306044c44caf80d24f5a550c59f154132960c692308477164c9054227844e08ea492c039124923562fe88d4990706046414c0d8b423032651c2111e99327e19a935099371ecc1e691ac99330bcc8264c93871606149e64c8b8dfa2e9c3e94c3985d6091c1228c3899131fbc20f4c85842e1272641c20920cd32063c7878b209e1c2c3f344eb8a5a3f22060c5df018213aa63ec791204131ee0c280a512312dc65b8833e98ef07640fe4c7389364692638d045081610347344c6f8ae60d9a636c3e1083927a63b4876713d131ae1c8841c98d3257c633d0150f8d31962d085ef208531861f7842498bf10c432386350b4a152c82181690ee931763b38c2e835306a42c44c5980f204f262bc5e51b2531561ec87d118a715a40f34c518b5610c421986ad1e913136302852f0866310e3c88c4298970f649334c47918623ea621c1850b1131060ab89b4987f06341b44c3d847e0a1a61dc381146130e61b0825f04c23f147bc83b4986f08fc19c48b7a1da22dc3994c31a7861bac35d87e2985f17ac451853c98571bcc34a874898530a44156832b076130362f7854a97ff09641f983688a8f151c22e4bf38522092c1554bdd8b2e45a25c8c3d506f2421a5c4c38f08392e1e170835297071a546314b818b6a170c8314b7f8b3e4c4487e4b7d8b3e1e1c0bd90fd06f224f484c834e96eb0cfc3358b71866e1d543b940038696000c568445f809a19b422f470d811a4ad2384c70d0e121932301c6030c0233ca544c07902510d4e3c48352939f08a47c44805826a088226dc74d05d10e9601b880486970d2c4e7840907490d2e1a584da9493205c4364a3f83a6443a4e8c81910b5273e654834b88120d2a2e8c5d10b9e3d824bbcb03162a0f5c5ac491589361eac9c948ef806e02ac402c57f0479))) (q (ReplayFast.packedGroup 6 0x390aa7dc7f90e7e53e63c883f724fd451e2cd9146a9ef06141c681c6a9eb0614052838d1ee553ce24d9440a9e3258c46688c4a4571e0c91554ef90062082a76c259050153ae0a8833ea1f70ab415586cd21f548c691881eaa9871e4420094c2a28f14e446c8f6d1efa24fc8a354e981da126c1e994dd12c62594466884f09be159c0f554e787f653963dc8f85076e538e36484a6a9c3506c3d094df8b8624f47c98be6a9bb0f4c8bf54db85d630da94fc0ed093617b42ff81d307961ec40f494bf1092157c472521f8de649fa62cc7672855255e37e921e918b126c94f486588c6126c4a78957118e231445d84df096a43b407280c718b111961c0886508c9536634f8cb6a9af1e1c66f52d7a2de4b521acc3590b1146de3f68fe187f64b5a3a6c5a11fc111968d9838102f2167c2ff8787079e52a451791b710960d441a68be703d6017c3a685bd039e03b408f82e91fde3314441883b0cfa119446f54d584960ab2a65c2eb2995534ea549088a92b1da4a4a520f917e405490754d19d0e18847884ba186fe0de45d054cb870a0ceaa63c38504b2447a91ac463243933de2d0939928d52f7e3f690a8973b207c40a4a3d921244243d3923508f928be1c0817929a11b463688381077e12a45ce86d7145e46cc8c98c0317bd28be1c083bf0bda12a46018a3d19ee3d1c51790fd847e46a2601c3851d0a2f8687e86ee973b1b441df8a4723662f8487e8b9c8da30e041df81790da2532c6028c0718061d9ca6354d18f0e0f3ca5494cf913a104aa66c79108021faaa65c5ed0702020c7f7883d10823db449694cb0ece303c36b82d50d3e1ccaa65c59f112e426c60754c981062906076846324323fba46bc79108024b82368c381077e17b40bc859f148a25cc4b88a4114861d9c84b843919be118c24d815302aa14e43be87850f02236446b869d118646e425780ef01e21b448b149f3877e529c8ef876713e5477e1c0859f0f060f4c8ef54c78dae464aa62c259070a09f2a61c7ed25c1466662e90ab0b864662822c259208952fe2ff94bea473177491c54c1a7d24c9ca5554bf893603b492f81e50aba52f64728848a7774eec44b94bb886e52e63af8c64a32717b40bc859f01da52e42b2941b0f42170c8c9893ca97303b424d85ed24be137c2e18c671191225e2cf80830d3e068c44b879ea96f1e4420087e880c3127428b87f6801701840e781d1001620d40ac54b58f0e0ddc3d054b385aa429aa58c0a3295f198c3574d2189363482a56c89d29530e04484883f111232dc7a38c3b1fde0d341a8874d028652a242fc9cf00b6217aa55c259204152a6174887f139d4aa6175936ea17b1d9c8d94fbf8fca42f43f54865879e1e1c0bc886506420c449548a3090cb1e1c0bc8f471f7e511a403c80710c9529e1c081790b3e17fc3c183d30f561f448ab896112ca24f441d884f0f423fbc0cf87671729455e7c9902322ad52963c3859f1136227484c8909107e0d347a38313033d4df63969185125615949be50e98f3e43a439654a38c6e19243ba528b8c5e4a2aa50c31d1d79527e3a38286a93b18d43238774a8a318bca28549b8c7a191c3ca9012a93318d431e86aea92f4d1c35754958ece2f62a49c6370c7e08c411786af04fd48a62c89228a92317fc0e987b10955523e15b827e9f7f0c3c7df548d86d20d843c68304a91708bc9ea54898766109a928c05324a1521e39c87e2a90b020c6ae548388c6520647085c4905b20b4093547fa58a0f6c1a651df8f4224f47c9902323be443aa3ec245067d51ee03c86950e9d51e611f833ea0ef41dc19c547787de1fd2a3ac6310c661efaa39c149060951c67cc8c64a8df1d443ba862f0f2951b68af928d18c951ae2d08fe121423032786c48f1eee116a76fcf0d1dbe1cac78352b7845e08cc15544b9850e4adca3344b3896616cc25c54698206096c1674ef5861e3bd2a33c28704fa1a247a853a58fe20f949d28622a8cb109c20e83e50fe9518e11f82b4a8c3109c20e83eb0fe9457e246915ea8bf04740f2545d82920c94181545b82920ed2855c591215551661d9841c888f00fc330844728af22b442d8226a8ab1afc37554538cc61abca28c6390dd529e66ae8a791ced513e3f98426a89b1f0c792544b86f242e2a24c7530f7d511e0bc90b8a88b096c14054438c6219043ba544181da137aa1fd4251fad50f63a987bf0c624a0aa15c7ab285550ee36b8ea8a8731fc48b0c3eb22c150de31886410ee550d612c836106d206241824f0b84c60da276ecedd1e0a1ca47855433a84a5052a18c179244950be7578e770e523a92a16c7910fd14a863d88d09254150ae634917ea853096416554278eaa4e4aa12c6330c821baa684c5ff1a11508e1e38174a8431fbc630541f86e64cd2a0ec17d1e820de482e8a309eb30f6c7ac541b86c61e82a0cc297076d505e7d38028a66b1e0c99a54158cd61dca844c84b2111504e1bc8787121222247a3834d0ebe0b8419d541188de13baa07c14305d12e0e5c1879ca81b118c92f540b84b2502614882cca80f044c014540587ca3d7aa01c27f008a480a91bd237050d50063bb8e30a7ff1a548a853fd8fde42a2640cc8125c14fee3b38769175132261f58c88a7f3092415a53f78dbe19327cbc5731f2d4fd661e823f246f48dc05353f387064fc28d7c3d9235d4fc61f3841ca7df) (q (ReplayFast.packedGroup 6 0x46ca51bc02513c31e441fb82eb24fe27841d84a3588a23ddc9cc8055900201524f1c71f05220b0450a8ad70dde03b46ee49e185d60aec1c2836083cf079c3f68511093a296c53084390ece3a749448eb083cf079c4efc3bf14ad079e01281e706da0ddc4ef8a5483cf299436b85ed004a29444f08a550f0e0f3c0be89e3141a079c53085910ece53824f3d4df2835278e3dc94b283cf17bc2d085ff0a26140452d8a5f0b361a7c51e846310964a5c2de81e693c30fdc95449df87ee427a4eed0392999276e12c879108020da2490c59707a61e0c0bc917117021b8e47a952b1ea900961e186e3004a53744b288fd15e212862cb8612804b1b8c1e18025174610244908aeb0be212824ecc5eb215524861e180251746102449086dd13b21d9c8ef8a5293b3279ca538a8292432784a538a7e8dc700941e18af6894312849ec46dd893a128628587f688f30fcc1cb44538ece17ac231859b08a61e7c1b681c50392054403c90ab20221202229c5eb0b3624fc4a28f6d1efa42ac876815100f2070a012c3bf0049103e2008e94804b3d245d183c3081e009457587c908120fec7a68e950f161f7c3fe8e9108f23a4c3b38aef07f63a4c74a87df0f2215cc3dc85f32092410c21884530dba0ddc3cc89d91d1a423c3a084a08dbb1e443c58f370efe0fec2048e81072e06d457885970c2623e448487a50d2a1a6c1d88acb0532423a23cc7230eee1dd429a864f0dc6114c33986651d1e3a2c7238e8d0d6600fc33c87030892229c4904025aa6600943b3840f07860fec577875f18ca13143e18e8e804b009420783c3236e0fec749928b2a66141428684f31ea23a3423c869f175a2f44a928a38804b1b741fb80248dbb103c1fb8e9325161e4493f8bdf07861c7ca9985050a1a3d4474684790d3e54ec5434479978e28d416a8e6a881f1ee41e18ba308120f1c1e7840f08f21d7c7f68ba527f6276c4ec85f31e9a15cc3c5878f2086114c84a90390c9a1b743fe4479881e0f3c1e1840908f22eac2cb86131e9a23e43bf890908161e8223cd513081f0f3c1e18ae3078e103c012c7b90ebe1e443ae927f0ece0f0c5d189e30a1a340428289dd0e3e00945418bcf299228da012c5f10b42319421884532072009423c49dd93ba277c5e2903913cb114c63249e38f2249fc3dc875f0eba2f7c3b38bcd13c627945e5903918ca113c333866d1f161a7c540c7c31d3d103e1e783c315c654d41e383c317461e445ef927f2a6e54e41c0840f0f2249fc3798bdf0e3e2a1c34f8d011502118c2868731141e249c07691ba950f34045435539878e1e4493f86f317be54d41e18af30d3e54e43cf553b947253245e855378de62f3434f95390f3e0e04a9b5539928a24b42068730aa6f340453f5535878654cc2828ae8aa670f0c5d18aeaa423484447c552d8f0e05f4a9646dd8dba12862509531853a1b2aa96c34d111623f4427952caa5f52d449e89471f2623f4a96cbe72a5716dc30655298bce364aa93c7112999233e39888cf09c55496076859b0f0e0f3c0be8bdb03d553260bc94c8aa47055c84b551f82f2333a520c17916862cdc51484f3010629045a651e98ab647a2a8ec71f29992e8e1e18ba32a130efc5724fe38a963f8c8234ba3878617b4a84951d2a3e54241e18ba3081212743fb84ff15ee285ca748aecaa3f54242048ba300c20f0c2f6951d95e2165c30688f52046537457b5509878617b4a848af10b2e183447a88f711f224047c99099117e242445095132a3a1c8c5718377079e05f45f394b52a3e104c0f585c12a431f0c08e84b4aa3f1e1c1bb83cf02fa0d443d28413279e07aaa8ec3c32a12544c20487fd15c654661e783fb1d2954263dc83c3174612743f68af30dae2b2ca8c8a172a122b8c1bb83cf02fa52cea59951b839a0fec7b0550987862e8c24e87ed15e61b5c5659519142e0b541fb879124fe1bcc3978927118e546c27c950915d9546e5d1849d0fda12a438f851caa331ee4280851315da2ba424d84630d3e461437983fb299a0a4493f951787620edc3c5814d06050abe14882aeaa1713b42c44a3d8d3e166c4848a3d0aca41caa84c0ed0a7d2e8e5d1941d877e3d261e18ae49747543ca8585e50b2e183447c890911ee3db4304877708121d9c8558cc92a123ac40a8941d0ff20f0ca5a8ba31e9254562c38f4caa2710247f6550baa16543aa6bc5911616535c59d550b8eee1d9c758950b09520f0c5748af108723a6ca7e84570cce234c75190230d3e537457987ed15ed544657e8be3160d542ea87950b0ece1ddc1e1840914a60e048ef8e8715ee0e5c1fb8e93081a39d2a85d50b2a1f0f0c577550b8ece1ddc2048eb107864c2c57885110fee2b8c1e783fb1d25525614893aaa83b1ddc2f285970c1a23e441f88f51f2610242ff950f292a0e5ca858e870ed24fec4f38a830f0e0f3c0bd8cb3172a5072a85c37706fa2ea2a4ac5e50b2e183447a902329ba1ddc20486092a163fb4a4a550f8eee10243b39509072e3a1c53bc37706fa0e0453b55098c121d9ca84550d8f0e0f3ca54550b88121824a84ceb12a0f3fb43fc479b87b61e6aa82c43929f9540e2f484390d3e451aa80c6f307f61faaa7fc39328f153f62c885e90a7137cea7285de9b7b36f46b7811b1be549561f99158a46303b424d92309c8716ac0528393047e49545b8833f249e) (ReplayFast.packedGroup 6 0x16a41a58b1d02ca1fb4288850b161e11649b98b1088a701540f38193004a0c243c0800b107a16a46888185069605441df8b190f962c442828b0f0d3e13cc2298b128f970efc03c8d0f26162c3a3c0c3bf0f02079c2798505004a01543e588cf15f22c4c50d9525161d1e061df80550f022c524adc3bf1629233e1df8cfd162920f61df8af88f9744446808b5880ab079c0c980250612015400587cb119e142c41e48cfa36e2c2a41ec5eb0b5225441a58b4702a242ac46988c70a2e13fc2888a2d16a2231459d47cb804a0c240f3819300aa002c2d484090f9614142f8850d27b21fdc27989510f722c045838afd14321a7c229846305aa03b42c39501119d1f2e012830903ce064c02a800b0a6a10243e586d080171d9c2f585910a4a17fc3c38377079e05f4a5a90cd263624f4215803d1f26426446f8be703d646fc00547cb83ce00943b3895115fe2c1c56687cb02a217ac85588d3118e1b5c62e85bf0ece540c57e851309f2286458080ed09be159c8cc47cb804a25445838aff0a6a540c7218afc8f4f050c1738fb902b11b463fb86d1168d0d2e1c3900080ab01545ac802503ce254458183cf12a22c0c1bb83931d120fec4ad4055804a079c2d4834b081214b424e85ef02d21e0428587f718be30343dc84c70976177c1c981c50306015411a948a8f03079c01281690bde16a460690470ce23c34678443f87f64dba0f3c025061210240f387c9087e1e0449d89f3294e46f403089708f0310fc4ef46dd83a6312a21fc1e729ba2584444883f0f060094184843f070205e48ef94a714621d7c8df81512996264221fc1e70f9200942048781087e1b74530443f83ce10fc3d384ff14ba2834a748a5e8f4f00940f387810f9210240308a608f0353744b0890912be3db43c185910bd61d9c85587a1296a05441b68a55222e08fc528443f83ce53744b0890907a61f2420487f7093a3a5453085910ece52d41f98a5483cf079c28581e70a0a0094204843f0dba1fdc2868aa10f020e0474483850f4e29045fc8c19259e292a3d3cc25149a42f45fd4781955e284423bc2d51ced10fe28287cb154211dc28689e7077e20f44f18381212e054c0aa87670bd614941df81790bfe13cc51b869f112e451c3d3897112e6290c21f893f128e24242319015116246e43c2878101e203bc8b187af0d9e1f1a51bc505161d278e2828c0513c6291241ec381077e05e42828c07181e291c04185eb0ece3fbc41d883d10223e4c4638f6d129214e43d3847523fe13cc60549e793be11de28287cb1542009423b89e70a1a531c51b8a418ece05e42ff8a4114324b5c50f4a4182f20e0444b91b315f928de5998a25259e2c0a517c6610479279e2868505095229024a5c38518f911de2868a6508ee13cc2828a5b14aa2834a928a5e88ef1414550879107ee298452d8a0d24fe17ac3b3869f05aa1bcc8a38731124e24ac7c988c71212467c3ce84770ad2252c2798a5e93c753242798c088f971414254850d0f960efc4f181790702290458793bb1435278e0bc838109e614342d085f10a0a12a40128309148228dc4f182d5277628bc57e49e38b3e05e41c085ff1432287c51187870d821a7c231884b252e16f45f347cb89e6143428289df14be299452d8a0d01da118c16a869f2a4a233c52a86f329f101560ee8fc5219211547bb805483cf079c5a381e7004a1f2c4f18a69070214444f34a3987e64dba4f3cb590ece2ceca6b8439070a3a1c9448e8293c71f2c0f3840900c213fc2888a69145a2d44a648b3a8f97079c20487f7093a1b465b18b5908cb1b5c3b38eab28663ac2207c3cb081d079e0f385ff14ba05e42cf86d1167e1d9c2328aff25aa46cc8b78a210a262cba368c381077e2c443dc81790b4217bc2328aff0d82212c56a951b17cd11961df8b11004a0fdc175936f15a9079e01285ff03ce0e040bc859f077e11943f68511093a3a241c291b7161e2c5496b8af888cb079c1c083bf08ca2c6436b86d115f22e8c58a876717c646cc587851314351b461c083bf16321b5c01287cb162a1d9c5f18b0f0a2613e436847cb9632167c0bc8381004a1f2c50d93bb18062c3a3e5c5ef0b4226644cd85010a262c4c587849b08c61a7c51e8cd726fa46e40b1816b0de6039420087cb159d11960f38381077e167c2f680251472278c53f86d7175611cc5d68bc70f0e1194512876713ce3d1a5e3c6d707022c0c50c8767232613e45804bad978e079a5d5c6d70b3e0e042f68bad079e2eac87e8787296a41cc3b38b32978f28e44f18a7f0f720fec2898381077e05e4012830917560a441db81cd175a2f9c3c383cf2952212a5d6d511160529fe2cf838116aa2c1c3b387872366337c5148513166d278e51c8381004a1e441fb82eb24fe29fc36b83b113c60fdc175851326de2eae56c8be315a529fe1fb802505d64dbc56e4a398f7200941a585a10bde28dc51c86d717462b3453f83fb05220edc11f81dd05562e969cc80dc974717bc2d08179070217b4360884b118225545f385c10b862a1e25794bb0f8d29fe2f785a10f72167c0bc8381004a0fec53f83cf0d823a3c42586ef1ffe2f9a53fc5130a0217bc2d08acd16022bf414884630d3e31c41d8832519ad28e62f785a10a5a1ee40bc83810bda2c1c1e786c1109622744608be703d6104c0e685c10bbe539c2808a292a42))))) (q (q (q (ReplayFast.packedGroup 6 0x22b60338028910b164498248838ece540a43fc5ed241920f62cd8cde901316443b394b48f4f4d2c8d6462983b63f72207c09902ca07020adc3cf02fa429a09fd3471ea101568ee8028804b1774368400b804a0c2420481e100aa002c3e483d329ba1fe474a896511fa128409f84070732056c5318b0506ee0e4c744415ba9ba259447e84a112c20f4c3c18179294e52a44f7413f868253744b288fd0942257c7b68309027e064c888840f069638640ad858b07320bac5a98e7f0bd61d9c3d38538881f05444ec8b5282b753744b288fd09421e1209fd4dd12ca23f42508309027e0bac73f822d294e298a09fd4dd12ca23f42508309077e27dca538a92801701540ad8b5f0c52056c09f819300aa0094184840f02d22d4c0058b04881f18a40ad813f032601540128309160a002c5a9802500aa04fc0ad87850b4a10242078ada8c53056c02a8b5f027e00944a8815b0c511e161df8b1682b704fc012830902b60ba4585802506120ba42cb861311ee3db42f3878502a205a48558b0285d30efc2cb861311f2242447a90991f261e1c1bb82e88f0b1e1402a8409107a20243c285970c2623e4484805508123d343bf87a10ece2c0a404c78500aa1024404883d86da3f347a648098f0a009418483bf0b2e184c47c890911ea42647c988090f0e0ba61e7817d2a5a54bc5f383510f4a07ac3b081cf00be19f4174887f04ad202601285a500aa1024566840f9e9a0fec3e58fcd081e4dba3e5c3fb29291e161df85970c2623dc7b685e7004a1e140a8816921562c523c2c0250f0a0ddc57c47858b2e2be41e7952d2a5e0b843af83930675056e09f8055004a10241a09111077e1e144a882eb0ff239fc2cb861311ee3db42f381930612056c8558b5882b7248c0a188831012056c0ac803d19711e161df813f1a022c72368c79108023efa207c327208d04fe207813f00aa009436887cb14c62d7c1848b05079e05e41cc871107f61e1442581eb01ca3d8c56d47cb8f9629a43e585970c2623d47c986d1081e1ee452a8377079e54b45f382e1039a42123e5c5970c2623e447a90991f261b44207802506121f2c58580250612165c30988f911ea3e4c84c87cb107e0e04871815100aa165c30988f9121210247a683fb0ae61dfc3d0875f0ece2c0c823949515991f2e2cb8179107e0e040d190e30bfe1e1c1e792c30f951b46207862913be165c30988f51f2623e40128309077e2be496186d08f0b05e4a86440f827e009441e83bf081e2c741df8999133622b45674629877e015458b440f87020efc2cf817906821c8c012830905d6103c30988f9121220fc87181a3005e18a473f81431246220c442880911e605743b38cb90f3e1e8432a847b0f0a1a8a207c055081e42a45af483d907a277a456d52720e24fa241ec13f0c5242a453447a7807a1e9a314c055081f1024a7d42e78f72549a09fc055004a0c2420485ff0ffa04fc2548629081e277c1c081790b3e0efc744883d0bd61d9c84b82e71d6120f6012830900aa0efc2cf8b170c2623d447c8f930da11f2e8df8b948da305e441f8fef070228c42cf85ff15f2265c520440f881201543fe80250f9618a420480550ffa295c2078a688c5304fc254840900aa1ff401283090bfe0e64368883d0b2217ac3b38eb1119e0e040bc90971d120b9e0aa8153064e0cc473f8e53046e214c42d8fb7115a0b9c174878725aa18a4866916f0889233e02a84090ffa1b444c8483d87320c244c8883d119e167c0bc8b0316a61e1c1e789f30c25233e2cf817907020c242ff85f3119e184c47a88f91f2620fc51881a302a24e7489a8afd134a2902467cb5f2a322c1241ec59f070210245838b5b079e25c430946d1881201543fe88cf0049114e0a892f4827f102402a87fd027e14d43b38eb128663aac229883d0dae28da229c055004a0c241cc84531422114c20480550ffa04fc29a87671d6250cc75580250dae25ca229c13f0a6a102402a87fd21521b4209fc9e708a620f420480550ffa009418485ed12e61b5c75586ef284a277c1c081790b3e0efc58b8613047e23e48978e53107e00c411b8a3110b220d40ae813f02860c1c73f4a418f0e0f3c5ca445393ce114c41ec3bf1621114e4f3895b081201543fe802513ce28dc36b8eab107a1e4461887710cc63ac4752879908a528de1df8b1893cf102402a87fd004a0c241cc88cf13ce28465a08a5d15fe165c30981790f0e0f3c4f9d4a911f1279e20480550ffa009446789730dae3aac37785ed13220e0411f8e5313c63a544f38787235241cc88d84470d2a3a7433693c3285d279e1fd8b0a93c7103473b499194d2546452a497388122d6c5838a650b2e184c1bb83cf12e323e46698adc919f42a441eca690f970e04229c3851d11079ea57938080ab009418485ff03ce064c2d480550f0653744af89611eda2424229850b0f9614942c885eb0ece42ac29c800b0f3a1e840a8836d069607140bb88e108ea33cc57e47cb8f9614442d4878329ba2584484849d0bde05a4606904719ee51ac3a28f990ebe3ddc0e0836d0f420ad42cd8ad28f972cfc28b84ff144a53a45a4445380aa53744b089090f061f240f3802508121fdc24e93d90bc217c422985910ece1e843c0c4111ced114e1c98e8916aa2cfc36b841121e101560f38193004a0c2402a84530f02002c1df8af90a6a) (q (ReplayFast.packedGroup 6 0x42ea5c1c25917060d82837c0ed118e3e4c2e185bf248d418e22a854a97071d7c1958b82a09b020c8a1501781da4902229c5970d3e184c47c845322694046027827ca00308fc1564fff821e501a7f3d173261101de2c180769fbb09941694fbf81da3e2a7dcc3b3255d3ede1f592aa9f67020c8594f8ba47e159c2714f7fa1461e727a8c7670f39333666682cc9d230fec84a4e8f87ce4b8a746c37f21c53a0e3c883eb0fd13a0607692469c8f48443054d1184c63f22207c393081d3306688834b00f205446604d0f8af6060c8374cf385260ac2678c6fd245a43fa66fd04d0e15335e2b9924c80ab3f1402a4cd382fe057c0e14c7d8dfa2c8a637c3f3202d312e1bc86c1211130967ce86fd0936118c465921d0b76238260cd0470aa2168c7cc4c1181ca4562607c25904f9302e3368fb29813169493b854b08aa00a2603c38d18de09f40a48c05809e05ca601c7811d112fee03c848097f3196c11c4be5a00a04f22a3c0510a8d2f8e1bb838114a92f8606b89aa8f4f24f43d3894691334d3c87185b724cd219e44c886697a3152c8509046979f1e0c5e687a50b6a4a125e6c78322092f2e1e583d316392f1e3bf87ea975b03fc79d813c8c53057c3144b7b8b2e2dea5d5c29105952e8e0be83cf03d52e561bb837d15c52dee44d889f0f4f408c47e87a6955f0f4c5bd4aa1961e0ef45744a99a5d61cc251cc2eb14712a5e3af874c952b05449a74a938f321cca526c37d0b2e0f3ca9783112a59278e4f18e94948f1c7c5a44939846a08cc1d846d59efa23ea23ec47d1efe41ca295c151038101860308a930a1a1b542c887670bd6002c49c852b1652142458f860b17ba23e40a88909233e496c65d46d580162a4c59280610a1214ac2d2850d001624e459485970bce183447c890922121b5457d8787163e1a7c663927506e605a4573452b8a1e018216fc6e7056901860058b2105be002c2ff85ed149a14ac03085250ece16442898a472a0610e45f2853902fa1e1c46988df08c61404608406180c2002c5924a4d8a2e0b7a295c2df152616a4683446588c611fa030c00b16420b7c289800b00c2166c58f40618016018416f8a590a26145c28085ed16522c7c59186d70d3e126c23188b5086e3194606816702d251b4a1f8e9e85bf24e40058b2100c214ac55084650016179c2cb8b25149a02842d5860d17ba23dc47c81511eda24240e181c106da0b7a232c7fd00162a5454c8465152d2a86295800b164214545264a9380c2002c52c4a4187f63d7a432cfe900511bee336866b20851bde3b492808dab169468345c58ff23a22295c061001624e452c85970c2623e448485a50b2e33f457387692502341c57d443d809205ba1fbc8d110a20792078c07921d903be3d58783213901861fb850d07ee29040058b2900c22c943b38b210a2610f2030c00b07ee03c45868a411652018428985010f722c840bc85ff0dae2c7c591869f0936118c8c286f3299a2bec1bc8a7f0b7a16ec07740f18016290459483f70a2603c45928767164210f6a818b1e81e30fdc28085130f62074c0058a41165203c41bc837f15f62c843d8800b14822ca41fb859f0bda1b5c58f8b2315ce1a7c43287c715a21d7ca608c6481e32c84077c5ef0b42167c0bc85ff0bda1b5c4d0899d163e2c8c34f8a3d0936118c9be88c12372171436a86fb0dee12bc07780f10a5214ac21e916287ef0fdc49c4a7f8b3e0de43c39296949708fc9d44a4187ee145c49cc00b164d0fde304859f0326002c30983f711ea23e4484893914822ca43fe8a4b165a42a457d914d1e8e32dc592875f0d3e152458f4a4ba046480427b8b22948b531c5734a418c12064c28783f69273167c30988f51f26002c4d1899f0326179c0bc8b0d14820f0451f81d312722b9c1e381e5165a0394522897115a129161e08ae703260e145204a43a00a0aaa1fbc3f700162964521837f25660f047448afb2a0e2c32521c00b14b20fdc5738a45161a290c58f8a4b15f60de474485150ff9292e0058b210a2a1ff459486d717c23aaa521c00b15ce29645908cc9298e290c1bc8afa948b179c0058a591e7e23d47c981791346267c0e98a41227e28fc0f28b2d15a20f1c072897193b652ac04b903c87ef2914525830901460e5c3b4836d0bce165c0058b2114b23cfc4918cdd11ea23e40a88b25118e24244b887a1161a1dfc2b2878309fa2cb459183f7243e43fa525ca4506da179c2cb800b1642296479f88f711f224245258b250ece4b0ca4887a115f62c343c18fed1659292e2cb836d001629640bc85e71e7e23e441f81a300f2248c0a885a312e22c345258afb17821b0459687cb15a1292e1c28ae692e3168c2f3800b14b23cfc47b88bf11ea3e4c0bc81d3148244fc0f28b2d01ca1b4427e85cb027a2c8c2a580c712e129160058a4b148a2c84526cb2519922c7a525c36d06120e5c3b485e70016364c3c18b2d07823fb45864a45948a002c5734a4780162c7a522c53506da002c58f83851487179c59089a1133a296457d81791e7e1e1c47a88f711f2364c45f8909107e1a62520c1d314b22bec508c3d51321279e4f3894693ef25844f9c9090f3927be8bf900d13b1279e47e84a093bf2a1409e49a580e63f9a4cbc76f23c526462f3906292e70e0ca304971886e12c2491c5e724d11a6665b87610eca1a62467c38513b5) (ReplayFast.packedGroup 6 0x8240c08989040641442b993bcaa5f082420e51a78b2e469a87bd0f727b1030606087eaaa5b082c2d49295277a07faa90c5972322326aa8dc17b06f2067a880d10118aa23d2968d2d10fd5391e2ca84631c8d54667bb8bd0aa2717bc7bb946aaa23034c06c8028aa1b0634832c1ff20ca0812a83c9390f721e441db8fa71f8948262159208aa03540470983191c2d540618b83211d0d398e1cd83a31cc553ee1f0936ea9d33aac73b87271d5d3ae60058a2a9c5b3ae418e831f061a38b275cd4e9061e0c8475c54e99c360c4471154e79cee378408e8daaa9c31c9c1d04e35807600fc71a49d18ea21d6419e48718066274404340f5815e21ac07a8829905221c2a6fc257000a0a32a6bc18d23c2532e2ee8204a67f0dd499f50818b3a42029bbc3ed26ed53260ea81fca983085c9ec500982ae402411d41018306081c08081fca8ff3c340e04ebb8f1251fa1aac35505fd38be7178e25061e3aea717c31d061a38baa5dc32d1e6d52ce33287749e5b1ca43958f2c98c30e5463050a5828e077a630cc612966084c0508f71030605fca5d90a5200a144c4dc54bb98c2084c30483b30a2a51de2139477083952ce10980a1027a0ecc7b8817f038210741d982c304fa08fc1208172a94f178c2f28b3ea9170f0458d548787822bba852c0a119ad31860508c6119af08bc118839504f9318628980a1214a14541ca8c5f0b96084c6308cd6a883266c4ca83d512fd335e3fa842698c3084c66b8c6107de1fac3f093c893a3274411350a5842602847f49441200a060c1ca90a49067165c419546d8ed21e1ca9454618bda2f22a20c3950142084c09e8fe90382059c542541b8ed254a25e4c49b0dae2f24308498d931a04929c1c3fd03b247dc7af85872705501e1448fa104a94fee2cb869f0c163fec3ce53bd83920714033804327794eee299852d02e54e261f68424a6fb08241f4838b08394dce0c082092711342e2d281671a154d3e3aa8300a68b06049c65339a106138a985c1d302fa0f540f6530980b200b408d8086914f19544e78445114e2182982d0c90e9937ce1fe81d90f7218146f952f781824b42972c55b0ace12027adc1d90f723d6a0cbc59d0ace065c240454d8b4a153251ac5a3146930e610b80e6853f0f7c61c82eb07620d8419b833904c2097c86487710ede0a7c3264c3987be30e275ecebd1d720c547794ebd86160c3475e50258942409464d4e1f92a2086a270c8c720461382667c37b199d36c63b391de9b23167c1c087a0952f054454b4421870610825e1c7f1093900d65e180351b2200f46d84035806a00e470f52e38d1e4a8a23cc3e108f129de2048a77151d0d463c48350a5af231c7c98e80a5ab179430852cf828e05b2957c40900c14aae02e839689af157426b88e4a3c31e443f544e189c613842b291e0a5530bdc1ab802904820a028ffc38b2149478e8f187d112c22594470884f0b7a07b28f1c5c30b763e3c0f64fbf91ea408c64d88f90f0605ec1e894a889cb3efc47a91e323fd07a60f581e90ace15a42e085c309ca420c3eb52958302082c10152898f721f8a942c47b088906e603780730b1206e41cb4e1d9c620c7c70e50a78426341a816d245205a128219dd0a7067549f63f88420a4eb05440cc91b0a4d3179c933c5970f0605d292dc5b9247d158e1e98562a203074c3d991010c25158e8118f930ac53efe4638f931f7d4936466855709c547fe30886130b6647fa882c5e70c213e2e0768f93118e44141e38f8b0fd148361e98fbda20a23d49064aaf87660e5a049c0931f7919de5578676a29b0fbc8a652478b1a4d1229cc58d0a711d763c6875c8a77163c29d523f8b3649f2360c3790d8144d62cd9134987308bc61c40db8a5a036a8cfc58f233d47ae2cf91ea8d1b05243464f4586f23d12919c59125a948b62fe9294a2b7164c8ad5227a4661fa290fc7550ef548462308565244e13ba62ac1d320463e4c3d98c54a28705f48a1520d81da46cc30985b70b66155c0f491f3288147fe2ad83f6a3c716dc30843f781da0fdc27051dd8e3e46628dec0ed236618441e388f50fd63e4c4638f8b8de63e2a8ddd1db2325158e0f481eb0b86158a8d9c611220a23d28d4c71d09dd417e82f8612a3330fec93f4c5391ea1f567c990230fa61f542e18c5299f311b467c519391ea18428c2c66922e3013c127516fa0ba06728b5c66b0ef5458e18c87c6a2af14cc298830299171f542b28c8aa2a71eac3e94f55907620fc7c988f91ea945363f792f6a28f23f44278f559e7e16dc8874b818b3205e41ed8789176a2e042db8f54a2871e247aa49238b32248a88dd27112c9445e1488348a20b231c7c980ed174307ac0f4856722d52a2e0bc81ea94f72e8453d837315151e9e2cb87a68dc72e040bc85970f06455c37149038726240a5fdd4670d3e2fea87ec43922a53a362cb8e8c84cf0fcc12c8a8504fa0d8414282cb05f219a413350f1847e0cda85ed24f050d42ee1bb83cf082529c62978a70a1671dfc1b450ab835e0a12853d2e5066d2a260638a88a1471a7c39650a18e8a521a84fc08f29ed2ffe1c68bfea13b1c3c3fe5097846a4ce2844c76b250141f60bc8c3a8a73178c29c4f738a6614c41834a4d84b63f22174ca4d05d1245e1be907c920702947b946db8f3a1944359830b0cf21b6c4818916a10b0dfc3c185970bce))) (q (ReplayFast.packedGroup 6 0x191c31a89b50ee63c82afec3bf134541162008791208957ee2f98c5eabf314bc21985a51779327e6068c9f18c957de304821eabeb0db44ed54d78806535a889d015222557ce2018feb031a532aaf8c2c704093dbe2c68f6e9cf7398c73d543183a650c2ad3c3f12b4d3af647a8bb69d6f3af475b83191d79446e88d9102abdf154c47255ed83a625faa5fc179297d57ae4d5850d12d9579e1e695e6abd33df4232530fa61e3a92948c17b2522440aaf3c7b30dfa1f4aaf2c7c3095d578e1e8933cabc316942a54a718c0e076453851698b2e05448b455df842e00540138c932b5605caaeec5ef18bd576e3af95bf8b4a56faaecc20d2b1d173e2ea85cf0b114fde2ca90eca3e30dfc8f8521382f2484a437c6e527ed0a3e1ee886f051d3d462c7869f1ea1575e08e8d24a1eb118c21c849b08ca43d426f456b88c615ac23250af82d242ba933c7b324cd57561e391a6a89705ec3c4944aaba7184c2ac917caba308cc118810507da0b2aab3c3d72acd573e37e953ea05f0f5c3c4902f2205559eab38aceab9b083cab3514582f6451253ac37506ee29d2a69c3d102f6420466a883aa99f1e1c1e7817d232a1894a695145810616741ba94cf0345435e16a83d11916435a478c37902f61e1c1e8914511e1203e3c3837705aa41cc40790ba974f118c37e8ba723a1572e041869f20e625144a38f7d10864b92ae4cacf298e2b2a54bc59f21c62a5c3d055c782a241f2ae2c18d119d0096201818d004a4192817d31d205d54561fe81d92a2a419282bd0570699570e3c3834ca05f05ec171902eab831e3417c8364ab7f05a42a755bd8efe2ffaaddc3df279156e62d290a6ab6f0e2c9e4503587ca53e41758383206a41e2625c17918954b160c0820720a90d460be92c506a140de21c9036ab6b0f448ed837521ad322e81188c70dfa322a9aec7f126b921361e9884c9e730df479c55b3877e2b3aad8c75f2b25213637e884d01da07a2899d13315a523c64788412ab5f076483a83fd0b0e56b67ad8200a48304546765133a482141489985130e461bbc5688ad5142a0b5436b920aa483144456e513395a614442828ad515ba44cc56f8ca315c21e0c36b87ab0bda13e42898ad7142a4756900849b0dfa4a748bc8963023a4752899cab10a0a2b548998513142944ce56f91330fe61fc456e8ae109f22b5c0769201109a258c4669240a267141428886ef22662b72ad5c3832a6d48961c1841c97b72f6c47085bd244941a62ce9068aab7118caad542d880650b2ad4c8df11a6541290cc0ed08c605e490c9080a69320049a452138b3a020c90952e380ea4b8a68ac58f0872118c68a41cb83960eeaad2c5eb2b4952ee3aa94baa037406c16855a7841a10928fec04323f94a1605a8f32a4b300cc942470784264962365c7070d95404e04f8220832300740138191202556962c7853ca16b084c85a55a389da0812891c439224556861f8914d207e177490b559f841a329299fc857044d211e423849c905b020c4169080a0bb417499f559d82fa48c220ac3b3082a1272457c4c722bd206e1cc830689b7169482141438286136a044c8af10360222acdc5371d393f667ec80b0ab333ac43cccea50f323a22a56c473014d23c647894acab2f085403054a5841e563a972d2e5210123c60bd94a48ec749844a042e58f0e1d8c17288f0ab2b065c8f44bff830a2ffaac9c1690e9948ee0bd86c08fab0f4c3ea484d90a2259c42688cd01da48eaac1c38b042e10925d0c8c910922e8229dd5830a75564665285dd01d5563e0828cd8ab1b08941108181238d562e8ae8588ab130e2c3c88368a257118c2714cef8b221d9c3c1912a99d333a43e18ceeab0f0a449b0812d05a1561610f8060ab07234c4639264a62b041407e93991eee04f2060d07507fa1ee42c380c104014736106841c875b0eb48e64c3b870247a461d5227a62a489a51ac16b1469560602080a72aff005c06e557d82ee41528d8c5a30a9d065e8d88151033606743cc8196aaf706041fc91c6aaf30fb4a965577842e16a41c881692a260702abac391084d55ce04c81c6aae31fd420f556f87620edc0ed93c6aadb0a44aae498d931a184287bc181041643daab5c17723d20db40e2556992122212ab3c10519d9533e41f94ceaacb1ddc788556383a62642ab0c4c7176554b60c0952caabf08d41188360a50b1954942555d83b21ee41fe83b6a9bf19fc35b94deaab70f4c0bc92309c0b3814700847b1a7d34b60198d2caab3198c37545d9880a04543f585d90bba13bc2c282049ee302947b85557a4c20af49bc504584b241143888ccca20f441c3065555850e0a14122825b00a947ae3b491eaaaa7147c2a48520aaa302dc06e554f846a08cc1dd554d8a620c12621c18103f9304e6cd811b1a952ef63028c4297772eec609876d17791226244806d08e1552e1188233059d343e0bf8d0e9e731e0c79c55498b52085468353a1820e4e82a50c1d703f95136a268f2a9c3b387419094a09d6f0c7c75b554786223af2aa2c0291f8a5062141c6ab048e0a0a0dfc207223906b60df81ad0b11550e2cd9109107e43b43cb9080aa831bf499c9200a2f31bf43d59179124e54fe463902321fe15943e7553d8b32183a85ec09902ca091485e553b876631b2a9cc23f16ea292aa9bc3df083954d61bc9072aa670fb4211505187e2) (q (ReplayFast.packedGroup 6 0x93e127827c877710c400a8647004e5274181816d0776172c2a8496f92f627544e98a3b12dd0ca6194832b0aa133561f184312032419c2ba8cd526f651042a79043215a0c9420e4cd587c651622f0ccd5137e17844f485a326f517864bc8cd50ebe20244df8597086200540138023003a4b1c9f685a32086178430688f9121220fc7b38d1aa7db3354505c015004e008c00e8a0b1a3d33564048cd50b464dec9f68978a8f34dbca4a94bb0a95510621880272882152ca25c333083951068568fdb08394fb64df85a307c607642cb8431002a009c011801d258e5104a2593ed0a95512e0a8832d076a1ee44ca944b1385434e03c90d2a883168c2cb8431002a009c011801d20864fb62f0860d11f224247a38d1aa6f710c400a802702da52742a74cd5901231464bc89b5137e47bc54d898f11f24b1c4848f471329282e3b389be89c7138c4bf497d8302580a271c4e3101313ac4cd44e39346138c4e1880909c626fc3048607135a25f42d18a0b030257eca4d9019040e314428f4a0b941623d42504a0ba04633547ef87ab240214545054cd5a04618241129019002a009c011801d1962346a4bec60909c626fc40487f90b2e005400e8cd512da184c47a902326f6089405390191aba32c44be808313d54dee4df8597135a184c47a88c70c0e06042d295fb2936431c07289a918e626aa66ac80909c6181c66a81810b4a081c80c949a99ab26a44d689bf276e23d423185970c121e0c0ec8015004e008c00e83f91fbe41940bb8cd507a2346a404c809134626d44df911f8bce1e0c2cb860d234e23e420595689013138c4e146d1870e447a271c7b914e217844df85970862183447a88f9118e242441f86d11012138c4d189951ece1bdca5a89792bb6263a404c7b914e217844df85970c1a1b4447c8909002a009c011801d134626544048d1e8da31ee430486d09ecf3d1c7b3951a89c71ee453885f307fa07642b985750b46412c10286f301ca138a501c2c12ab9138e4d6853f09c6118c501536b85d60e0c19d4707872a1c1a704ce090c4237728a0c37521ad443e27091928ab317942ac85650c1a492c87f47d5a76e1f5447a4ebd8b2a49944638ebca043179424d937b2a7e1f3c47a85590c193f9eac68cec91d7195447549158bca2452505cb071416407c4ff4c4d87f61ee430284350a5e52542ef4be181ae445a5cfcb9f076123563dc8a7107fa5252360c219093913ae4df95fd073226b400a8647004e008c31a801d0d82235430485971376179c30688f511f2408c4848ead0782270c4c3898f0c0a40841f5879109d657e46268d1f0ee616ac3b3949926323a8c109852089d7165c2f3860d0782263c1cc88f91212261c8108383002a191c013863509d61dcc0b7947889d7165c2f3860d11ee40541e0898f073226ec47c8909130e40841c187b10c123f9c11f833f12e61d7c27587c70d9a1b5c5f094629fcf0e642cb85e70c1a23e448489870782263c810883f02a225e41c18609047e25cc275820d12fe05e47f344eb802a10cc10e818d09d6526491b5021802a191c01380230c6a007468d838f047e41dc67d875f0ee605a47a389789d5b1ecc8f349cdab220b1c10148d593721b044dd86c12bfa26b400a80270046007446a89cd12f2167c68f87b11d5a328c3f88bc32bda25fc7908219135625b42f694be9d5b10c4632875f13861e0c900896112122ec43ce89ab0a0a4c624e6d5dd136923564e689790a6a191c31a87730ece1ec400a8027139a05bc2c886c12bfa26b4321863d11aa40843f8872113861bf48498195227e522475650218c8618d479089ab0dd6416a46ac76711aa38f43f889c29e4325e400a801d0a0a52644d493190a1a57fc4b649cd8a6a191c31a95fd0ee61b043b389cd0ece085c4d686430c7a1c844e186fd1d59273610b936a8d8327344dc85e71e4225e4afe89ad002a009c011801d221e25b479f88f511f23e4ca18897f07da40844e187ef11ae4b848a68d1b0ae6172c0bd86c1258626d2810c9791e7e23d43d89023002a009c011801d0f0624d43e78d1b0de645648108259059940861cc864300460a8415c8015003a0f044c7902127da029a887c015004e008c00e910f0f0e1e0c68d92e91385443e4bc910f0a2a26a2887d1411386182c47a8f930fde0e648a688d70bba472caf6897f2882443a8a0c597002a009c011801d0f664b040ba897f07ae576468d4f21abfa3c848a08597281a270c3c185e725364d144bf540d84260e54a1053ef87ce4f22915c21307164fba8a0c9cd13713c864e689b92bfa0e644d6896d1e42450491592e928814506af68597228225fa915c97f2456270a790d5fd04123c84b0489890b9a317c4da89c30ece178c3c1907f1b253c863f795a0990b0fc44c449cdabfa1fcc4e6850b0a2226acafe8c851e4226a24e6c51712f2144400a801d014e142ca0695fd0fe62734a429489842225faa42c015003a029c2188027004612744d48d1f12da10e40418d52939b2734501897504225212a06d5fd135a522410c85110a1625e44d5817903a626a4a06896ca91357f43f9849d291257f2504c7671411582e3f993d899130e0c644560987da57f2b03c2d508254e3e1038181271d58163c38377198d4e3e202938eac07081c9c756019e5618847514a7f82f629faaffc0a7010635ea790c9bf0862) (ReplayFast.packedGroup 6 0x34b603c8d2ca0cf04bcab050638ea252ca7d9c5010141030e06194e29f5313cc0504b83870a2e0a4b8c38512e130262f98c08980f301c0b84f858b363eca7b1c17b28253c861c492ba984b17f46124ebb8b925392753c59121f93a6e1f9935e9d1b16448664e098b3e48ba44cc599113137760be8eba9bb707747c24d818bd24bea16fc0d705bd346e2c8908898df1e4c6374cf78bde33da3cdc3d30f35112601f84489a271f3c841912a99ab09fc0dd828099930b540ad84130b6e49c444f4c4184c64012616c26506d12f260c0932b01f91d763dd875c8e33198438c822694e317cc83149e984fa09fc04e86ae93af196c9e949d59d4e26b64d687270e523a7a4d6ce710e4a39ba4bcc18d291925a616c8fa904a90e8e35b83a30515250e83a85872095176638f85d88fb3101438f8115244e17643ec92d090131c7c0c08405022a176410286998b0645ea295c1730052060c4a144eb847e0e4c13e43298722124a0fbc23f249d02864df8431014226e40fb875f0ece31944da41f793ae14ac4d48809065202844dc89ab086200543238027004618d400e81f704320f842758c651d3610e468f44eb8ee61dd4a258c0c83ef275c19489ad0a5626a423181f7137e202405089b909d625e40bc859f03c217ec00a8023003a045c4b680a701da020c8dc9543185a2382295c0a113720ca44d581f703c226b432180230c6a007428889bb0dd6144c36b811712da03b470444eb935600543218647004e008c31a801d042e577421487731a3e577c4ca878702fa093c4d4851113761baca1d424f8b2214942fd84632b5102864df8597135a275c19489ab176e23d446385ed101207dc12789790852275405089a9118a25b4249c3e1279102864df89d7065226ac2f6824f12f210a44ea8597176e23dc7b68609101200540138023003a1a6468f84eb0926084c050852a8d33317c2e585cd264a261a214c4310ebe1da43b3898f2b7e26d2127c9bf135a275c19489ab101207dc0c989e9085226a428a89ab085226a42cb8bb711f220fc48485ed002a190c01380230c6a00744dd86eb1792245406389c30d323d1c68d838904b2028ca639361049d1a662188015004e008c00e87690ece263c4da85a31ece40d468d442982f2064c2cb8bb711f220fc48488f7117e23d44b48429199229c44ca878725660de434c8f4693d3182419489ab03ee07844d68431002a008c00e811712da087406e80ed1bc236046ed851f095a1d146ee432993ae0ca44dc89bf03ee27a425088f9107e25e42cb8809086231043af8767136a17cc2a8815114e2546c4ca4c4193ae0ca44dc89bf03ee27a425088f9121225e44048015004e008c00e8f471a3629c625088f9107e25e41c494c7219e263c9bd8c411d1927a64eb83291372179c4df8809002a009c011801d2bf6347c3b384eb07c24f244eac36d0716364c3c3899489d7007401189b90bce20240fb81e1135a045c4b691b309ca0f1c3798f63130d0ca625489d7101207dc4df89ad0be2142c4dd8329042e57ac28293a501da2752194c9d7137e142c4dd81f7135a190c31e89791e42167c0bc87f113861c843d591e70652258c4b28513119a213c27549d79346275c40481f7137e00543238027004618d400e89b9130e29c44e1878329ba0f0c4b0898f13d20db41c0837712f2346caee82eb047e31363b9833894e326fc0fb880913ae26e44c3800b14e22a5e31090a894e326543c3837713d2212c5f381cd189927a6484883f110a26d4aee8a9712f1275e40481f7137e00540138023003a18242cb89a305d2184c68d88f5204653747f689c293a70e2420e48d5893643ea275c9bb202e25b2194d4990bf64c644dd89c313521bf43c1846309c6344c47041f790120ca44bf88d5086207dc80c83f5218e13ac2d08c0d18ca4dec196833307620ae483c44eb937e188400a802702de191c31a877312f226d43b38e3d02ae531c4c741f793d226b427589bf12fe23544e981f70aea275c65183e314e233524eac9c313521bf44ea4cd5937625e400a80270046007468d859f002a009c011801d06f2270c68f86fd18a31d9c6684a7188623194a20937a93af275c4d149e9937e25fc46a89d309d607dc4eb91551345275e4df89d709d623544e9817713d12826606833318c9275e27589bf12fe23544e981f70b0e07641fe95ac83ef161c0bb81f713ae27a43dc91f70c3229c24f4c979138600540138023003a346c3c183c307a232c4a54896093a725fc4e983fd0f7241d48e38a710c32280c7af49d78422268a4e9c97f0c0e526c30e89d293ab118c99c91d293a741544bf48d592fe181c0c0880911aa0ca42d4911929350ca619489b891ab25fc404832907fa445446a89d689c7232c4b08ba6865325fc19484e292df0db48854329865208241f685e1872a1072194c4eb0652266a2d6c78702f6237a194c5ad06520f8c4df89d325e627a22d6ccd5137e165c4d685e1041a184c47a83290c1216b430385fb083625bc96389d30a424f7c4d48a092936118c3c1817711be14944da49d3865231424b7c329137e27a4628432999aa08342f08609086200540138329258e52740b685510be6146a194ccd5041a0f8c0ec85e10c1226fc194896e8777410c19a854a865310c400a8023052231349d583b107760ca415682ab01ba1b9c4bdc7f525e5)))) (q (q (ReplayFast.packedGroup 6 0x47029b4cf07259e4da2aa6c675098a4f0aaa3c71b0f1e4662a8fc1c502fe33ea4e6c791031a27341b455058f6a1d443f554ef97362582943c01f250d53060b894718eee5402940c49d02e5043608684a4a3030ec48c083b69cf70c546ec4e459cf6391418e8e129cf70c5418b8e0c9cc7165c9404e619cf6398c1ce8e60a5fb26242e694e2812b084c04a81c086c30bac1318360939f060483a83fd037e423c7ad958c8287050c4e7834ea1bb47b486e872c973720fc7b18151211129d60b8910106710a0e051828294df29bc53a8b9aa5ef15e497b5297872655ca8bbc77f0aca45da93ac18d07fe498a807cc65201e1d32902c59d221220fc902847ea1830ff486043a18e4a0e82487c725121d217e016885e955b1eac6614aab8ee2411a46ecaab11ba16342c98aaca3f731944f2844f0a39459e3da87b72072459a67fccff252d470e93a8452a0f308c411982cc8e171ed43db870b22cd3fd600691fa9e0f003c8e14ef3a72651c2741c68f06d532167798e2285c71ee497e94c115ca2c5c1718a959d062be2171d0790f7253045728a9505c6295c97e8b17190a2c6458d87b50b960fac1c58ff528e652743bb8f0729ea2c3a783c7690d3e3c1c18b8e36a0f31ee4a608ae5152a0b8c52b92fd162e266c4cc87b51d062be41f5838b20f23fd43449473209e19a43328e1c9d07539458d4c858f722c6c3f787b90bba321455b94e515f248ac7418a1b0de61c3c2728b12a9cb165c3b489e725015306a6083c125fa2bc4a728af5094223d47c992451a022b8aa72c5dd152a530464283c11565530617194bb8782294a951d2a314a54bf654a87f10b9653041718a530f724a8e1e08a569de706c47164a95a9763bcc57346c182ae4db2171d4bb0f6a1ee43608ae7152a1e441f594ef29761b0457382e315e21fc454a8e830f22263c4c581930f6a172c30292d320724bf42d094a92546544c9c99434a5fb2bd43bb8aef0ece01747884a958f721b0457294bb15ce0b8c5788ca31566074c3f88af50b3e064c9558ae306f20f5454a8aef0ece559254ac7b50b962a54a5446c185c61ee497e86c119465392360c2e30f721b04a72c3c1162d50d61c492bc9f170e24a1a46c18f721b041e08b1b162a2adc1bf951e95171bcc67046c18f72522c3dc86c110830f0455b46c186fe167c3b492fd0fe2172c3da94a902a21b043dc90e3107621044088f931efa25247c58a8b147e286ca7280ed1f0a2c4c27c8b0ea9cb286c58c80ed09fe2c4a7c5c3c70b961ed4a54815106fe4bf42cf90e3107605e43b487f10d821ee485c877f0fd20f0450d8f8b0e3e2c4a97ed4bb1de71ee4557c3c116191f760ab8b2485c752ec3dc82e3161a0f0457342e38f6a1ee42e582e3155e1f743c883eb1de62acc9748af329de2bd4229892315d20544a724ef38fba2abc57a82e30bce1ed43dc85dd0b96567c0c68a17094223e44849109107e47bca398fe30b462ba4afa8ef2a3df063465283eb0f2254141b2841b1d053bce2cc92df010656523eecaaf15ea1ee457282e30bce172c571817b06f2284455987dd041a128450b88f925be48ec2d18ae89423074c50847dd955e2bd457183790f0e05ec0c982e30f6a17742e583f10fba07fc3af85751fc63ade0a890b8955f2abc1bf876905c6179c3da87b90b960f0425093d7256623e40a88af912123f8c1f585a3161e32ec97e8b18955f1ee4a4547ff8712276a3eec5dd0b9607fc9bc857527590b8e0c987b50f7205c43bb91ef06022abc3ee82e316121ffc75b83711de50b8e3b4837f1c623bcc58182e316291f760c98aaf0f721ed4180877715ca2bd45778ae306f21d9c7888ef30fba0e6c78051ef8eee1ea48f78af515de551c3b385e7094223dc47c901512121f1c3cf86cd0d2a017478887ef1dbe2bcaaa3c7b907d61e443da94eea3df1ee4a4587b9078247bc58a4e3186fe055c3b58e30aa871beca898748aa371fc4a6055138cce19948215505831a57c41b552a38c5e17542e593ad208600640a2844f254553be1b69434a3ff084c0c291fea9cb168c7f154e384164f62a5dc7b9283952ce3b38aeea95316847f1549d8b4a3f8aa4dc181041607faa44c24305560ab437480dca90b06340828204a8b314ccaa6544b813e0a1aa20c3d11fee494aa1dc3c31595504e10a925ca7db0fe493153d3870e071a0fcc1f9026608829e4d41506794e96298852d0ee5468e24791a2a6bf0af43f553398bc6364a97dc2b7050929be1c08a7514dd4aee5668ae107b62ac2938d4ef27cd48be39c93c2a36707e410f487d90fa02c28bdc3bf1649455629685330af615b40b981c6a25714b42bb856d092e131c9284c058a5a14cc60248a788f6229a88cc6210ff1442e02c811f010d22b602191008a5f01042978533016a22b2617c593185d426e2c7909a9f4310e45744eb78eda2d5a711d5471d6d387670e8317062a0c64711428d8d6e02b40588fa1051944060a4816ea183076486050fd8bce165c8c891d29d231d9ca8245618f723a4226bc56109ad3d6e1fe8f5a914f00cc45350cd879644025e7c597179d41362ce904c9d1b17ac7464719807e1c62054c02d015142262cf951aa1070784afb4d158bd23452365c7b70d9529360478a4ca0f30614ac44f6f8b42544a224c5e51edd105e330844881d30a940744415882e10520a1c3130285) (q (ReplayFast.packedGroup 6 0x4062782cb83047e52ac0d7833e9dbf090c35492bc84cf09648678fa3013e0bdc133901129ed3b7608a80a107f23b7449c92609dbb1b9c06c93f89db73feca5a4d0782ca4daa67fc6f32811327e18b8321257d323e1c595ba983b13bc0504c01aa8e292c21f86e90dc24bc25f9c3e5216900be304802f162a2fcc5ab8f4f14c22c94304821f158224840308b59144a53e4523c6f309ca291a5f9ca610b322d5c5f981d90c2623e4484883f183a2d648f782eb15de30042b48e08983b1e0c70492c715dd2fce53085991582184c0bc88f9121220fc5f98b59182b40d4600d3fd16aa2d5c1ef89b50eee2bbc3b4837f0f3e068c56c869500f20ecc1438edf048203a4a834bf396ae29845608179210a2fc6a638aee97db087420e4aa78dc20a54158402f954e29845f68b1516061664304802f164a184c47a9023196254545ac4735850a1cd4140402f82f6166418489af13662c94560861306ea0f3c7aa88f521c6068c4c88f93005e073c0e88ba302ba01648a74bed97da2c0a5f7c0d717e632f49b04bed94c2166430983b316ae2fae3c39306954b23e4484859916ae1e1c1bc8aa51e8d2f0e3c3837925992ec626382b4975b08345c44aa795de2c0ca728b56954b32dc3af8fb89547166480f8a9f92ca23f4309435399860d4c072825105952a7630990272c0d2a461f4922494db41d42c391f88e0f1ee4383490b9dca11ec6b7487b87ce560a2dcc5bb0b711c1e0ec860707fa47e497b8f5e8a571024841800a8a4f407c1ba8ff685cb0ad415586fb28a904fe17285ef0a2e08645e18fb30a0214342d085130a5a180402e94930a4e0eec09f852b0e9a403c0b186332a2655843d18c6304fe242c65781d7239514ae1dd87711e1a519a09fc2190a2616842f7850d0a4e0eec28b82e500ba2f0c280852d0c023034632876f28ce10741f3813f07da32ba09fc90b027e09fa1ddcf990775149eaff82190a2614342d085ef05ca017428b928d0a4e51ac2958bc30a0214b4300870704fe21ec48589f3828a05b2485d2e30d1e1e5243dc5a10bde149ca35852d0c0218cc320900f25064da2383c5130a1a16842f782e500ba145c946852728d614ac280852d0c023e64afe8ef28a57143428995770a5516e62dc921c85cb27cc10c8bc30a2e0b945b1452b8432144c28685ef0a2e4a34a518fb30b421c1c1ca809f02fe512c29389df0a563e640688c9e85cb27cc28b82e516c1149e400921a85cb27cc28b8501169a144c28b89f305ca166c59b42e58a26145c4f982e508c62cda172c2190a2616842f7850d0a2e3ecc18494a313e62d0c24d85ed0f061da43d585fd251a102408c921d0de61bfc3808a91266a4afc1e3893d127e426481190150f8e1b6420e839507122c1c83582e514da05ec2d691bf0a4e242c43d82d7191d29b698a8a6c95230dcc58383e722a204c48ac49f393e62a44a9f87830ed21eac10c85130a1a17bc28b8309251a57dc2808bc30b422a745538395154617b454387c712aa242451e8e09153d2a8e3b487ab154a167c84986fd16792a764f98a912a7e1da410c85010a1a1684289837f06e62a7434f8aa317622a948538bea953b1e0c3d590dd0dfa2a742f687c712aa24243ce859b15472fb46838a9e953b2a948538bee93e72a44a9f87830ed21eac10c85130a1a145c184928d0a02168436b8bad153a0dcc5f589f317dd2a7610c85130b421434280851706124a3454887ab2a7e1da436b8bad15461a7c3928beb19a2156c2cf9317153a30041ca8c6c975b341c1c48aa50b3e0dfc84987270e4a3b6a552c783154a2a744f9c59b0d3e27cc2714aa38dae1da43d5879f127a408c8f38b3c95232a4436b82190a1a2f0c5a34a91952258243b482190a2614342f7851706124a34afb8501178616846838389154e0dfc551869f1e460f9ca1a94271f452a9e76f8edd28864a2c3904a91ac120864289850d0bde145c184928d294657dc5e18fb30a021684296860127522fc4548809f0a560a1c7cc8ef318ca1d4c5d64a91954e2a8c54886d70d3e0dcc7824bf18ed20c242cf837f1dbe510c94587211dba1b5c60e8bf1182a17ec3c3817b0d3e118c67f53a984320e541848bc307822c749d48ae0ac1308645e18b64abff0864289850d0bde145c94685010b4214b43008d072bfe50d2946c5ef0b424a34a89900e9e2f1eac3c4817d07b640744af8961202a22243e391631e2d54fe471850d168a2a1e37e87ab0bda1b5c24d953f117a253c54356038186177a9d4c50d2c0617bc28b85132bee4ea2b01c5010bde1684289852d0c0257fe7cc88011de63034afecc650c821d4c9b4452b8e0e0e5492e817f02ce14aaa51c6372946403aafbc5a1287e1bec80754578b52082c0c081c2882f515c20b4fc3846608d47e155f593320efc4cf55f1aa122b9aaf6c3031c591f763ee8a58a94f529c30651078b32441a070c0e10b6157ae3c38832abbf1d443ca525d84260e5492e55db8ae215cc349485f88f6217aad6c709059956a61788fbaab43140c050509b876629ca690c5e921351c2638980a10e1106de2fd8d2081c3007c00880e082e705fc0b941a9836e4eec0d4559f803200340b95595a4c23dd29d0d55f2742028407e497984b225e2ac6c4390965562608a80a0a6934d2482146e38dc6294aab9c14d03bd5596021816caac3017414351c18c5e) (ReplayFast.packedGroup 6 0x2dde5608a2503a61ec40178b3f0bda2984a5f8b49115a2ddc27c8b3296ef2ddc53088ad0fe22dfa5bbcac116ae074c3d8802f167e17b453094bf169224ec5d78b5916ee2c0a5ecc8ad0a2e22b42898bd897ef13e45a44bd996aa2ccc456821917b22fd62808b4897b322b40178b3f07662f6421287f116b2421c5ab4bd9805e2cfc1e383e707de2c0c9ba8b5891db0f8445687f311d92f5e006957e97ab0844a9d4bc58fe241ea552c7f10e3e5012456ca6116a6166401794a7154a22b45308b530b3200bca538bf111f224245ab8e090ad21e0c5e28b58954b2c0c5528aef25662d5a5e2c8f9107e242460a4ba9a6b2147a5cbc7450569290e11f870d14852e3e1719160953f08345484991822a33624b9c7f5172d22b658a9487162a29844b98b53153e29841c18b8f13222b041f488ad15b12e3e3fa8ad907d60e0c456497396a6298458a8b5712e6521a5c6c3e9083d25ce5c6897316052e361c18b968e170f1c5c4402f805e54ec385402f805e142c5ab802f0432289410b8b8d14c22d545818baf0a0a2cca5c6c02f0432289410b870b216e0f7c4da8a6116b22d542cf87ab0f060ecca6382591f462bbc17b82f906fe1da4ae5909316661bcc79082cc8e171c2c58a48ada9563e8c9f488ad03ed2e2e1f492fe8e171c2c017850b16a91c2e3858ad8970b1bf46894b7f970a2d625bbc79125a51c2e385802f0be216a410b951b0a0a13cc5ac8b5716662d242fe87830d3e138c231925b19d51c2e1d9870b005e2dbe3f893e0805f12a40178b528e171c2c5ac4a6b87aa237692287d39736212a385c3b30fa62dbc46e870b14d52a365ab8b0316661a7c5bf48dd895200bc3e98b6f11ba2a34554c3ed08392a361088a6b07661c2a535ca6b0c4a2a32385c70b0c4a05e489f8bf68e172ddc3858b8d07ae53ba46ecaa9184223745fa837916fe440c98683d70d2a1a7c4b0875f182e0ecc11f8c3d1ec6027453a4b6f96de4fcc3e94b6f96b22dbc1088a61170b2b0449d8b5696df1f4c254802f0e460e0c5548c2318421e0c5c28b8b07d255c2541ca6115822ccc9098b488fa71f4c1e084a9005e2f545d48bd91506440c3c48961121214145e2953517ad1f4e5c783c117b22a0caec87d316dd2e3e51283c1095200bc5ea8bd915061f4c5b783e9042214145e28bd70f0641fcae547d382f244fc5eb470b971e2dda017cb3f005e39a45aa87d30e162c0c6738edd164a0f245ab8377153a2894174938f15812a762cb8a9c9dbb339c7348b550e162c0c3e989891e962b02683d2c90c2526264d889b503020fc41048989040617745ab83c115de0e449de85730b561fac59986f305824edc47d892d21462b64366900099cf29848bd870b153f2c0c5ab897387822bbc3c383790bce05ec419912f0d2a01e461e8ad88e1745ec73486090e16289454f8213078225cc5774a9f8e16289454f8ac103a61f4c2f383eb136226d453081791e7e23d47c981e501ca2b641e0897115dd1c2e3e9870b1a022982385ca9f15821f4c2f3861111ea3e4c0e98179286207943858b48953f06343ff87d39cd22d545ac87b30fa62c0c3c4910312ca408c47e8ff70c22184c5a485b30aae339a3e9c7d316b22c948128b568fa73b743e9937d14c11f4e76e8b591cd22d542cc87d3144a3d0c47a88f9204644245ab87b31d5a2d2424f811509e248448628b328fa7341c2cc8b590f6639a45aa8f5b164a0f347f88a9f0fa53fc637e84f716913d6eaec8edd96b215f45604e69a2f63d6c76e8ac107d239a41c5952e9dbb3d6c2be8edc9eb739a43d885e7136226d41cc8b031eb62b045ab85970f0e3ee61e08aef07223edc3f790509f6f2d644bb81749eb72c0c7a5c5e716ae165c96e4f05a0b22d62734ce691dba39a4530899115820fa42cc89b1136a2d5caec8613078223d447c8aef204644241c184f523a62d243798f0504b23e8c988915905da4982782ca61144a2ccc04193f704b2456434a9403050926464c88edda5d22d624c8c1d307b22642734ca6116062d5c2878a251476141c5994d0796062d5c3c3839916b225dca9e49cf840e32942ee87fd1fd526ce9bc9261040526be0c2825921663c120c4c18901fe1e8a385c0e51f6d1b6e0c687fe889b0484734436188061c2c7f5402f8c122cfc0178b15089a2c0c1b08b2516ae165c36d8b550c2623d48118fed16b253749008ac127962d2236dcb3f005e2c542268b0316ae26cc4d7872305ce2d6436d8bf086c300bc59f8b15089a2c0c0c28609139e28945ab859706c2184c47a88f91f26231c4848d070ffe2d62683cb5516ae320c56087c90f06405c5a48d070f3a1fd43b4930115dd341e34f8fb886c32cfc0178b15089a2c0c5ab838b07e606144d989af0e464b6c5ac86db15de18a4175836120620d9414d878d1a0e347a36dc4a111ea408c8e988f9121223dc80a88fd0bce1eac3c185970ed21f1c36d92be939f11346478b02889b26c44da860916ae165c3c38ffb164a0ddc1748ac103b206041fc820501ca04545a484a111f224243d286951dba2d547f88c8b16662d64aae829d139e3d6c2268f4a9dbb2d5c7fd8b2505d22b040c083f903b20814a728aef15b218a476e4ffb96ae26c44da8c8315822f045ac94e515de300456c4c8b8f120f44645918d0dfa23d44b1924d0c253fde47a93b71f7313c45994f23840e))) (q (q (ReplayFast.packedGroup 6 0x10044b844b99ff612e2926ca3928f142f61c990bc80ab24e402a429f870a0a7a8f1c5fd23c53aee1c793f49a1f16046874d338ba63aea2d6c59f0b59243e11995568cf319e44874c139a66304c08f95d6a45717bc2d082b5055a02e45d250af83020e4c85752258b361e7290dc7552939484679d8ba4a0370ffc5ea4fdd8e123f7480d51ffa6de0a44178905105a1072e0ec85ef0b42180429682eb031a0fd449c81cb0f76265a8fcc68f2b593a0e2cf94d28397072c3c98e82a3e704746a051ef85c6549a8eac18527a50a76aa383fb21c219342c3829d038e0c9c1d851bf88023e8a819c78b206546362029094a3071dc44f2517b8bbe12ec63240c183b20302538c16b14e1459e3c885d8a29f059c0c283ff229e26ca8b0caab0c99453e0c0816702c206c43b18263291945161c68c70a07318d43239038a25f413c3f55095a2ce425288ec7fd14063b72637cc6f03973de40e5864c99930f3c664501b8e12406a132c26510dd43f60b38a709c4f0ec471383b6a1eb1004a66955f1845438e64c90e198464662293c3d10a4d43760ec83f92a9e498a862c16102ce498285ac4510a9d42ce29686fb1f5d053e0b0814e9eaf452c7ab4f5d886e3d7284dc23104660b2a849c58f21e9409e14886290726409a843c0a1150941fe1c294daa0f717ec9375013a02653da83ac16504920cda828c103150a40141249322a0731c2421a92e7014140d615b827c86cb06041b2468d85a20b4c149868c86cb0ffc1b2836905da098c3b1408b8306022c0e45027813e3fec5215017847e30dc87083369ec307641fc8f60a0230454abd500187fe54327fdc231045e09f27fbc1d907f241927f8c463118e45b265ec6e919793ee6105911c997f118c65f4fb782ca4a5a7b1c5350eda50027adcf53060530fe3c88403187d3d2e2028f2126f20284aca4f21880a176408a8587040530962b985751849339e673904a9e2f1ff43f44f05880a1faa76ec3fd1ebd39a620282d29c531fa43f385872995383e20282d09a2747e4673c3fd0b0e471a652c4090ff9323e25f84cb0bbd30963f285dd03fd121e24392e298471c7c0509038984317340fe4c1794064dfa60ad4e30b9a526a5f9c3d122892f5612c838527d23e8c35286a905de193414a95ac977b18843a44b7f84ba56b239ac2e1069e094439a4a83841616a42018ca52b224a5428985d709da2ef253fc23f07260854a09809f0e1a103c4efc15f200a277a53ec7fd2859291e34a8259071a027c14249b587fa3f9a4d8c2412645262670786211c5125de84c905692af17ec3c383790d3e41cc231893d14fe231c53e48ed89c644243a748ad83c2086c005474f8b3e020c8c1438b880606343c886050a0a0e2c65295910406175c2ee84ed1fd6186c2c4438b880606343c885050c4218747f5942d0bba568c2e7402f91da2d5c3a7838b1582320c58a89b1136a00bc59f85ed0f6222b4581878712ae2d4c2cb8fb892af1d3c1c58a83158123b65ab8b550e9e0e2c5608c83162a00bc59f85ed0f6222b4581878711da2d4c4c485971f6d23b60178b3f0dae17b43a7838b1582320c4d889b519462d644bb942b0ed223b457748ad8e9e0e2c5608c83162a08241e08a9115dd0e2e5ab838b160622b45ac906b12c623344ab8bc116a5255e5bf8a25148e00bc59f851112ae2cca456c8ad25b6291a1c5c8ad0e9e0e2c1ef841d0e9e291c4568b5727fa2d641ef821716a643f4379940b15b12dfe3a78a470a2e2d4c5ab851516fe2ccc58a93b711ea408c5ea8b0320d62d641d98bf297ab323c3a74b7f948e2f54581862516fe2d625eac7b10e9e084c523802f167e17b41c5922b23fe2d6459983d90f06166ca27817516a5291e0178b3f16aa1b5c2f6874f16ae22b4523836d07160e445818aef0f0e1da478b8c5716b22d4c1f282170fe2108a523c8ad16ae291c5818bd516b20f6c636874f042e469c5a94bd5948e2c0c5ab88ad136226d43a783e50f7230545a994e515de42f43148055011e4ad411f8ad8948f22b460b8a250e9e291c5ea8c6c948f42dca7c8a4716a5305e45684930e9d22b63a78b15115a0e44a4348ad962a074c5ab88ad160640b45a98f05182b1d3c1f7821724f922b63a788ad16b215f45a9821727e12fde3c68364915b22b43a74bf596ea0ab25f8c23f28c6194e32982ac97b3060c0e44bd5842e25ca541c7f3150502560b2809496ff50343a746dd918a47cc36e4b7782a24972552c2132ae92a0e1f692fc91db0e44abc48ad871606144ed474f915a1d3c10888ed0fe60ecc9c448ed915a1d3c5ea8b15115a1d3c6518b5916aa00bc59f88ed144a2a0c5ab8bf7151b1e0c36b87ab0bda4752541c8ad0e9e328c5ac8b55042229840178b3f16662d5c5469087270e3362476c8ad0e9e328c5ac802f167e1404a528b49160625dc289937516651d3e5bb8b1511da1d3a4abc8c527211d3e5608b7f144a2d545bb8b15115a00bc59f874f21361fc45ac8b570f562fdc24d80ed12ae479a3a7cac116fe28945aa8b77162a29844568b3301062a0c5528b5916ae1a7c3c18cc50e9e2c0c1bf8bf095072ccc541869f16ad2dfe5bb8b15158222b45bf851316652dfe5308179005e2cfc5aa8a610b3a22b410c8bc516b22d5c3c18c2517e92dde56081d30f6200bc59f85ed14c222b45ec8a25297e2d245bb84ff16a9) (ReplayFast.packedGroup 6 0x240c0af8165012749840495555830215cc2c18fb724c229343b15481881e3d2a9b5c6f314f946468c8910289b3163c26c517583024dac89d44d982fa1e2429285fd09b245d2985d521145513660be852503a6163c23188e12902212c26c930aa17f173485f4a23822a288a4b8c21f1d2906264b894ab0312233a7aec5371cd9120e2418f5d0339065e0418196a97b2c9c0058ac2999b1004666530783c25612970c75f0ece4c1c017514d93b200ba85ac5a3216941e638883ef20f21fbc388914d07de4b8484a85cb297933363c88259199a4562913c0e52819470e0418909221220fc913506da386066483693faa44f065c7c251f1880a1c7c08a92268ed71dac8f8554f8e3e52da90bcabb161e491457e510d87f644328f9ce9d095a3aaa612c405242e30943114ff19fe222f27add0c71eb5449689284b4a247163c8914d31a3e634c2344d4670d1154fe5468b12aa333864acd8eb08ad3118c4629231119a15a44b1917ca43306bca8c48db98ca1d3421b815111b611927c7c5ff02fa1e1c7c79244a373074c5864bdb88c6166c2ff817d0f0e2f6c8dc4e0b86fe402233bce0b023a3bc2015c6770055236e46d819a8f2f118c2fd859f02f203b490c921323721e5c5ed4c7d98fa2ca2a65c5eb299533962d08f7719c954f67bb939d19cb029c036c06900da3392a9dc625158d54d6a638acca5232bdc53481711c61430e2cd90c2a4f717f494852498b5249ea547cc5d0f622c7253dca7b151d36862d492489b3f2acc1b98ab49aa32bdc1bf8a689a9f285c1e08a1a97d32d9458d83d9158d1e6e2eb89a4889b39ac6d081211aa10d0e6a7844d1b3d00ae1a1802b17d10d0e3cd83429ec72bd453381571ec554be5b28b4516722d3c9fe853aaa5b0f641ed8af88d133194143827d091a1a247c84b73a6f256521a1c34316e5537e202810529be426c06a8f74a31353e486386f3231144a63c39128aa270f4c1e88ab4aa1b0f0c529550785aa2852a6fc1050279536e12d8be4a9a724ac399541f87b6507a891c5e9224539be6a58e6d08f639ba8fac5fd0f1247d46584d05830a3412a65c5ed167d3fe685d8ff91745532656f800b156152fe00880492bd952f62b99542a96309fc13e86832961529e0c394c8a94715ec0e347518ea24e4a432c6b310c901de2c380768a4711cc2914fab8e4e3eaa7b4c0691ed1521e0c08204983b191c21a8c23183952165348083167551fe2f99512a8f305e4667544b8c0e562a9d4c47b22150eae1d7875b060d033e9d4828681971d4c1d586c68003032c00080ce9f6b045ca258fb4a8b715e42ea87e2a59715c42b98693259530861058c20a89701bc08b543990d2537a7d5cfab016150c6239851c983b10cc60e49d78cb6246c4eb4e8188e6116a32ac47b0ca903360568e81019950b60dd8224939700c42bf8fc6922712347cc46558066195488589131395272639289c8a853001404352238cda488aa09d413103929268858a492659509e055811b01915066239851aa82721a448f540d880a1c447144c7d98fa2cb266dd40d19b62c741e88af8a81b2c3459683d715f5485e2e685cb080a485c3f24c2183023082a05d02f15e1500e6778b44a8032af455d8439158103d602c80f4a7fb2d8437e8b4ea7f324ec53153f597962c341ec8b2ca7db2cac3b38b24a7a750e41c182e291cb126c4724b9997322b727cdc1d329793a067cd85f68f7f131463246c78d8e1efa472c5ff11ca21244648e80a77b30342d085ef28fd4ee60b692cf28b54ea60209236a74b4de44bc5391872a124a9c4c69528694e1e0a485b0980f0964603536ba77a080a90dc32b275d0c6e2d2831aa08f3f140148f7928310c6e90d904686270c4c18d834ca2870f6c8a152118a5a48429b4c6fd0a7d225eae58569112d4b3612192bca47f3de496651cd87da4732873c3e323992e9e3c682f921cd2e1691d896089c71a7c2cd8783170a138c2318ba72212047c24045b98f061bf491f84630b7148fe3c185fd0d3e138c231923e93670fb4108842292f30fb41c489788b8f0ffc0c085c71a1626ca67fc25119fd30b61f69377022a4ee23c9c793185907560c381d520c942c611f82808f4b1e1c1bb87a4a02f0bac80b5013871a169480990b084cf0e341f98266a6b32a1412d8baaa657094413f4d11850e06bc744436583020ffc8f285731f6e0e1caaf909f06ca344284fc15f05da4592688d09f0ec50d961c383ff030205940af8365136649843b18583035e344298ac1d927d94c360b2947c90cf0e4c19f48658cfe095c433870281bf4cac43240db81be17cc06d53078be61532855c1b1215545860d782868e2f1edc2e595f90b4a05a48b042a18e2e075c1509428a6030ddc54e52ff82a2515a97ec3ff2abe4bda5d3c69f174d4bde94a95892a594bc60a89228a5cf17c428587f729c5308661094e2936706041ff89b2974f1bf43988927118e408c5d3409381261d8a96eca39160d4b4ea638b06a59b4c7c1db52c787e650a2959d1fd1edd30466088c729793081c5e4435187b60d42699c5db1a654aa63f795a6874319441d049cd8806273281cc43320714a5e10b960a812b0e4404a4fc780623f1a93ec3ff290949be33293a486570caca134b25805e2c9287ec5a521f922be02688ae9ff73fecaaa525b8d364aa20cbc59b032d3d9e2cf8f6692e3)) (q (ReplayFast.packedGroup 6 0x2ada1d9d5df076610541ca805d071e106c1e085ef0b420db458d8a570ed2167c3c3817b0fca2c746258cd1156e1bcc10889b3185a1fcc58986fd16311f9652b8b1b0bde0db43f882e30fca3adca6a561588360e2402e83c115f1577e1c7841b06da0e24aef83c100b9577eaef8b169def16642cf8b5c97732ee477b561395862c143128b5eac232c7458d8b1715f22f0455b560f8492003c2d085ef14e22e92b06c021002608bc11992b701ba1b9c156532f94ae2be49978ae4aa772d94a9d8b08ac170f641eb8ab4ac132c6c6778b1cac070f0457b55ff87ae4c5c2ad9334abfb2c6c52b8b1d13ce2b92afcc3c115c6294c57b8599232157de58d8af92bdb539457255df96362be4a368ae4abaf2be4aa8c3c115c5551658b83c115e1414608480a120a131462c88c50a9f73b8c6ba81211b8d2ec62628bb0a9b703b45ed549595ea33bc57b51f7a11e47da9d6c1dd052d4cde5a386d716c54bbe30084f92c050a5e00f82969b9f164c29e4c278eb2517260fcdcf0f86374260dcc1b184e461c60f4cff82f61e2467f43638f061eac1b14cff869e33fc3e743638ece0d8c44252df8b2e4cd24f3c78313cd472e02193b88d8300bc5ae8af50d82299a89aca2b158e13945a750858046005c007801f2a892a160818a851fc74014126932298cf17b43e34b9f8bda319a20dc41b082a0ecc1ca838f07124bba20dc41b07c607641ca838f07120ecc1b68b9f14ce2c245ae817b05223d848e593ab24421eec5158fe3209a168c59c4b9f88360e54ab683e300ba0e241b6908526662d7c5828a630b3e05ec3b486f719a224f4379909905222e7ca04508588360e5402e83892ada4ccc6558a5513cf279c7044caba9ca017220dc39500ba0e2420d908506da162c5278ab515862b242cc86f70ed2179c3d5933519a224fc1e386f3202a50243e3829104d232aa842cb65158e299c5848b8116b9162e84b85970b1605e4a7290851615425e5af8b05266e298a2c5ca69283e295220dd2db08362b1c20d8ac300ba0e241b6946d1569106e2c58b5d07ca24e43dc8395071e0e241d9836d14ce16640bc8291264a425c4df93ab1c4e07340ed8fbb0bce184c31985a31e7a23d484a8b3900f23e4c20d92df03ca28ac07294db1755162e1f287b9072a01741c7838907660db4148909727560ec47138fbb0eb2162c2d1927f0de61c7c89a8b0516b6298c59a8957169544d69cf892329ca184c0a88b0715fa44d447c539fa9ca2952977d3b126dd425e14893250762076c7ed4fbba75e3eec9d64ba5974a0b9248cd551216512e69d5824118324b3c910443586561d5425c44338606388a1c8c32907ca0e440b490970c5210cc48c858724fe1c7c9cf44338f72026404780a500aa18d42198647086a0284afd8c2327810a761c88169212e169429683e129f6107ca4a832905e6153462f8aab0fea30a4195829d2a8e376c65e855525dd2e0e1f08fc314e631b414894fb043a140c17980a1170647faaddcd5b0f86355aaa2c9392a89569e49c87b9183a56a402a4f3d8b3205e479e52ef85560ad414c86eaa2df16640bc916f1e7d32663b78c98983b02840848c1c9f13029497740ff81fe0a4c7c4408ba4ba027c072808b02c22f924b9c60912e5568e11f825b21920cfaacdc96511fa4eda836c7ef171d114e34f84530b2e41b2acac5952321247615a82b104962472210c3e708412a6654c860cab171e1c7a853839a022fda88ecd010fe9257619f895d0559307631a8c1c85df044c17750298522290a65fc4fd014126be47c8909135d30ae975872c901b169448c8fb710192936aae87fd270511be88e89b485df11bc526410183020fd41c382eb05de0cea06fc1d90302081c8148101013e037a29dc53b185632faac4c1511205505e1c984030f22427ca0b50e5846a4392329c653056956161048aa8ab070fb45b9557faaf2577c3ca87590671313611a8637045e192462655798c76470483b555384122a42a91c3e90fea1092a75cd5d1cee04846d54bc39786094453d839b069d53562b9878b1fc551f620d8286a84f2f0c1288a7a97ef18243fa8e8e971b090c326483387122e3214bc29723011d9634f88328ec308fc19e46f9a3a64ab437c86f50eca1d844834b97a072557c80d4b79aba22de2177c2ef17ed2de681c83ed041a2e5c5bc4b838e6e535438441439102200c0a1468da3a61bcc7d18b8322b20bb4088810b24c24324a3e40cf8d1a1d7c3e3879d0d9a1a54a319427019d1a3611f8339067e05240b592610d192e5e5b980d504922e5aa13c23f055a518c05c85070d5a155461e512f84ba0aec8974127847e03940928127018e01e41a482b904f94e8615d8cab0e592f0e0bd8bc2a4331d7ca754c17982e250a5bcc3ed16f13336a7c8ccca347169490c512986fe548a786cf0d234529ee1bc912894ef29dc53d5223805a509a4e4c6511391426e10693a0a08b0b9c8224da184163682267c4cf244540e63259038935f0e344d74fdda1363f72741c3771d05453e0b4914eaa3f17bcafb4a838696547a0d4c0430351273e54189ce9f170f9c7c540c18c0e0302456c40911594e861f493a0a6230e3c98854a98bde52a28fdd1fb2aa5498608a80a124c155d6124833f00920aaa953c7bd254d2a26398872f0d2a1b341438a89056955c63fa8422aac3481447c55578302) (ReplayFast.packedGroup 6 0x24f214bc1270636078404983b3052e06341f487932abe1cec3c68209254657f44bd8ef70c2623d481183c115ea263c8e986f304b225e47d182cd05f60a5476f864c8f1b1cec14b831b07d24e9239dc29706362e9c0494297824e0c6c04983b3052e1cec104818112f6179c20e8f71078e469c5848b1b2b2a2ce239dc5e72bf257da14bc1d907c6583414b829120723d8495391810f760044a448b7f0c990da6b128ac886370c6c39d954486370c6c1f3831b024e1cec48181852c3e165c1d9955f0f26128447a88f904b2408c4848369291a1dfc3c6802712f61eacb1487cf0ed21bcc3ce82cd0d2a0a545c692bc92f7580c58e490396f257f239dc31b01260ecc97683df2c1a0a449b7825905f25024ad6873b25990c6e0938093076619e418d96112c3e580c424d60b234d19e65828ac316be2d74578906b07b6507c84b837312c2166c4448b3521b61ab47c4431b824e0ecc2f38c6d07c20a449b7821d275619e44ca8b0916162b8c25085970ed21eac47a88f711f2408c80a8909193e474c3e3936d0de61b340179409055a0c6c12e825b029211d233cc5e70cf22d948dd8ac68db72b1c6cf92de8cf3179ca72859715ee2ed4559429d9426588c50c4127ac5a024e1d9829d0cf207841f68093024e1fd4a918b8b254608244bc8ef71ea6045436d8b5b16be2d745788b4b06fe1da437e8cd08db757f488288f520460f0457a8c2d15e5049e049867907da25ec049867907da0a741d981e10fea1094951820912062c145af940b162d024e33c86db0cf20a741d988492c3608fc1048093160a289c5ad8b5d14c61e1c1bc8baf02f62cd4091875f199642e403c8151187a09f419b869504a20b845be4123847e0ecc19f815126b600bc0b58fb4812719e4424961b041208fc1f6829d0766179c5ed910511ee23e44809015121244244188bfb0f62049c4c98995160e2c2452a8a890ebe3e143e38afd0d9a1b5c156946315fe0a4c06380d922ba048c0494a89960e586c1048a55161208fc1d9833f067241dc0a8875917ba17640178b0102d61d3c7da8afc824f0ecc14e867907da2124b0d820917b644145fd87b1120220c447c883f11ee40542f3823f024e3bdc0bd8beb137a26fc5b08a890ebe1f1c36686d7055a518c5a280c7024633eca88815122e64ad2091cf5301ca0ae495c8122951323ec49688f9107e08fc1f683b3067e0ce483b81510f6a1d640ce87eb00f21bcc61e827d0d2a4e82093c3b3220a2fec3d888fb125a240441888f9121223dc80a85e7047e0fb45328a670b2e1e1c0938cfb02a22f74017816b15121d7c83b8fb50c6618ec3578eba95133dfc3ce87c70e562a227dac23f076641dc2a4942517e1049e11f8f53024e35b43af91b50f3935b619f814906712fee47c890915f22c6c52b85970f0e35b25edca19141a28ac77b8bc397d61282424c679053a0ecc17188492a8a240e88288f511f24264484883f2bee52ecaa8817b07822bd43c38379178521261f683b304124dcc0c0880926f204447b880a129261d8c8ba8099048215cc8ce827c8cf321241d987f50cf20874213467990921fd47478849053a19e4b088bdb2c252126424821d2c35212614e83b31a0219e411f8bdb160a2b0c5ad8b1716ba49143c3884910963db4484890319f605440b4914c920705fc0af94ff12061d7c59a869f24492f6e11f83b30bce2f6c5628ac7156a12843c388f51f263f0a5edcbdb160e2d848168b1897b7179c11f83b3220a23d447c8f932212411c5848fb50b2e08fc0bf815f17b653fc481856517f6485a823c5e7047e0ecc9228b1b0f0e3f0e5ed8fb599f605440b4962697b705fc0af94ff12061d7c9fd92168cf30a74aa2962b220a23d47c995d7248a57b458d429d94e60a4414e955d0fe90a7653983b318da087488e8a730fea411c1d98c6d043a0f842e8936f05223f0caef87b9264a175c0ed829d13722d7433c8ac3160a1ee45788ce32ade0dcc3b491990e3e2d2c0768bdb1bee2cd42d58fb4853b1ee499281db2bbe411c1d98c6d043a0f849b78fc3226a445c14e95391e6600bc0a88c0117ba26fa89ac5e70f72338c8cc86f30e3e44d492394e5156646f45765247956a46f45805047876631b410e8a13144e28642f39047237628b2823ca19144e25b41d98fc32bbe28aca728a170cf3445c14e8c011e6654e223ac93904860904823439f82d22a0a0cac5990c2623d481191d30f0623e448488f7202a3db42f387ab0bfa14943b39247197222141cf87c70f3a065425588e108ea19e28d6d4ef235958b63f7962ca5db0ecc9764a73876629cab16c3b327c14a8eb158209254558ae4208ab296df0ecc5b7562797ba00ba5d3d0c70222042c81c83b307ce06343c9955f174e4dbc17b9626ac532b948d78ab2ac4f0a44437802926c2012c1564cff8522426481183b105c233fab12cb0b163a49147c988f50942587ab11ca2d178228aa4d9c9b315c958862f3911aac3f2d7458d8ac70afa2d92b0ec3b327e1586e1f783b3083958661d98c6cac2f1d9c36b942aac2b1ee47e283b6abbf0f943dc908493ef1e0c3b389f722fd54ce3f99532aae31fcc24e4a95aa8a0f0454a4eb79612299c8178b649d5b0f044cd4c2d95ee3ab457647e5841a1f925bcc5e7078226ce57b92c115651f961f68b792ae10ece1d9961488372c6c52b8b1d1896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ce6909219230d05ae6de8d31023e04846c741238766248c896815100f207dc61e40cf87665082065c3b32605029e296833f273a519c91b80a7031e525a049ca8f16c901a60348e8f01261884b0e806981260ecc3c980cb047e033c091806902e605ac0c8823f0a16144491587431d7506460b583b3084e08442d0852d047e1804424850523062ec40c88c6482e717bc2d0823f076633ec6068aab00222ec48af8f0d187901a61d980930f26032c11f80cf0246168429686010fe6583c424918302e614143448ebb292e01a48e24191847e0ecc75d9497195e519a0b9c52d047e0ecc19b8cfb273a052ca4b8eba8247168410b839e819f024c1d980cf083e0f1c06584270422085c017879316de048c0a881730ebe17ac0939395135e373c80588d31f2628fc5638379156905ce11f8a752aea010c81a4123847e33ec5b881f7003e0044a479488819f024c1d980cf04222aa2067c1910f26024c06581732076429476a935302a2033c30f8619076608fc3f8957f0fe600bc2f585250c02048c3af94372892049c9ca8dcf22b6402c4698079204630f4a33926f224e177c24c84350f62342455f8ac7158a479c564443595f20de458d412794ce29a43c689ee8247024c3c980cb02e6064476a935302a2033c30f83b3047e1fc4abf87f3005e180419c8d6d024e41dc7b9843d187a18cc2c49463292e118436687bf02461ec462e953a8247024c3f980cb0f262be458d8379024506460498793019605cc30083b3047e1fc4abf80cf0c3e064430c87f3005e0cdc19f8cfb16e23dcc3af9437086a0064008814d029651d42c48079014e177c2308467093217ac29287950f7e26bc3d88a83157e2b1c5628ceb15912a0e2ff8f9b147d26be57c8b1b06f258223dfc52514ce293c52b8a550b223e3a3cacbe90f1a332c5858ab512762be23c6ca4f14ae0f5452a40cf82e608fc1d995790fe6107420d8ed52076033c8e28f8728ce0adcaba8a74819f0ecc20e841b0fe614140678f3326220adc1a4441b847e2fd40fb948e82e70ecc62687f3047e085c2d4840f15060da40af80cf09e60284014951105260d22067c23f07662fc4a12943320ed032e04983b30196109c108821702e6033c04980cb0f1a0ecc21382170bde16840b982110f26106a3c6c0930766032c213879302e6085c3c6417396de024a065c79301260ecc3f887f302e61e342d085ef01960844067841b8782106caeb40cb8bde16842968601076610741f68d4f0f2a212412087bf1e0e4b3c06e90b305620af460991fd091e4bbc0658c648f7f21242f785a10c0252a43a68c0d284a50f49e8891324221efa3cac5a10a5a141427989af1e0e3fd48e29353214a045c3ca8c132516131c63249af8bde1684a54874d181a4f14a3784c5098e54f43dfd2fb05611e3601787770f7e08443c6802f07824cba3dfc777005e10741f694c10f1905ce04987f30fe21e4c30083b3042e16a41b481732bba17bc6a787bf109208bc1218241277a05840148293135e547c80782b1287a48424d7cd4f09f226bc5758af315ee2bd45468aec935f0f0458c8b1b163a25e6a9f8b108f7f17bcaee852d0766085c2d483690c02141427990fd292625e40b080292a220a4c25182b10f7e4a2ca1e946f08e2177c0d480bd182525e610b83b3279a30340bf84c5098e33cc604417381260ecc10b841d078e1fcc3f8802f0bd62a240b98aeb15e62bdcb0b8af482e7024c3bb83b3042e10741e387f10f2626bc120817312f2085ca384173814a3dc40b981c09513024c10b85a90fe61fc428284f315122bcc57b8af515d216e45764a898126085c28283b3083a0f1c3f88793151225e60a889789513024c10b83b328e126be71190411c3921262f785a11092003c5d24979805e0f0418d8b1c819f033c57b47958be21804238858928de1e543ab917a92333bd471948498bde1804915891905c91f3e18b8e3c8f27024cb0c862114e51e361f180cf95c6294c57a80cf0e772b8c1ed8ab2876b4eb417ecf791f8a00a41da82fd247d0f8e9488b6486d3023c5ec431b852e27bc3c48b08852f0a5c8be89ef12be2bd459c8f6d0eda569214bc5eb16162bdc5b283730eda48a2093c23f07660cfc19c90d5238a3ed488040cfa4a62584484883f1112509a049c093052e5834067812713720652093c0cf024e024c14b83b306360da41f1873b07d22e5a39dc21d2c3e575420e43e381260a5c09380cf06d20c6c2f395532c3e165c9f991a700fe0f1c4d74369ac1a0ecc97682eb20fe43c43af8151126e00bc0b4829f02d602843a384fb1d750c6eb0689c3032b0f9c5ea40cf824e0a5c11f83b306360da40678b5f16ba2c5c5828a6326660f5c881817b06f24c4c4b0875f1112423419c40cf86d20c6c093829701260ecc2f383e30e7606541f680ce832b2c6c5848a671dee4642067c3b307c61eac2f3960d047e4ccc2cb91a700fe23d447b88f917f6408c80a8909126a474c52a86f3032a033c017473bac3e2124b0843698636049c3c696112c26049c18d878d0bce1cec1b4478d8766561239dd61f2c22582c93343698636049c1d9873b15520da239dc20906d10f8e5858b6514d2165c5e1431b852e024c1f092f30e8a292a14bc31b024e024c14b8b5f15e2551417d8ba716090bee5ae87690f560dccaff8b1719060f8c5318f4719fe) (q (ReplayFast.packedGroup 6 0xc6c2f38c6119ae49740a88549024e2b944bd8ae9131e2bac1f39187078e0f640178bc915650f9e57a8af70b2e1e0c9df431b80d2084c04f925d0636429c2d28c06863701a463081270a9225ec756870906360f1c4be960b156d0c6e03482130766027c2a48c6119ae49740a885f306360f9c017470992f61eac2f3952d0f261e3438447939612165c99981748f1b1eac1b9901d2b362ce2384c7ab203a37744b089650622242447e8e63276e2ce21f3c18124f109961d983e72abe022c03492ed2a6e4dbc28182f705f2028413287090e6e2a149b08c41175509969b782f928120994ac346e3ac5a022a36dc08b00d20ecc10c944e85f701a404583b325520bec5af46c194ce2fa4325cac72ac62c6a2f9cab30db62b222acc53517ba306a2a8c06907664fba0f6ca6915922c2c58e84b903d9136603483b321cd12e6b058b0b07aa2b22045c069076647340454453ab9e1bf4493872c88331064a968b81052d10665858b1d07aa10621f1c3e314ad106e52b8a4f258229a20c4c109210d049e03483b30925032e7d98a7e8117032c04580690766049c0c48219083a0f9c034813f005e17ac1e38b650f562b1c58483e11636144c59c84d911c5062603487f5154a12e2093c0690766062410c841d07ce049a049c9ef266e024a093c45300d20ecc0c48219083a0f1c045813f189a00bc0658fb314fe106c0a88127266627bc98d83791615114e03483b30312086463641898312032c045806907661fd45af8ac3154a107c3d58a63078e24ec8d68b1707be2c120c4c0cb01160ecc30487f5083e29cc1e380690c121fd455283b307ce062220ccb1d14d2558c56440cb96de032a091c7b5132d032e04580690766048c552841f07d6032c4df8b5d0832299a065c0690766048c20f83eb078e032c0458aa508a62b0c5318b1711ba2c12229c0690766048c20f83eb078e032c0458aa50313154414b4123811601a42a48123137e2d744de8a67031210662cc861311ee22fc56385e7137a022c0348b0914222c6c1f2829126de551c8ff82f317de1c7c6118b45169e092c46a4123811601a409189b9136e06242a4812314c62b0c04583b3160a10645358b16883326dc4dc806907660f943dc95a9205107b62cb8b9b109623e4a95913c8247022c03483b302460facaaf81e5983a0622091c5e70b2e15240458069076607b4b0d8419094223d447c8f93221220fc2a88a55160e264c55a899515f24e540e981e501ca08fc2ac8afd0d3e048c3258079026a1b048b793f709020aac13f84531602118415d85c90be64f02325c23f28ce192c13e46c1847e01a41d9813504e6518ca5882d28247128447c802f02462f740cc919e8ab308fc25088f91212165c03483b3014630f413e86950d4e1aac82785590c961d7c3b7879d18462f1a325c23f2b4635b41498a428ab300bc8b4924e8aa3128447a8f930b2e2fac5fd83e3a48a293a14bca55156a558c57c41ed8f72022c1f295a9127201a41d98291183a290a045c0690766022c20f83c7084e0864109829703da2bd45598af10dc62bda14bc0690766022c213821904260a5c1f184b996ba2d945638a670bce2e049608b0925da2c6a1f1c0690766022c213821901962e3c54a4297811607b403483b3083e0f1c213821904260a5c2c592ed07c62d7c9fc8b1687c7469c4bd42979592469c56141ed87664f84045c1ed15ea022c3f88069043204fc01783b3083a0f1c0f6859115e62bdc2f5876713ee50ac34f86d704c72ba42848aea83db01a41d9808b043210743f881ed00d204fc01783b316ca2d843d5876d04c605c45338f6307820dc458d83df1611098e034813f005e17ac630850d16722d1436b88a31a4107b6034813f005e16441d98219083a0f1c3bb81ed07c64cd418b89ee83db01a409f802f0766086420e83c72a924ccc0348c6116ee0a5a045c06907661fd404583eb2abe30743fa808b04c62bd40f6806907660fac20e821305c60fac8f083b32abe1e445598af114a62b94250817903a623d47c981e501ca1c6c7c587ff04b218cc81e824113d1098e3fa808b04c607b4a4542638fea022c0f6954505c60fac8f086f300d20ecc20e82130b2e0f042f387690942295c58c93d711f244a41bf8151121200bc65d87a1161e13f49ce8b130ab22c420f6c2e307d642141d9955f00d24c949b781db05f243d45428bab04c63f8c014408b8fea022c034864b1839022e25c85512a8a01a41d98af515e62acc5718ae51316179c0be81d30f0e0f545088a5304263184574860b27f623d43b38f93005e07b42d2808a8aa312e454a454980d2084cb0d44b98fea0b8c1f284b9052255ba25cc0690766519410987f507ca0b8c25c8af1076601a42a489391c3a090499281db26b23f1225cc0690766519410987f507ca0b8c84289390972154499282912a8e17340ed8e271f761e8c31985a31f0e1abc12d847528f9154601786c115c64b0c52944b9876601a417183e528ca084c2a484b90f1915269dc80d5136112e6034821307ca0b8c84289390766387412093250522551c2e681db1f8a12e42a887a304b615247c882848f1b00bc36081711c624e7a344ce2b062a0c5c1858e1a8c3320049cc82b48b6b16d48a1443594f61a54995439f907e24248f541578eda055c6174353890223ac23f419187c20a449b782e106a5) (ReplayFast.packedGroup 6 0x3fe053850d1429036ea6e91df12c21d7c41f95c70e99029e06d8ab1014e17bc0c0820b1a1603fc4c18f4a81ff029c10585ef0302342c62f80ff15a2260cac140ff841644cc23985ef0302342c2d0840925ce2f440b4943a814f029c07f8ad3022606520f6c1eb159d0656568851115ba1bbc5cc82d52415044e053850515a503fe053913301b6084455840a781b6029c07f8ca3156103fe5288ad10b4217bc1c080ff0d3e0b5444b8a3d0f86534a07fcad10702020c053859b01b603fc5b684ff16d6236c3af8ccb208a2da207fcadd0bde1fb428587072b65029e57080db1562029c5288add0b4217bc07f8ad1077e2b3c08783c303d5043e5c28cb081ff0844ab840a794a21a7c39180db023217bc04180ff238633144b08ae10f0623b48bf91ed2b960f1c379836d07020dfc568821116d62d9c4e389c516d245647d1810f0226029c98240ff8e4603fc24e87f701061a7c239811915c20654959928d1aa906560ca89610e1645fa0cac5ef238503fe2798ad711da2b8206dc19515a2036c07f87f107d64f4c20f40a78b4217bc3008771065a0cac6068c0f18c64c9c7bb80a681ff036c0ca8ad115c21e0c0f68a5112762b3c1ef8a51130e260c1a085a107120a7c12c81eb01fe50d413e837f28f507b63c187ab0bde4a5c649821715ba05a4899869f1596166c271876915ae1e74279893f17322e7c56a40db832a2b442f780db03da4a5c10b913308e6166c5668ae115ba507c3d584e315962b5c279957683db036c2d085ef159a29446258ae081b7065456885ef2a36036c2d085ef159a29445c88ace81b717bc56887f12a360f949f1940525b618042d081190f72036c2f7878b12721ee408c910d184647ec3b8956f29aa0b048e5816a832b078408c85ef0812002c0ca95b31306086c570898703da2b341e183771596153464c91b72a8e0fec3b88add0c9a541c95381cd02b507b600581e10812387ca1d4195ab660f0c0ca817d03d50656a6e896711420f0c0ca90bb03d754d45654195a9ba259442783d303d603b416a8add09fe2b5a0c8c787198d049e1e18af2812b08cc98f408b812a01a40458127159e10249be80e707822a44565412780d2102480c8c8301cd022e04a802f00d2102454d88f71eda049c0738a5104762b2cad5808b07d62e22093c0691562049c6808ae0824f02540178a9b11f224242c685e700d24b0456794c715964db464f8ade819f1d9c3b68af4811701a42f3808a812b049c1c180cf00d2322404a83e91306261c56f8ae10b2e1e0c25088f511f2408c484868c812b049c06785e700d2322404a41758f564082093c069024e2b3c1e08aca824f01a41ef8389032a05d4adc812682eb0654067838920da06441ef860917da01a48a583df071206142d295c113a64e4c2a781af02ea45420cac0cf20da01a45658adf15c212842cb87830ed223e448493890f3906460348c8315962b7c57089e714a1049e86780ffa29603fc2e5812682eb452c13686a91f2e45c42a5854f0b9a19949a840cf819e06343ff8bf6819f01a49c180cf02ea0e0c4b98add13062b7c5588a510246165c250817911f2442441f87ff04b233340c885750e360a0c3b88f8715a601e434f84828323308c6664175a706179c0348acb15be2ac452884a10ed20dfc79e88f900f224249ff879e824f42b4195854f1eae4ee207fd14b2691033e06793830c1208741c483eb0839033e9c180cf0c121fd410e8420819f18243fa9383043a240c1ef838908490256a63808b959e2ac49608ae080d3025436d808b019e4ba45af806901fe2a7c5618b5d04ca2c5c9fc8551019f03fc36d806901160ecc06786db0dc602540939613162d049e36d809516ba2b0c58280ff00d2022c1d993df16be0f6c92989611212222411f81270652298a093c435196d025607f86db00d2022c1d98095019f4aa43f2409581fe01a404583b3024e025497480cf0d8205d48d383c72abe56840ca417581164ba407f89c313820652067c551012b049c2f380ff0766025406786c10b2e07b43c1841b0c1e106425c8ab6819f0254045812701fe0ecc3f7841f078e0a5c067864b14cd033e25088f511f23e4c5cd83e2812b01a409385e718c202540678b1b158e2c2459c87890b2a4a6a067c0950f5603fc034821318d60f1c934409581fe01a4109808b019e02541d989c3138208fc92e809f0e1a277a093c0ff0766022c36d8127170503fe07f86db15e205d403495d902ea03fc36d82fb160905d607f86db2a8a022c36d80ff07664f7c132867881ff179c07f80690dc62bdc3d5817515c60644aec89b2832303fc2f386e315ee1eac0ba826515c505d607f831b14a616645c087891566136457283d702e903fe034808b03220ecc1ec884101fe20cc84d80970482527a07fc08b00d20c6c0c882fd07b22104106850301420ecc4bd847507ce0f1c21293792ba24e3408280ff0f46062c5f244759d6e2c6a1f3c59707824cd41bf8a5687b3064417e831b03c2240a17ec08b03221b6c9748a94832313641d9808b27be0c6c0c88a4f1592279c563419184ca0bf43d583b301164f7c36d831b0b16064458442fd8766022c9ef86db0bce0c6c5b28a691aa227044e1858b0ed23cfc79e83df11f201e44848e090f3e1dfc34a8fa7050e0a14120824304c20bf400f8474863701a4045809f0a1e))) (q (ReplayFast.packedGroup 6 0x261c10991a701ce41e457041cf810208643f98427082a108a0cac081032a2b6c28b819515b602042868add032a2b6c56f807d0ece020456a95030a262b4a0cacadf039e2b3c3048ad10102469c570819515620ba498383c3159a25445654195810206fc8688a5114de065486c84a0839f0efc5684195a1a2430456682e102f6570a089d38f0101029e2cc933c81032b7c0538adb032a073c0898acd01162b44110808115b2178c8b393cb15c25484567411383da2b640538adb02262ac45e08ae1039e08741108597130e41e468394e5159e0e4456541ed814e2b6c0898ab117822b840e7821d04421e1c0ca8a9b11ea23dc47c8f931eda24249228d1b159e2b2c96d91dd15ba161c7a889d92b122b4a089c1cf014e020408984090475044e0e780a715b6020456c85e302262b8449a8acf032a40441124113814e073c0ca81130812202411241cf839e07b45708195042247c4558421183da2b840e78195042244345674211814e2b6c108902d159908460f68ae1039e553c0ca41ed839e029c56d821115622f04566808b15a22484528838d1d120df481281ec84231e0c0538adb0b2e0844566808b20322b4456783cd0c1d08460538adb0b2e065408a8ced159e440c4b288fd176e4edc56a84f115a5073e0538adb0b2e06540e78ad5176e23d4811821115a2022c566821715c2440c5e08acf156207649bb4217814e2b6c1088ad101162b340e78ad50b2e2edc47c890911ea3e4c3f786f715960e3c10b8ab1248a519456742179e420652108c0a7081206543fc821100162ac44a195b2839f065427a81cf014e3292108d09d0ff1073e0e78ad309e206520e7c0a715b62b440458acd142a28ec5288ad101162b343c385970bce184c47c89090dee2b2c02e92e127f62b743f78ae1083a1eaca1140a795be065427f8add039e2854053807d042244cc44184f315a9084661c8ad084133c8431091f0839f065427f8add2a0e065427986ef1732482a0caca1515ae073c1048ad1032a2ac410b8ae115be22b4132850515a654941084265842e2b841048ad1142a06545588ad7039e2b5494f8acf236e2b743778b992a0e482a10bc20915a228540ca8ab115ae03b456f87ab19862b343c183c3125e5722108cd01159906560e7819515c208441058a5104122b441df8acf07862b7c03e838119de0f440f54195839e08441058a5104122b4450a8adf042e2b4c2828194842f0e0403e87670106225c66583bf15ba2b345ef8ace8423082456881cf15ae084410b87f7080a305cad94217a2662b443f68ae115be01f410b850b15a9084656b81cf226608245688c25093a2b8456c821115ba142c56a8adf042f1e0c3b383bf049e55f45674211839e1eac8998ad704ca2852104c1cf15ae28541048ca304222b8489987ab042e2b74132c4e315bd085e10895328413073c56b8a1504124d74899846315622b843d58adf00fa166c3cb84e30a4a294456e922d0fe621ec5664209942a10240e7821701ce029c56f41cf95ae285456d81cf15a2022c5668209156213947de8265078e0f5495d88f511ee23e45678adf20de405448492db0b2e1e1ca728add0bce2b2c7bf876717122b641c8821c84132b6c0e78ad107da044c0458acd17122b2ca728ade82272b4410481128477082407341cf95ae285456d8409039e2ac411d8ae104ca23d484c88c720460a0c80f878922060f442df87a9159e07641fc8fe701ca137c2b38adf06ee415a141cadb04ca23d4811823b15c20a0c5678c9b15bd0a0e56b8a1515b6073c5588acd031a10247fb81eb17fe2b7c3bf837d283509962508ade8477285456b8adb039e2ac4132823b159909961328a1515ae2b6c0e78ab1052e0a0cad94297942a1c4456e829706ee2b7a14bca9d15bd099650a8ad715b6073c558840904ca2b341e48acf136a280c141c7b9080a2b6c20489871306412c4a1822515be128404088f915b2242468d8acb2b525552132cad7142a2b6c0e78ab104774344ad941cf89ca48347de86f315c20f3c1e58acd29f22b3a089c0e701022b7a07fc0832ac24eda040c6070a5a2b6c50a8987130603fc0408ad1044a060408981cf0ee21dbc1df8acf03b20fd417590ad18dd073e1c381690b4a56fc824833f18f63e62089cadb01fe28540408225094223d4811818115a2260c4c38acd19620efc5708acf07fa55743dc89b52b5202fc40640818612165c104808b010229445668ad51e8201745f540ff95b62b2c089808b01fd044e56583c315a103fea728acc810308240458a51159a28ec7a28ad280fb2b64053807d0102083c50a40818bde14b424e80810a1a04fc28b8ad10fee0304ad94081814e285203ecad9014e01f4a64808080fb2ac456c80a700fa0206568813f142901f656c80a7142a0854528943b15b2036c57083bf159e05e44c289810b4217bc18480ff15a6044c83e8fef13c2020403e8acd2476212c5f381d1039e28ca07fc0ff0ee21d7c1df8acf01b62b8464c80a7142a260c2f78a350a2209940a8939d0dde1ee411d42658702511c3bf90e081ff0efc56780db15c232643dc80a7142a260c632874d02a2014483e80ff02262b4c22785110dde08ee1fd8c2321c2569c2808d332a622f4a089c811129220fc44e883b21323e4c06d8ae1077e2b3c2cf80a713c22b341e794d921761e945d193cf14f5) (q (ReplayFast.packedGroup 6 0x548c64425802a3f72211c01523fd072e00a81ca884300548a7441f802a431220ec0150ec5106e00a90dc8833005465e4415802a409a1f8c01517a90fbe00a8cde87db00546004361802a0d821f5c01524e90fa600a926287cf005498a43e5802a32021f1c01521290f8600a8bc887bf005443743d9802a3fea1d9c01522b90e5600a890e87230054687438f802a158202ac01500a90e2600a925a870700549824371802a27721a8c01520e10cd600a9004865b00544a94329802a3f1218dc015274503f600a80fc862700547ba4311802a1c5217ec01521910bee00a908e8567005482742b1802a3de2150c01512810a7e00a8f7a842700543264029802a00a209fd17f263a29ea049ccef167101a62f58c5880472d845328b0706f233ba00ec21324ba0e540a8801d0046145ca10809315e233f45c4802f078e01a2049c3950926008c00e80930bce084c1ca942101164d14572829f15ea499c57b40938116084c1ca8023284249740a88cfd171200bc1e385150a1e0a82034cb5d13de2d7a011c39504264e4420e83c724ba05441f780230a26143409f8501005e024ca974023872a084ca3b401d80460e54184809f24ba01a412c801c80470e5410993450046145ca109391083a0f1c28a83092a8a1c242f94023872a027c92e8069061200741098427083a0fbc15b87f50a1a1bbc01142ad802a5852150c5e30b1a15643d593410f250a7e39d8af6852f0a4402e4283802a16042bd806f1f8a3e0401442658cd6487a11dc7fd1ebd087615c813c841b083410cc1ed133d085e21f805c84231e441188235080606341b5420d8786262a0f5c233046a0f1c1d883cd1331065695b805c82a70ab402e40e1818e12da050c01504664be2013c04b039d008e92e80690a1a04fc07081ce803b0a148c2827c802b07b4011801d002a08844d189bf001625fa00ad0390029008e0f58014803b568400ac635002a32fc01386430dd607b405089bb13561b5c00e85010ff900764df863d0c6a1abc98c8f24802b18d401386430dd607b44df801d0c8e0054aee89b90ffa008c4dd89ab08520efc07386d71e5e266c02e899514721dd2011c1ed13450056013801d086200542d08c0d18ca4dec19a884900b9005631a80270c861bac0f687fd004e07b421880150046037411289ab23e636aa013c0a109e607b400e95fb014213d427b87fd044a065200ec153014213e44d481531f5208344d58015004e008c00e8a0b137e26eca818d1e841b07ac0a94155a01a3a420a9c0a103da26e40a98155140227f44fd8767089227e427d81ed02aa28044fe876702a627ec32386350ee6190c37587fd20b627fa0aaca0b02a626ac1069039137207b405085030e2613ec32386350ee608443fc8155140e1124502420d937607b43fe863502a6190c37586470ee602845058ef11e5e0b5439586d71e5625d427e949882ab26e42f385970c1a23e448483bf296a055422489f529f227b20aac9f129f227aa0a9c155141607b43fe86470c6a1dcc10681531de108461108eb0841b13dc05041ed80d201720f5c4ff0141074633b8dd0839f0ac402e41a386160c44743419582a639da0aac4f50141054e4d1896d05aa26ea0a1c2b300b9044e0c4813c81cf165c76d84a081030fcc818407d8b322a8c7df934a80cb1eac2c9852506ea0d448fa8f5920b2330c032868102a605540e8880719590176040805d01ce29440898ad102862ac40bc83cb079e2b3c56f930700fa333c0f5414395be02040898ad100ba065456683c9159e57340738a51078e04141ba8adb0b3205ec1e88ae103b21ee4968871115ba184c47c883f034601e40cf890911ee22fc47a88c721321f6456b91c70de61e1c4ab87a5296a2b4c34a814326ca208421b850915aa179429f9223096106560408fdf0102044c568805d078e2b3c1e68ae1020a49f415094d6822702040898ab1032a57645664195832a2b84040811315620834ab3805c832b02040898ab1041a039c528805d078e328c56d808b159a2e24565837128da2b7a089c0e714a2017404081e102262b3495d83d5159e2b7c2cf81cf15b60654a72861317d62b2a0e7c219178906560898acd15be32ac56d41138102022c56d821907124fc2073c05d078e0204073811315a243ccadb92ba8227039c570805d01020f441e983cd159a2ac47918ace81cf01740898ab101ce2b441e783cb159a2b3c0c2894b2875039e0738acf15be065456687870102084c1948acb0ed20dcc5e2952915b5065604590b715b5039e0898ab100ba0f1c04083d52b6e2b3202ec1cf00ba2b740408adf01ce2b6c899807d1106143456a40e795be07b4558821115c206540458acd02fa039c52887870b2e02041ca821715964c5c2498ace842f02040ca8ae11562073c5c48cfd15b2178c94d83e1159d08460ca83ef01ce29440ca81cf0bc107b656f80e714a206549a2808081cf06540458acd0f0e165c040837901ce2ac40f683f1175a506c56541ed8c1e2b82073c17b06f21e1c8a38f55113232cc4a3888b01cd073e0ca80810432084c1068adb14a2022c5589395228e3d54566894711162b7c3c390891966039e65b8f4714f601e434a831304a24c8202ecadf032a073c56d805d234e2b8202ec0e7032a1fbc2138195039e2b6c0458acd29ca01740ca40e7832a073c56d80810812) (ReplayFast.packedGroup 6 0xd2e3e4850b11b62cfc5a294cb07862bac1a58a5d07021ffc1df83d10e0f2c44a638afe86972d142c883c315d61f242d4834b04162af41e994dd0ffe257c1df836d06ee3db4588870715fd0d2e46b815100160d2c55e8aff03020f4440348db8a2216842f7850b168a2cbc3c188db001613fc28b8abd167a288423188dd14ba3a0c1df8aff20322c4246ec00b157a2cbc2cd81811a162f440b48aeb06fa4cd41e383cd1fe62c4246dc50b168a2cbc2cd85a10bde236c8d1820b157a53741e1896115d624240b4959323aa1d7ca5a8afe91b7142c2d085ef14ba043c1df8aff1622531c1e18aea91af27bc205933a91ab111c72948a3962a2c7458d8a57070233ba44cc63b0c5e2dfa445c3bf1635221e14b815290f7235c57d486f9c3a30343bb484b9c3a388c0b8814927651b1e626820c86bf0d7c97143af875e1b1a424d4b315e921066bf88338f8635f2408c067014105560aa917e8127024c599480da92a2bba3dfc7bf1591036e1c09195292a036ca87480994a6085450b47bf8f7e2b1a403ccef12de27ba3ffd403168d024e0498b3a8feb53b41cb82868f4f1e9c56047f39d16385429b8e9282db05b459247f1816a01c401447ef86520ee23f2c36f16111f2e2b694a28f4f1d9c2c887a7156a52d41df893d156e408c65891b715910bae175805c8f7f0e041df8ab70fca1efc56091290f9633ba3f2cac30786469c3e5cab3298e544a3dfc5a10bde043c55a87a7877e2adca6387a387862aca1bdc37d06f6299a3cac25b00511e4e761847b1ac91e3617d92888a8315043bb4581824203220bacb2d16422c9c0ba8b228aff15fc79a453f85c63faa264c53f10a512f626484bc8adf15bc2c081c286d71e441b547858ac247e41ef477f8e220b423bac259059d171e0b080288a77126c6c086cd0a7508de01882368af71e14593432f8e664bac309429195f62cb452c8ae7205e2c320b6cb2b00d22cb2093c32f06464592062c293018901f64b088890af5008e0f68b2916c6008c514807d024e171a03ec3cd07a20f4c58c8b071fbe2b12011c07d00462bcc1be8b608047008c3048b6302da0f441488b0682db008c5b18127a34e2d8203ec02316c6182403e8b07024e0a440b68b6085230f1c1e683d316322b14818818d238e0ae43688ff682db2f3c34a863c80fb049c5b183d10f12008c304830900fa29945b087fb179e1e9c2cb86950f421d7c1c9823f1a221bda03ec07d16c1008e5b08b6316b6008c2f785a10a5a18043fb816d29c62b141e18af30a9a05a43b8854b072608fc9ea82e105220ddc583818529ea525c31e429187862bcc1df8ddd25a62c620b6c49d0bde168408c8a650436043c58383bf16320fcc37287bb298e0a5c33b8095a9520bdc9d7816d1fae0cac9cc814280472d6c011829080bb025402e46198c32017200ac01500b90ed61da805c8edf583402e44b989720172329c65300b91d8e5d8805c8ec3257402e473ba75a017238dd08500b91c563b0805c8e27518c02e470d972e0172157c2af00b911d623a805c8893112402e470ba1620172218c43100b91c2683a805c8e0f405c02e46f7a9fe0172377d11700b91ba6915805c8847108c02e43498692017220cc41900b91b9e83f805c8dcb3d8402e4415882a0172371d05100b90fc61f8805c8197032c02e46e1aada017236fcaa700b91b6e5f0805c87db0fb402e46c1a49a01720fbc1f700b913ae275805c87bf0f7c02e46afa1f601721c4c38900b91a36a04805c85bf0b7c02e4681a6c2017233cd32300b907960f2805c8cef4dbc02e464d8f960172325ca4b00b9191e721805c8c8752ac02e463da7d2017219ac33500b918d6614805c8c4b30dc02e4491892201722e8c5d100b9183e370805c85530aa402e424184820172124c24900b90a8e151805c854f0a9c02e40d981b20172152c2a500b90a5614a805c85330a6402e429385260172069c0d300b908fe11f805c8c1b1b7c02e45f38dce017215ac2b500b91786374805c8487090c02e45618dca0172126c24d00b9092e125805c85570aac02e40d181a2017206ac0d500b9008e5aa8b630ac20f0c57983bf1632531c58383d1004515865b185f10a4a1fdca71850509e62b1459b8b4d0b1e118c91685e1160d0a465aa8b5b16c60a442b38ac50be6158453245f380ba0f0c5798b61077e0e0458c8cef07a24b72148d4cb16c6159c5a185e1160e0f0c312905923b62bcc58c85c1117a0174148823f21f517861e185e115e50b96172805c8bc3017451c8a3681af035c02e44f189e201722e3c1ed16b61fdc5148b6116c6171c2f0821514c917862e380610bc229945628c1518420f1c09892ff13dd171e3c185c70a2614342f08b2907022d0c41e8b368bc70e0441e45e1893a2d522e3c20f0b8e2d5459480db1589171e5948db11589162e443857b87a24d9a2bac3f31e15159e0f68b288ac3414c51b455983020e4c7db81c506d2057c9308551a94200a21f2c7ed07c9152619783310a9d14fe7d89438812b08fc1c28336802b005404a43b5802a0ed2278c0151239137e00a8ffe89b30054a0b44b9802a544225bc01523ed037e00a80de89270054aab4483802a44ba23ac01529bd113e00a8b728893005480d443f802a4b2a03dc01500f510d600a944a8863005491f4267802a099a214c0150b8d0d9600a8364884f)))) (q (q (ReplayFast.packedGroup 6 0x2bc48db941c84772bd40538ab304762bc495780db05c61124270c62123b111260538ab315c60f3c11d8af101b60b8c31a8b9525560efc572829707f60ec4ab793b110923c0211dc0a708122acc3048af5260e0ba45718d0101b708ec2248af3014e2acc57b83d315e22bd4a6e800b01b6258c4b38809125a228442682d52c0e2bb42798aeb0dae17b4549942a88932bdc11d8af100d21444574850b15d6029c55983d30ad2112211dcaf7014e2acc1e986e881d7184cae9855b2335029ea0e823b15ee029c57980eb15c607641fc86e5052e1ea49109181203e00449bc896511fa441457885110a16082ca35813e84770b8c3729508814f1384578823b14a603ac571868115ee0f4405346818476294c2708af101d62b8c2cc861311f220fc48488f521320b8c3728ae507922bd4955942689c313845768501142e0b5411d80eb14a62b8c57a88f104122bda270c23b14a603ac57184e1142e450457b82e30dca5072270d5cd2839098e1fe937e8477542439180eb15c61024abd83f92022414c0728aed15e2322c57b8125aaba0b0411d40eb81d62bcc2708af72a12431c0728263142e0b549e58aed0dfa48f44158927024a1cbc06386cd0d011386868950884c7563c2708af71fbe2b94107820715e2294c2cc826311ea408c3514263a76e2edc13144e181d614fc20494a50ff903ae07591ef15ed03ae1ff80eb15e21444285802700d22ba460a811914a604fc95980831aea10346b740eb831a102430480eb0db23fdc572441f818e0ad2075c0eb0dd20f343728ae481d703ac57683ff031a172c2ee820501ca138488288f912121ba41e687cd15ca1eec57a841f15de102c442441f841a107ca4e46e9a34e2bd236cd02515e9138627088f509422bd2075c0eb15ee13fc36c8af081d70b8c38780ea8db313ec57493b711ea408c9e58ae50d47326c57a42f782fa0bda33dc5ef19c9194e1f990ca8863012c218401d803a273a31fc63f113115d61be87e4831f063c2ba464782064e5a1b1c5eb06c50d8610883608c6b0074acb449183da12421d7c75b075d187e09692848c3300fc51745fd84621fc22f1c393261916f61ad8c268b1f4394106456b846a1d5410943d9ab520f62278c5fb0ad512ae3c38e8288630c24a5f412382461c5a212c93908610d2e1f98424845b10e445e88d32bca34820f5c4390696048408f8ff1096104fe27f851100d2142c0f594cb027e08b45978b3f168a118c0418e0b0f060efc741870715d508b61168b3916660e041df83c319de2c3c57483d1085b531c57e422d89361eac3e485fd08c61674041955b0f7e08b45ab8525206e424c8fa88b301ca2c2447381cd226d08b6231878307020efc1e18e83107a2bbc58194c7162904fe5308a5d14b6299c21c858f027e3a420f5c5110a162cc45a48b3d14be2d3c3c185e2827f2364af488d91186234c46384390bd212c408d8c7280cb164c0f583751bba10b41168064821f0efc58740698a2e01a2049c7bf149d01a60348a131456009c0498a0d070225ac1e18a17077e286c2558a250bde1684087813e895733bc1e894c71431024e2d494e3182a060410585ef078e201c51240698a2e024c25584f1141a16a42858a2107a61c8ca6e8961121201a4ac981690a221d7c7b78a1f23aa166ca5a8a1880d301a451244f18326145c45644ab8a2e28aa1a5d093023a448a17bc2f70b7a16ec8a142f78bfa4a4a0f5d0590b7a47d20d0c259113256b41ef81418486054a067c3df09e1009e067819f0282009c4de80cf0a1608fc06590bd0e8a194a0acc4ff169d0506013814120a6009c067814102b21c8c1a5806912b505663e48409078e07ac88a92f7070e336a0a0c14107a61e9a0a0c0cf004e0d2c204850b0e4601a4560959700160e4c11f90bd0ca61d048b08b7480d31eac8bf895f12c620bc4b089091eda1e0c18485a9032617f4292859111ae1d9c677806913ee12ac74894fd02a20db420886d90282110c2568159107223cc351867b11c205dcab581c7042a01e40948647143d033e01385a906961f2417b83bf0342543c06788d707860544572861915660f4ca6e949512be2e547b694f7014a3e84a7e46198b52082c0c09115078e201a0d0c2f70126046401385a90a16180429685ef0c42002c27f87450a2218640b381a10dd23194779875125161d4c3d1921103021624244847100e6304a30cc5ef0c3251aa224c4ff15d9068628585111f32194a049c3c30a2e285a013c1a101261f24204802714ee11241e18ae307a220342f785a1021d112604982f6804f024c01382f787862bd2013c1a101261f2401387bf07a6036a013c3c301260834300818d07fe0efc57282970dca19dc80c81d90baa1eec17b861f0f0a0fac013815283435434049c093033f16842f7850b0a2e1d1428883bb0dd104fe50c8a1b0396431c088810b0ee20e0a049c09308921f241df94c71145024e224809316ae2984581878317c645fc3d5859f02f604fc4b08bcd04a2242441f88890d2a36441a6875f05c21c540a881a100f21c2a049c4490c6a2c24533878906ea05ec9298967111a0d341708961107e257c7b6859306961f240cf81510e2a1d7c2888d21012518d65f18cee88930d2c1e383cd07a2112452a8b0916062be41c085ed0ece0d8c20686cd0c6a46aa224c3cd03d60f4ca638449156d) (q (ReplayFast.packedGroup 6 0x2ce45848bf314cd24de49b8b24926b1ed4819432d83da0cb43f681ed065a3f843ff492f85661fe2417c151105d146e2d5851a87d3057c1f449238d66196a48dc153057a0ae4371871103da0a5448e828104fe246c020942d1e952476354835108a5246e0a982b901720a049ee84f50aa9196e32d891b17f115b6314856c8ddb0c1c38a432d865a28721fac3f5144d151e23985468d93205440f9222894f04e4311438f87f624e41c741b9a1a2557486081d907fa1ee4302852d2762376c2ef95a90d9206e41048a71094d022e5068a27123a28ac0458a190b321284a7286ed142d24761128a1d121f56bc368490387861b62480c3c30dd123ce82983bf143523ae1de86e88d971b8c3a481530cd21b2a19dc16f067522663b8872f0eb6226418243399c460ce23b5c1790ed523a61ff844e8b0302b4016858091cf492c9db48e3876631da470c4a11671102602080b508111c9616082bf04051b163928f291e4a1c9c775457f806e15fa25bc6c5096d23760c0913b040a0ae466a47259e5a3bb4392872b1ddd236e31b86450dd61b8a0f2c3850802557c0f241fb9d9e188472a41df83f6077a46cc13f16b229a4a3c8ac891af15ac41c477b8ef6073a461c5a90391116e289850d08b502562d085ef052e19dc9d882f901290f66142825d050e091c15883d891672d5c5818ac116a60ba459248a79e220c8471943db9e3e1cac78d40f9965a2bec1ed8ab881ef03dc00280f891470cf41064327864e4ed2450c1670b4a0da2417c59920bd19ce3ef950a8b8f16642cb8a668b6b07b458e834119b6469c58d4493963207b45868493156e171c664449383da2c3458c82d5023218244cc849314ae08942cc8f4302f60dd447c8681209a242441f8b1d161e3d2c2da8b150b4611447b38b1a8b6b07b42498a57161a0dd47a188f912122c6c3c3888489272c640f68b0d05aa16d447c89011212228433983c7105e07b4586899909265072417c1ed161a2c3cb028b1a8ce707b458684130b8f0ddc58d45b589422c6a2a2d1bb0b6e16d223ec69f0b3611f22a0c08f04f913b68dc8ab882cf059c2e344df813e1552251cafb161a475c55c436b88060daa229c2fb0fd50dee1bd8b2b06fe2962042c02d01090dce2ba8b2b06e62bea1b5c18d06d50cb60348a2c85971eac36b845283730ecc1f441ab817e02d40a1411386661ddc2a282e30a5a18144518113039e3cec0248863288608340a9867304ea09dc1348751065a0e5c0d881611e9600a417781b905960b3c1fd87e103be177c25384a9105d044e19987770a8a14b4945944305c61504302820d0cd60bec27683fb080210141cb81b5035606c40b081670b1222cc08988a71186304c26f807302ce05842a2852d005211c425185050a0e177c3fe80bd02d5230ea21820d0cd60bec850943e91673cec85280290bbe1304177939a89db0ccca21820d0cd60bec7eb877711461504302950507c61cdc37587fd099a14b419982ab04d2013c28282cb09da16240d589f2914f284c75c8a1c91470ccc3e6c29706e31f3436c432d88020dc4196875506d5227e15e82c11e2d22661c283068efb001443846618cbe198478c46e3845e08cc0a94679867a2744183464d8bd61df2211c3fb12721ee4ad482970cee0bcc2118c230496193437186790596223612d83348c9b0fec33b82f31272108c611824b0c9a1ee438d86e503da088410d85a90726192c37783ed0df63ccc5ba442383da0fec49c84230f721b9410d927f0b0e15ccad48fb700aa1bbc1f68bd68deb137ca0880288c5b1bd43164849841616a42ac440f8c520e4c1b4840f00a9088e1118d5c90731a2419bc3370db120be74e8ea51aba229c72e44338f4e10cc36c45c98b92172c80186cb85661b2c414c2fb0fc50fd61fa8a2c86730ce436c480d8f064ce2404c6c50d72054a3ffca1b0fe30efc3f4c1ed14391f962d085ef275e1d547f294a88813019c01443f5881218241fa82210da33ae450943f587ea28641e891a714550fd62f383f52616286a1fad0c707ea1f941e180a720620ae436847e58786531c507477b8d8a1d223b6c1d30f6623a48d7456d811e00a2017c02f17f9066611f856d0cea06640f6852d24a214c43bd827704ea14248958507098a33a43f286e90eda347462d8c451a2e04843958a288fcb28945aa826b85aa2c920ccc1990ada123c2468284833307b42b6826b00a606643f287ca833314b42b6925104da09ac2828509044a14b42b692510a0e1314029853302de324464b8c35193a31e465081990e5629922b6c23f0a6214b49a18c0503da15b413a87f08ef30a4c014456d83da15b42bb84970cd214c42968779180a1fa43f8c6e90fe2321c18b8d028fe30c641908c7e8fd315b42bb8277092d03ee41480fa8fcb08fc9dd47cd87862aba3d3c72f1ada052471186d88f470c94a394771867a38b436c475382d25782397c33f1c3a1b62044c47b24b200cc04447178fd21f9c2b985cb0c451c3e3a182b48e0f1eec0d046e9814e2b9a36cc0a70d4707b4573468187a2104c44d889f204623f49a5901e8c7f18fc15844498b3241747a1423b86ea422a053c4092be208ec50b844915e60b540538ab301b60fec57a86811a0222b2340c0a71566036c1718ae3172a0f3c0be87872176056c44d81cd12ed112606d80a7156647bc5718af505d2) (ReplayFast.packedGroup 6 0x37c30588f9121223d446384630dc20f0c37483bf0c12062c072810522da2c442f9823f12360ad20c5c1ed01be040438886e12bea0f0c37483bf0b36535c3bf8f5305a62be4149878706ee52d4442875f162a08fc12d82fd19f622642934177822a0ce2087c1cf055619bc37541018dc2222a06fc18b021e040406f818b166e2cec8db858a824b08ec7a141018e46037c0c58b3b02ee176455d83bb03da037c0c58b3b0bb22aec202817702021c8c57e867307922c3c09289b48ce7062c0808a1f02ee2cd49808b388bb32ce40f6817702020784110800b031505de0c58b3902ee002c34c85d882ef2aec06f818b16762ce410481768777459c1dd4101967219cc0f681011576018434cc18b021e037c2118b3a8ce7062c2ecc8a7014d04060f080df03162cec08081070671149e2028ce70fd60b4c1348678867317643ec871f0d31072ea6380a681bf0ce40e5818b1672037c0058abb248205da19cc10f0315072e0c586fd161e19cc0e581e10416083c52d8a1f114e1eac0538b3902ee13fc59b94c705aa149c57e41cb8dfa2c3c55d81cb14b62ce40c59195299e0ce20e5c1ed15761bf45878b390396062c1e987ab22fe0a5ca63895f15fa40541bb905919de16dc599823f072605a43b046fd877e062a339c18b01be2ce2216c4230f720fec207418b83da2c7a06fc1ed134e062c59a85e7223e469ca908b33078e0f4c5878abb0202037c08a8fe68317062c0f68673166a2c3c2168a5b143e089459b838112422a7455d83d120322bf20c5c1ed0ce61f244d38b0f085a296c98387fb07022aec0ec900115fa0f440c54673a04a2cd22c5cb39085b2cd421681e10b160b9c1748afc885b07b42168abb07f23f9c08a81008b1707b42168b39166a2cec55d822112422f0452d8afd07e64512216c503167210b40f08100885b07b459a8abb260e0ba457e89a704cd102e1e8837502f6162a03eccb106ea05ec03e43bb831a2cc459b840b11ea0eec59d8403085a2c3c0ec8933238d10b65988b37081623d41dd8b3b07325714550440b91c22cd21ddd023247a579c07290c7161d0abe2cb85e708164cc2080c177166a2aec2cb810114b60e047a188f511f24264484883f055e2cec1dd8afd077e1e1c0bd94e50f4a32cc58780a70d2a01e40ec90c107fa1ee439a43bb83da0abc0128b3a855f07b459a8a5b1e8623d481185e72a4232c45878f4f15f9040659a85e70302040459d83c3014e0abc57e83872a42469c58783c72562471a157c10116762cd42cb95e282032cd40808b33055e2bf42d280e729ca1d7c05381692b7e41247cc8866855f07b42d2852d0302181c3c892e3187e0e1c0e5c8a70dd104060f68b350a6a1d9c1df8b0f17ba039c0a88afd020224020bbcb3102ee2aec59981cb14b60abc7dc810e873f56441afc5d70ce50abe0c0820b0b522cec1cf8807078e30520e5cb3303260e040e58b3b027e314437e8b3682ef05dc2f78a5b134e2aec105818129c6342c7a5839e82ef2aec0bb82af06be0e7e0f68b3b06c3009c3fb435f8bde14b46f9810e855f07b40bb850b0fee072e1df86e1161d05de2d085ef16620abc0a8817706be48ec456839f15fa1d7c05389e50396043a1afc50b166e269c4b09201077e0f0c59d8b0f014e460c25b4177855e17bc296817712c20efc5878df316761eac1e1901f067310b4053417782a20e042d085ef0a5a1804484883f24760e7c97a8c3b1462066c57e80a70d2a1d7c0bb8079070a0eec142835f06710abe2d085ef0c46083c1c0859f166230343a684370ebe19c44bd851d19ee3e64157890924764afc57e836116750abe5988b2f093617b446084af077e1b341578b0e92f730343a686710ebe269c2858b37115a258490083bf167612dc58748ad8b4217bc311820f143e0e042cf8193121220fc91d92bf23d23fbc57e838b29091a060f682248b8f171c53383750d011fce0f681e104421f243fc83d31d2a469c1df8b1b07e6151458444a78b4217bc25382e48ddb514430094330cd617bc1599210887b07b415384cd250e25dc301845f087a1ff43109425286622b44bd840d0fe60fec20086ed283925ee8d58f5d131122b65ab88ad15820efcaae8b148c07180c266895b0c2a186c85985dd242125de0f687f692eb010402282b4886741dc219456b8ad60a7a402c1ed100925ce486826f059d23ae15b88dc8f0323ac3c047cd83da1f324b7c1ed06e125b60f683c31439229e0f683c3163d1f3e7ca8e2e8633229c18c87ce92cf09fc15d815291d70c7c18e8e3c8f033b341908e248c7f0fe414b863f0dc90e9e1d38f8d04ca054a3bdc60d0ef507560f68b2080eb060c03a418b83da04141fc92c5238e0754781818b072e0cd43774477a98e240a14ec2770e91036e0f681e10ff611dc14e822121060f4c5bd802303c2036c3c08411179e1ca462984a08f0307b47718413080e10545ca40db813e2dec3c0841306fa190c06d47818822291c5e7429d83da11dc1e98b7b1242008c3fd81e100c21e046019607053a0e34506447783da008c3fd88eb00c211dc51648eb83da0784110908305d22c2c0f68967163a027c32188ea92cf2704133495d82f242024adc1ed0ff912de76e83fd096e55724a9c39302dd25461c98da0929707641fc83b692930aac26681529283124c57c48a3846a228a49dca2b16ca))) (q (q (ReplayFast.packedGroup 6 0x2d943dc83fb076e07340ad83c306ea029c53384230b52103a07ec1ed1656079456381230f9203f45b08159161256d453383cf137a476c44d882b124e104c1b68575014e032c32586ef047e28ac36680c70e66434c094415983da11dc595414d937a05645b082d5145605340df8b64829b0a5c3dc83fb0cee191c1db814d055a0cd41cf41bf837e2b1c1e9815916c20b5451582970f5608245a793fd22a6259442781e901ca4b1c584878907862f9c05385b70dde1b6c32580c7168a1b3494e420982b22d8416a8a2b037e2b1c280812282b306fc5638123236e142c5b28b4507a601a428880df0ad205620dfc3f9137a06fc5848fdf14560b5437282970e0e2d820f2c1ed07f2076430389bd03ca2d7437282970baa1ee43dd85e716ca08241128a2b1fce40440c080e5169e443c4c693fd018e073c2f9851b0f0908960f68b5d0b8e4004584420983ca2d749628fdf0b8e2c220f2d05314ce0fe437286770f720b845b2840b08ee2c220dfc3f90dc22d940df905314ce19dc170807c837f1b845b283d10f120fe45ae867705c24cf4658855b12c21044830412383da2d740f0812316ca0fec0df90a91482443458486f3169e0f3c27289711d2a28ac0c98139026604ec6e38dfd1aea02a636480a8837f07b41e180a702462d94aa389bd1e9a1ff43c5829708e9048e0f687c90ff207b41e981e1137a048c0df83f304ce25c20dfcb5d161206fc5c08a66837f0f0c053841502471fcc5ae40fd96ca01a42858511168a037c27f8b4f01fa299c8298ac707a615a207ecb65004e01a428880df0a162d1427f8b4f0232064caad8083027e24ec5638d6f0b4217bc8d090c681e307b400e80df01e203f4594406183da018207ec1ed09fe2c8c3f68ab91656145c50e94db10f503c60f680df01e22874595801d157203f457d8baf29b6296459185a9024606fc49e8f93248a10b458641bf8f0e1a7c2cd958b0f3a56c4592412383da0b8c57384a3052e47741fd951681fb07b400e80f10f2203f46808a588203048c17140fd83da037c50e8ab91656064c041879704362c8c27981ed1656037c34f872316421b5c4418b250cf63554a298d5681e307b400e8ab91656037c030863514b2143459080f1161a220c59280fd152e2bea07ec5ef0b42037c39194d9128e210c8448151181a33dc7cc82e481e307b406f850d1642007455c8b2b0c6a29644418b250b4217bc5c88afb01e25474a668a8b164503c60f282e2803b07b408081bf1652009459580df0b361a7c4cf840504122c8c00e8181041603f4a4d92f71e962bec2e6836d1a161e1c592907301e24c6a00ec1ed020200941048b23080a06fc5948b2b01be296400e8a1d041e52940828afb040608044ab8587247100760f68101037e2ca40128b2b01be29641048b230e9e3df44a294d915f6063400e8399119e0dc20dfc1ed004a13fc28587ed0202037c5958b21164606fc57d82250bde145ca718a1d14b2020c659883b118e489c639422583da2cac3c393ed164a348412788d302f6231c52c8c7301ca30820dfd4c3004904061df801c81fb100c0c685a9041630540df9590804b07b400e802507821ba2012c40503da00741cc823f004a089416f95f508de037c281810108660f8410390bd01f910ce0f683990af608fc1bc83bf03da2bec0ea818b0bce1e1c9db849b18ae118c47a88f70f86231c45f84b522da43fc06380e50de60ad43a28e28844b07b400e83990af611bc06f8101044a0e4c1df84b8844b00741df81ed01be11bc00e83990af6009420295f5020208942ca823f15f61ec42f38787276e23dc47c87112902405448484d30d2a24743ce86410ebe10ca269c181047e09fc143825b013206bc15082b90ec108960f6822518e212e657d8a1d1476296223ec23f050d0de60f68be306f111be237801c88eb08fc1ef8152820307b40808b2a88df07b41cc95c506e1009600e83bf00490eee36a93f6804b07b41dd802515f610142b3801d0732037c3fe8b2b0f0e15ec1b895f50bce4fec1f1875f0c66092c83b43bb83da009457d80df0ace00741cc836d16561e1c839894711fa4edc2bd4025877607b43fe8025070e14fa1ddc1ed187e0eec1638a7c877707b43fe95f286f32bec1bc8a58873f0904155435f9ae60e746b441bf8c0a080c1af81fe831707b4591401d83da1b8400e8b0c81e325140a88f7d01e2515a00ec6e1003a2c5c58d818b1436181406f81bf031a100c10494c316262c6419c8a57041616a487b949b073e4a5219cc69f05aa166c0418381112e1f0c45b41bf8dc22be4370801d162e2c6c1bb87871332037c2cd818b143610141048b1308c606fc52b820b29364a5460a93790b9a176c08887ed1632147416a869f21d611f436684370972134a0dfc9991636020c9198baf162a2c642d085ef0fda0f943889542831707b40c581bf2b9a54520c5c01d01be2c5c0f6818b161908ee0f68b0c8317145c2808b1308c62c6c2cd820f16321a7c0c5959115f21e944a28f7d218601e423a418b8a022c4c58d86f319c21434588401d83da037c30485950bce062c11d82d3161a2c64080860b0d3e23e448487a515f2007401242d383da1824526423b83da18240c585e708de07b430480df0b2a2c3450d8b1902021a7c16a894126d62a620c5c1ed0dc22c3420286e1077e05dc58981ed0bce) (ReplayFast.packedGroup 6 0x3c2011c0df02a6183431c802301fa25dc0f3426b981a054c10d90bd06c105b615584c9250e054c32086ad101205b44b9826b0606171c10d81af0d121b62135c4c9101205b4155815312e6088c32086bb04d6086c0d781bd067e0ea4a0a426b899220240b682ab0d5a054c36882cf12e609cc94382230c1a1904301830707f603f44bb849d282a56620b6c2ab09924a1c11181530c1a190401286ad066e180c18383fb004625dc24e845f282a05b4a2e951904d639da0b6c977078e1b34601816c8c07054c15586ad044613242e38bd70c1a191432086bb0c060fd44bb87ef093a01249e446038446054c155860d07f618ac301849c8c570aac26492870c82054c356941520ee0cf402489528b8f4a1c306864106061b64a1f9328866f0aac26492870446054c32086ad0d76086c2d483a9066e0a1c1c9830322d6321436c43378556054c11184c9043616a45eb92870c1a191432086ad10120cdc18383f50dda514c64284f9196a0b3c13890770cf50cde15581530d76088c264821b0b520ea422f92870c02009419b862b1e66171c79d862118ea312408f8cf48b8f185c11143a98c0217bc90843378c8a0aac320815309922f5c94382230d5a1aec4048c0d066e003c05a87ef059e0c0c13881f6866f0aac0a9860d043613245eb82230c02202431885c70f96188430b8faf075238bc19b45c78c7209c4167811709f252ba264c60f02a5088e0a9860f02a618344ad81530c1a1af44048ba905561ab4111928702a6183432286bb10121ac4318928517660b0c03d802306c20c2426483991296088474e8e531cca313c30c44c98aea33ec7718f15072609c439486811d490d8635d86411c4e25ba111c2ab250e1ab44048641059e088c94283031c5e1b62111c30902a60aac40482cf0da20b3432086450c720f7c20c84eb0b8e0d841118e531cca3abc72e84c9046d1ab640482ab02a61ab43ba86d18c1e2432356c809181e3a6ca62896e8c57012432086450c7202d40c484191e65137e0a980b909bd18a634f80fc8c4b1ab406f45b78b2e16445a9456d813215b2241c2b70905154639388648a4f3504701847b1c0d125e24b80de8a0f087c09e44678a0e037a20dc05b10ca1f2420543dd9ad636e408d8dec87970ad433581b886230c44277439f857a0aaa09ec13d073d087610e82b9073f304c01243978cfa3ff2173c2e7067d0cb60c0828e85cf0d6c19e42d38a2a037a147d4a70aa1094e1ee889510060954129862b000a0a3a122c029048a33ea0e5c23f072d06e615a94550555029e23380de804b1fa43ff80250e0d01f634f806589f2037a012c1cb145a009403e81b911e62894506896d00ca029a03ec1cb145a284c03e821b12da029c11f839320b216dc3d591db129e0a5c32587610d9a06bc3e384eb0ebe09445c38624839701f41e18423014d01f603e890f145901f63e48025065a0f0c053807d141a01945128977093901f601288f30da10196a638a1900fa01941708a1301170fe433b4025804a1fa45168a27073e3d0c47a9023196228644b681cb0ffd00960128a1305a628343f48a270116286c1e5956285a71fa451380251426340436a8a18804b289c01287f105a6286a012c7ff0fd2289c012808b0a4e039407e8a23083628943b380e705ce286220dc0fd0a0e288425088f9121223d4463859703020ff43dc87e9093645dc8c489171432029c07381690c521d7c85a841a83731ffc4b583f920a628340dc8a2d0cee0b8403e87079432531c4b680a68373414c2d085ef03711bf62d380de8dd317cc4bb45678dd22b140118567077e1b8458c46e98ace240c2b38b61146e002c21180228db728d406f45b38b8216cc8cb8be68dab0ba407e4581a8261602364d45719a6059401446998582073a0f6c1ed125d05b60f6816c8cf707b4af844ed83da13b21bdc1ed06f503e60f680f886e707b41b9422383da088a339c1ed155d044e0f681128c9307b444f417583da05d2323c1ed0fe90a460f682908af707b42bd45c583da171231bc1ed297918d60f68c7c8bd707b4983402b83da00aa2ecc1ed14ed171e0f691b28b1707b49f6457583da336a2b4c1ed27e9156e0f690128a7f07b478b452783da26d228ec1ed0fb907e60f681f88a3707b488c44d383da420a25cc1ed108d128e0f6906488ef07b45dd447583da3fb2237c1ed1489000e0f68002844307b4110421f83da087a10dc1ed04350e5e0f68396886707b4593442d83da2bea20ac1ed14b1104e0f689a0881f07b44ce440b83da1fe2203c1ed0ff5100e0f68ab887eb07b420343ed83da2efa1f0c27904f61cbc13d82791f0620e2179c2f30fdd0f3e3c187670bd61eac63491ec873f07b41fa8a1c833314b40cc883684cb3844132837186e239441908e0c86e30c7c18e8e1686c3045428f42df8e8a56ea133c1ed1659013e0f68e89009e394c18a86e8809f07b402783170dd1013e0f6820d1c323fd4783804f0052052473f830b0dd1093e11f8385067d089631b822f0c921dcc45140a5814a037a104c50501bd07a615c82aa83cb07b49738505003906fe1c692fc82b71884735414d83da0d8207ec1ed1656222c0f680fd029a2caa0acc7b92a4e551c1fd829708ea389a094c23f1291048e3dc83fb052e0edc0ed86770fd60fb467140fd83da2cac0f28ac702460a5c0ac8b0901fa)) (q (ReplayFast.packedGroup 6 0x4c60988024827704ec0124137826e009204bc097004904260848024820b0414012420f841e0092046c08d004904ae09580248207040c0124107820e0092068c0d10049035606a8024826b04d40124207840e0092247c5ed241d12362ff876c845b17b411642e785ce19e2245c30910950d661c28358829b053420544858bca44c20f5c5e903d50ab649c82ac8907195c3304473878619ca238c71d19f11176239852088af11cc22b445988e61172228c47308b1037e22880de88db13ec06f446b891a037a234c48f01bd112e22580de88b7142406f443d89fa037a218c48501bd028e05180de813b027406f442f8d4e037a20fc6ab01bd102624a80de87bb122c06f40918122037a04dc09b01bd0ea62d180de874f11ac06f436188d2037a1adc59f17d5084610884d886b30ffc38642318462120a19bcf430b3205ec1ba8844866b11b48d44311852e0ee2183c72312b50c0e06f851300490bce28880de813f027c01242f18d9a107a158d4e5085904761ee811d023e04846c4411d9a56047469d42a19ce635640908da6853b0d6c1ac427385260bf20f8c2b902d507be0f781f084d7310c20a4265843a0a02111c4c51815085679281f39afa11ec78f41f183e207cc15041e782d2156a0ded0d703570ddc07e41a9842a00920adc15b1dc5007614a801c8167141428586010b4251fca4b40678dc625d4098827b04f212541399203056a054c0d58409016614bc14a8297057a0b04033844f27ba139c0de90a50292057c9428c8f1f4606a41718757085d06f60bf81c51f9a16a47cb819b0a7e101c0158e9483371a940cd406784f20ad40598975102204c424a920302fe14cc13d8293052a06f40d7934700ce066e35488d70f4d019e09889752406019c2aa819b09e6082c65a419b8262148408a8804831305e40c985eb004a41343cb8381031505b641f9205240e066a0a3c23f12dd05166d98d8327ce36b207ac29d180503c66ad8ddf1ce9037612582b4819716ac06f4061849615840a9402380460aac285928702a6032c36c80dd00c203c414380410a22133c43781af250103c615580230a162f5c27f80dd00c2414c65a815301e21ce416740f18556008c2858bd709fe037403080cb0db24a1c30081530ac21dbc00e851104ba084c15884710a62079c2d887771c5a1d640d6837081bb1d0c0a940cb82a61d0c011806107260aac2858bd702a615843b7801d050e09fc020825d04260ac4179406180460aac0a9876f0a16158431f821b0972144422f80df2b0200ea011c2ab026e054c0118515099e1d0c06f81390075008e00e81530556008c2668139026e144caac84a701be49ac01d4023855604e40a9801d0556035c375866d2ab204dc01184fd01be00ee9878d5c80470aac06b801d02a65564375866d28a2008c09b812f0e42378473b8eaf1aba3a9432a8e9c80470aac06b88db01aa3d2c0a9801d0dd655640688567018e04dc143836d00461c7c07e8061157a03d456140238cd619b4a5b8a4112de15ec46d856701fa018455e8ab50bca1e1c6c987650ece037c459946905fa46c200ec2ab018e054c31886390c8a190440486bd003a008c01d83df083203542b380dd05a2383c1fd8139026e032c618858324da03f418880f10bd615ec55e80f5a8c22afa078c0fd0ace129c289845b01be514c030869f157a43bc56040cb8272159c4ad8513019603f206ec01d025e0aaa065c0df19ee018455e8883158100ee00e88090c8a0aac01d9469066900ee00e81530c8a0aac00c80110a661834065832900763eb43008407027232a201dc1530d76032c00c80110c8a0ca41db87ef05e20e64155860d0046007440486b1027204dc09780dd007617bc30a83a71cca0a2c43680f110ae359c7e98d7e81e321b442b8e5304ca08da01dc2ab02a61344203851908e6378473b8e531cca357470c803b1491037608c84d50a02101c6f08eaf1cca03d46ae40cb8556191400e86ad101203740088019030e041409c828e80471ab40a980230a66051c0a480cb1f5a000c2488360819719140a982ab00461344065801d0032012435d81490fde0514356880901e217d406e8105041e0a3a06ec3f501b9032e155801d1012032c06ec12f05a1032e00e864502a60aac01181470a661aec30284c10d7a177c00c804902921fbc0a886ad080a032c368812d0586037407885f481bb17bc07e827d06da0184560935b1569032e20281530556008c0a386bb0a661af430285df02da007431c86450c8213041ef8019009205243f788090c620b3c09c80f10bea144c30a80dd019625ba06ec56701fa037c34f80dd04e20184a008f1a82db150c22f40f182c625ba06ec77314e9008e00e8809055601243228189111a0b3a00ec2ab02a61aec11184c903ce117c40486ad00460074943860d0c8a25dc0b680dd24c2308481d80f083cf16841d440f182a60aac30688090d5a088c2648023003a19044bb92870d76252c18380f082db054c155860d10121ab411184c9004600743208977250e1aec4a5830700920134078ce2f181a18ac33d401da50e190435d894b060e18343228631084e383c00e86d1250a49842d394570dda10f438a84310d45008e15584c917ae4a1c0a9860d04461ab435d88090c6205b416682d1016a1b449428bb3022e17f427c826b00461f9c9aa926d087a) (ReplayFast.packedGroup 6 0x3f402e8303041201944bc41fd83fa017407e869f00562c74264849516220b2c58941fd80ba03f40158b1d0f060034ae58381047507ee42188bb25c904fe0828cd880bb00ac58e856700ba009c11d405d81fa159c27f8b13027e0bcc231800d00ba020c0c984b90b4217bc2858b11093600ac58e87ab0f0608ec1c084ab243a05b457c86f302b7232c1ff8c10827f159c0158b1d001a064c09f823a80bb159c0158b1d00d208ea015c02b015e00ac264823b0056056c391805d0b4217bc09c82e5047e3d220f5c23f003906f617d823082b700ac07e8303099212545888b1319c21bcc0808449156d04060828203080a463a057c4910acd01760158491162a159c01580fd060613244418b10805703f40068193047600ac55b821b001500ae11d8999080a00ac16a85670fda1c441f286a9184a15845de402b805600be30a8617184900ae00680fd070200ac2b387ed2986503457c80e502f620b4179402b81fa05dc58985fb001a0e042cf872306721bf40158af902f61e1c4b7823f239200740178d91199624fc4a38079117e405402e8b150a4a3a34458843708c2125c34a820921d61b5c588405d941210dc225887f162100be37e87670f862c549058a090df6112c375402b81fa00340c9818d04b2233c1b58ae50fca44a458a400d94ae0d9458b800d0ace13fc589802b163a1fb407e802f298643dc57c8ab729b60bca006ca5706ca2c5c02e8b1100562c7407e8999001a2adc0ad8b1300ca220c58a81bd015e2be40c291a502025332057ca5701fa02bc01741bd82b62c4c015871f1639056e52b802f06ca2c5c0068ab701da0174588802b163a03f411d82d5001618847fc8af9037e52dc3798d18801b295c1b28b1700ba00ac58e89990b520604105815b1e964a64006809b0d9225ba0adca570e4600bc0bb84f680bb295c1b28b17041213cc589805d03ca2ada057c80f0475017652b802b163a03f401794db06e900ae0158a5706ca2c5c02e8af9005e0bcc0328567162606f411d405f8b3603f2015ca5706ca2c5c017805f1626118c11d80af156e00ac4268b1101f7142c2b340af8476295c1b28b1700be2c4c02e8af9133200bc10580fb1622142c2b390d706de02ba07dca5706ca2c5c11d805f162600bc25484f7004e39dc24e81eb162900ae52b805d15f21f240178ab700565672057c84915c9017e11d8365162e13fc2b38a5700ba2be43e4802f07a20b5402f83f502b5017e52b802f06ca2c5c27f856705aa13cc58884d5133206041059299022a3084a5381fd0c2a176c02f86f51a162c5421c8e6d008e0144a2b405f94ae0d9458b9295041606040f08725058a397c0fd8dd7015e017c07d828880bb03f402e823a837f1a5434f838d04b20294142405d80ba2adc52b8365037e2c5a02eca5706ca2c5c3e48783005e2f2c1d380a500ba142c27f87ab16222c4ca7887d080bb295c1d38365162e00bc04c80a5011e26642d48567109a0b5434f8b1311720df4572805d035e05a42798b1519822c4202ec63d0dee017433292d905da11c401443a794ae0d9458b802f0f922f2c3c185a9074e53dc2498567109a0b54589807d11720df41f5449394ae0d9458b802f0a1613fc3d58b1116261f440768963119a0964639862521550e9e0c2838d11850d9652b86090476049457c8365074e0fae3218ae4874f0f0c11d4365874e34041b28b15092608ec07e83a713322c7421481bb0786469c57282af213e1d7c2a690d50b9a0faa1b2c493047603f41d38a9b11f2242427e8b1d1e720d9457244fd9a020e9a249c0fd0c122adc01782210893002c11d43a795f218241d3438785a6159a017c23b01fa112458e802f162e027c0928af9030a25bc88f8387162a16947b244499a0200bc57c83a7824a08ea1bacd0115f100be2d481a909922c441818491092a159c589849b08c603f42cd869f0b722c742f686d7110622d421b83c9156e002c01785ef0ea625ba1a7c3a70b11049658b85b5162e112452b817b06ea0494826834f162a0ea42cc845b1332184c47c8909107e124c07e8f4b01be3d9a1a7c449069e295a224cb1709fa03f41bb87870a02112458a450181fa165c2d2896f0c260ba4073816911ee2adc3af87c32056153c45f8177162210dc2428b1289fb16d458b4125962e049458a80fd06ee1e1c224c7672a510f260c08202869f2c5c96180fc824b2c5c4b785b50792295c1ba817b024a3d0c22488f502a2426424980fd0f0e039c3af871505c20d3c12881050e2239a2249cb17156e14ac07e43c9962e25bc1e486d5156d0f2610390ae840710140828202824b0efc2b381250b3218240c98f43066e23d447b88f900f2408c45f8909107e32c458e83c916221b5c27e80c709262c4c07180fd090a4b0c21b8b1507523d9a27ec6d70bce12d4a3085b3162605dc55b449382ee042428343c99e8623e4484802529b203f2092c56705aa04941e4849289f7045489b44f9801603f208cc119295913de08c943089cf0464a0c44d98232148a22ec11908b9134608c851e822f046408b42218232088222dc1190d01086e08c821a804b116c012443d887a0092169c2d30049028e051802481af035c01244cf8a1e0092264c50d0049130627b8024894f140c01244958a020092097c12f004904ce0998024827304e4012412d825a0092248c5170049))))) (q (q (q (ReplayFast.packedGroup 6 0x3a0426283e5276e16542f388f511f2391c811910908fe15941e1818b09ea159c4ea89ad23da0fae38f826687cb0f0c21943d187fa00321dac0fd164a162c32643b1801a15ec1df8cb916490e9e17d897687371da407e437585e6159a08fcdf9023e35c21b0c4e70e8e125a14dc29b001908d611a8233127200341b0839d07363b4a1b0c235046624e45dc800c8117022c0064121983e21040908ef0869f1bf42d08458868f116c7084345852a0bec32442df8db204641bd845b1fea0b7a1a1c0cb0b4a1162193c07501620a143a3845c8643116c003430f84ce138c0c542ff88f20032176c433164a203413342df9cf20c3c70942d986c210bc24b42c99c4238dc18e8ec485871a0c96c42c18096189a04dc3930581024604d80908583029423e42ad8bc61d5438442a1a49e2dd44b389d50c4202b20fbc23f072607dc5ba828709be0ad214ec88700190a3e1fd800c851b1bbc006426da3a203f212bc42300190956292859b0f0e562c0be937084a70fec156424f89fe159a11bc297129108ae370800c812302440144229a24a1f1a0f6c62f0c66033a010c0210026189c0ca4127852e0032062c5330ba6175c0628028824b060494c80cb024a334c0e181650c4e498409e412583024a64065809b0122189c227828f00520e7c09381c481eb0e4c83b40bf819602940e340bd8c960032058c183069d01ce54d88f9121223d42c685250bf21d9c65c80a502fa1e1c8e788de80df118424b40638c86093c04682fc805b06c422d4007800e018c092806f054200b40398243048202c405e82f30a163a04737874729d502f6039800700c6049403782a1005a02c47388e550e46106ca7540b18e4604846d28d9900b63eac2a880f5004e106a039c253005b02f400394eb0c2a159c0f6806f05420494031813d032a01cc0e789d5017e08fc121824104ee02c46488e551b364484114867f005a1acc115915f1cda12b432c823724121f0c3a593931ce908de96c928b057a46ac8218c7108ed08ae30084f304124b643438685086a03a64d28116816304843938da480e7159c33780e9047e0904039812105aa02c416c822b287e4a2c96c8208845736a4632847683db08ac037823703da073c2b9813d29d6101c15e853e83db001c037823700c608fc121825529d604f40e781250e8e576c0ca81ed0ae64d7c20542558db2186c24e82f30a1613fc2d480ad01061a5407e8a6114ba297c3b48d14846f08dc129c74529d508de05e822b8c3653aa05ec95b29d501ce72f8e55051a366a037c12500c604f40ca822b0cde1ce411f8241054a53ac164844d04a601cc03786fd12b501be16487390d7213a403785d1046e437c390868b092d01ce39c954c80df00ac006806f073a3232037c4e900de01cc00f83a680e7516439c830500521d6c05e84bd278501bea2c801900e601bc17f829d2919094e09e8739054a090411f84e909ee1174300861b059225bc37482378fb61f7c156879b076d08ae34c813c824b04f416394eb027a018c13680070542049415c866f0e8a159c11f82410162397c09e8071032a0b0c12e8259089a0ed417641e9898a3a02058c1210e52368a056c6c50e92159a031c13d05560ae409e82ab05820a840318e551c820ad413e80071fb208dc7e9830d1cea0c9c7334063827a0aac16082a1056a09f400381211b2e3664058886110aa08dc7e9830d1b520c9c6ce4007800e0aac0318d47027a0b04150867f056a349413e8d4506ea214c7d8825700ae0c82031c13d03d2001e6a58d25027a08fc1208063054a352405680071aaa0ec46a382c704d20a841a187290bee3e7c7e040079a4a352c03182a51a9202b41158241047e09dc13683431a8e104412982a10cfe1adc2fb886d1006095c12a800706820d1416c8d5305be1d2c3aa89070cba356a16fc3011e6e0e646a18317111d0b66262915e84a71d0c09e84e905921ae486f844d0f920e741a3825280c735746ab81cf1a9604f403182c10e8e0a84393856680c7355c0e78d4b1a4a08fc6198d550ca21cac2b386d90e7e08741508d470cfe1acc16f853507860b6443b88731222200c454890513921a849f289250e0a1c0c2cd878300c613c216fc72b0ace1ddc16f43b19aaa352c69282a51a923574056867d027a06543a285670e520a8427482c9089a0e74006891f280e21b41a088030e764f9402b8029074f4de408b4375a7b63f4c1868d5b064e3532190c13d057a11346a58297001a0e6c6a6840d1a8e0b04150867f017e0dd46a183a7047e090415280a11aae1c9c19043a7850209f46a28695063a1b641c2839301fa10b4662841486eb351c33f8229032a05247f280291ab6090402882b5050209f46a28d530e861e8c19285bd0cbe0c7c7e9842b0ace1d2c3ad87eb07da18b442943218db205246a183211ab60a5c4b48341269d0dbe241823886d70dc40a4932886cb051c1cf433994da0032118c6630cca08c2176c39d00190b2e3128566851353e4006423b8172189a0e2c15f02fe0712118ceab0f863ac2101d4c7001907f60a481b5064a5592092c21d039d01762538566805739841d8800d92de03f4015823b024a2be41c2800d162e16641c085e70c2623e4484883f00ba1d7c0fe8079220e054412741fd805608ec092864315f101761c091e90f3e3fbc34a807908f900ae0fe802b163a) (q (ReplayFast.packedGroup 6 0x3202ac3fb0f7256a402a83d9288a040c12d8247066201dc8714055811a025c02a406d8e5e122c02186d902fe01b41c1417f94ea1cba0a5cf690231050eaae8220823b0f0436c404d82160a4c1684047809a011c001823b06050136023800305e60c0c10483dd00a60132058c9430019013633686010372013422f8627016e17bc85940a1862a0c7c6fb402da0320032001c04708d611a4029802d1156000a028c77105ce1d64182400380a600b414a8003008e11ac234828100a201c4336823a80e308cc0de4051805a011c234846b00a60a0415b94ed052e000c11d8575054e0472016c05300a200b40388152805b014c0288003008e11ac218846902a60aac336804d0142552c1438627003e1294268874514f200b4110845b0c7e026c17e40a180a6419c15540718cda48ba028c4c5098e050a001c04705a611ac23480530502000c0a982bb12b602b2001c0030ce2011c01282d32786011c058846b05a6256ca1785668007011c234805308d60a040588003009a0482001c053008e11a423582810d3602c4038813d01a21e54029821d00a20cf4023846908d6000c140869b01620b4c2b383dd0a660bd40a5868f003a084c336817e80e3419c0904051843a011c234846b00a60a04028828520ce01c415582b50142058c1114285808e11a4058805308d6087407e82810d36009421b813d01a20a140b1934d0c960ec2142c0510f290876023846900a611ac143828101620b4c2b380250db20dc410e817f82fe054a10ec6d926520d5ca12945c8243087415540b180a6011c16980250161011e029829f008e04e409d81330ec60aac0ca82b50cda07a422b8051052e02c4387874505020adc18d828504b215d2023c0530ec6011c09084d908ae158411d4047808e048414f822100a60ac4026845509ce04540bb82b505b605aa023c04705610a7e029876306220d3c029829f009a011c1a1429f86220d3c07e82f1053e048402981e904763a0433887710e5e1144296915f03d208cc21b84a7056a031c833813705020d5c15b831305d216942b7926d1fd201d401442e98c6e0d7425088f7117e0f94174818914a90f9655e8abf0bca12c21aec4330806062420a431181fa159c34f831103d20d74740915f0ce22a04751435d80a61d8a1a7c053069e0134155434f83d2054a1a1c70f04c90c46023804d0242014c3b1813d09b2042407142fd8db21f3c3c042f1801e0bc214fc29f00a20bc60f480530562034415a42b183d208ea14fc05103d20a7c0298886853f01440f4829f0477014c3b1823a853f01440f4854700a60a7c26388af026e114474086e3050e18cc3d1944505fa4ca436c429f80a207a402982b483d319b40f442859d7e371c6fe8f131aea02ac4e542618ad2100a11dc2b502a6013411d41218242159c24884ff0a16014c21b80fd0b3609841e183bf0db2003414b864b0e8a008a130c1d5031617b42318261117a23044639109118a31cc20180e508fe01e4041841512a20a0eabd896e84c3126c25882f1095d08be1df812682431c8c0298763024219b433382b502a6013405c8627016204dc140817f85762752090ce81009a06e2058c139056a19b40dc40538cea014c11f80b11d021314263817e816319d40298121069e08fc36c80b104120bcc03292510bde08bc90d821712dd08be2b383c303a3099c0ea8a87031506fe194829e83330ac42194121847e1b6405881210bb203f41e1843328da10b2090c121030708fc0a7c6d9081611d42394121847e02c4090814f01ae13140bfc7cd039d053e11f80b102421b640298675086e3a04169843d0ace0f0c20a843303aa062c2cc86130dae311c242412188b6013c13a832120ce29e2059c2210c0e07bc2ef40b1816602c411f86d9086e03f43b481210ace0f0c21985970c2623dc47c8f6d24e614e42258b24824308fc05884bb0986131c26280b30cea014c0cc822f099e119c22c817f081606fc20581cf0db203f43b482210c0e053c04781830bbe4a0c090414f8c0e07bc2ef83af2506053c05081d0837f02c426380b307ca53aa0bfc60505c6177c0bf8183811e001c11081d912dd02ce058850b0ace13242f88601047e1b6433a80530686066407e8769037e116434f84c709760a0c81580b3034e0984b0040b38a1603f436c87690be21804311897705c6177c142818301665802142c22f02fd0a0e33a80530c020d0c0cc822f10c64a0c3a885df02fe180404789a524ee18840b54261a68e4b620dfc209016105fe194896e816308fc36c80530cea494474080a504c217bc0bf80fd0ed202c460c81b1060603c483380068163066433a80531d0209843008343047e1d44058832b250608bc4b78329062105fe48982610cea014c74082f301fa494411f867500a60d0c740826102fe058436185ef014a1b641178769037e25dc17186d912de0f0c6d0840306060194310818b2492230c0768373050637da0dfc23f0ace1b643b4867500a60d0c9288e8104c205fc3618f111e5606fc1b9417f8bde029436c94f7183207040e3817f278e18841b9891884c303f411f86d9078608fc36c867500a63a040528343045e10cc1e094e5001a10b41c694f70d861d74130846b0509098612f82610652005414f835d08490fd631b83c305610fb6236856687cb08fc36c867500a610dc03c8279014a) (ReplayFast.packedGroup 6 0xe6483b43518972159a1a7d19900190d16aae800c86871c8caac433d9be60032194c39921490c6e1c4800c86270e641aa43118d1a0032187d0a10acd0c160068fe10acd0c0692a800c85fb11bc00642f98e46514217ac72326a90bce391942485e31c8ca1f42ef8e4650ca174ce9b00190b9e773856685b70d442b342d399da0032161d05500190ac63918c30855b4f2c00642a18652003214cd0c700190a5e825800c850b40fc2b34283a152003213cc3991fc9097627a856684b71ef400642558f7600320edc1db001907760ee800c848f1ee4006423b8c1a159a11bc7ed0acd08d63a3856684671d142b342238e7e159a10ec73d0acd084e39b856683f71c442b341d983b200320f8c7230e41077e2b08566837b1d0c2b341918e82159a0b5c3b70019052e1dc800c82530be4006412387320c02090c72312ed03d61f9800c818b0fe4006401b80da13cc00d85670d2a003c26686e301b2132c0698047000203f402286210c3625dc7a580c5019b062c2019213082a34142168255164a136caf081131141031600784cd00e10116038818b01321054041879711da210420182670cca011204cc46327b223fc07694db2a8210b4680826680e30f0c1df80bd0db101b6007801b0002117403680830ace12fc266895b00e24b6431986690cca08dc021896f05aa190c07a841480e31c7419a8115044253a2036c01b0002003c26685670d2a01b416a84330bce182c2ca88f9221212042b285e70ace03f44ad883327f501b64ad8d6e80371a5427a850b01fa006c36c806d07860092036c6950002020c1e187690b3610cc20a93b711f224241e08e630f3a0034ade842c8037003c07e859b099a132c02380010c86192c006801b010615ec1df93b7085a105447c87870ea624242c5879c80873bb43e18ef080370efc012400f801e17840a3400f8036003c000804300da539c3a3895a80db006c0078047000212a4036807109ea04542748567080e3a7473b8dab1d5e0b5401c80cd0866099c2018e650afa049a038c071008501b6021806d00e3006c0078001000e102422e85f300cd01b60ca801b001e000427a800704f20d144a4404380e2006c000800f00da051c2f985670086101c73b8ea505aa1ca421984031d5e1394274818a8087003c0a385f300e2256c0214071828e17cc00d8001001e256ca73406d832a006c007800100da02144a482b50be6026422e809d1e960e54038409982ee0454038c40729cd01b600d823f032a090422783f912dd006e00d85f3028d006e000800f0442006c022806d07f20ffc00683bf0af6099cb10842c80db000400782210036011422d806d0db201c414180e5078610cc13386350316179c88740718002088422d901112dd01b600d8047046a0004007822108b601b422e849f022a0cd4a4390bf083204547a9818105de0e4c156841c80db000422d80a5069207c42754045884e101411a401b92b6003e000850b041213cc007801b0c42159c0b58043008a1bbc36c83c30316099c3d584e301f901160b5896f06ca190c2ba94fa808706541f1838f06c9006e00780070001003e007850b0ace13cc10485f1008e00040ca807901fa1a7c009801b0db21bbc00687b1077e10540c5830f0f2e109c201401b81fa166c1bd87690f3e25147be90ed0786062a009d3d9035e06ecaf080130db21ddc18c4013847e0a82007c1470c1e142c30086210c36003c009801b0132065437480450726071402140458db20b8c25e832908e5010e3bc83488037006c1d38f688027051c00786e90baa14c4307808f0132065420c8c23018a114c0098279073d004e2bb8579274d003e30782090a16000400983a700da003c2bb8531083209743498c2312ed003e10480010c36142c3078013074e18040a58045046e25242f88f7700860044007806d0d9a01e42b380fd0dd21a7c038827f06da048416486d918c60cf41d584bd2ae6101422986f30e5a43a4498876703f62982090c50b0ace082407e869f0c1e1b3427986010ebe50548e090e90f6a122437984bd0b12077c229406d84120004009861b0be2142c300827904f62524149806d24de4b640a58f772381004e00d8013023103ce69c8def08f637c206bc62105b500960c5843307764eda000c00101ae133c01284c900f500ce14b803280f701ec2b3408582420a0203dc0fd12b64e02000c025099e159c31480008067094c1fd9396800301ec09484a9004a133c26480d70002256c77540018272073c0238133027600047038d3d1b1637ac6ff82db00661604066839d1c0a1f846fd4001827200044ad8dcc800304e40e7813b0002208440e881710d202146bd8d6905b621ac9968d770fc20d7a042c8250156016407981e1043e064c042407b89920094267856701ae04ec4a484c105020aec09c82b50c5217843668195052e0adc0de895b00f5035e06b84cf004a048c3418191056a198c96c4191899e048c01286690585048e06b8123028f0ad40e78129852e051a091c695099e159c26484c1004a1b3409181bd02521b641e18191086504a614b8128837b00342b3857b077e06469db86351855048e06b86df032a133c01284c90246198c366856701fa256c96c8829296e18ec171823f0af600343d893b70bce23dc47c901512121f1c3af83bf20ee10b41b68190812f344c00640778532))) (q (ReplayFast.packedGroup 6 0x16a426680d901a607141b486e30051006600c8307001e03f401280d3006600f410686d90ed2013c75883c30eee10cc45094e500af0e34216404f801e009406c803d2776083401984bf0996000411081b1034e01ac08e8161070500f6019819300320c1c00780fd004a133426580d901a6011c00084a90ea6057c1c985b70d8e00a402b808f007a1d7c2c587670f86210416a8b531e3e0224197403d82a201c449b843280670064183800f01fa00940a884cd008e0004254845b1d563a743e287c31d6200cc36c823f1ca61c6420b807b0a6a08c48e0847080670f0c21993d70829009600c800f099a132c06c80d3008e0004012845b0442578411280fd060e00cc36c87770ed21e0471e8243062e04741e1845905d900ce07e85b703021bdc1c9875f00e210cc59285e70c2223d447b88f92046405448492ad04ce0844216958b017d009600c8025060e006400784cd1d5639dc3958ea5006608c42384025803200941838018804b003c266804709523aac74e8e190d9e1b4c38c803d088a394c452823f054621a408e828b1cc9006600784cd01b2034c000825d0dc6019c36c8019004a013c036838d01fa0fd41d9807280eb002c55a407387820b0a036c6d903822284acf80fd0eee1da474380f106e623a408b404f804a0064033800f099a1b8c12e84bf0996036406980470002088430383b300da2524039828704fa455402781b300d6121c83184da80e7181c36c838d036257843bb8e2d0f02455c1d6851b0446048c171878b1e0901b600780010442006403386d90996011c151806d06da06c407e95e10ed20f0c08e834505d901b600780d9099a1b8c0698001004a0064033825d097e132c023915504420ecc30386d9009e06cc03584db02ce1d44195832700ea26941b38373023e3b82035c6d901fa1da4acf93870eee02cc171840b1dfe0c2c788404f8db2181c0e395e10ae61ddc18c851b04460b8c92b40258032003c03386d9099a1b8c25f84cb01b2034c0238001011e00a42998025037608840d780b32bc2459417183af0eb6054c9a1840b0631009600c800f01a6133406c80670996011c371808f00521b64012827501fa1da402795e128e1013e45081490eee068c73e402586d6009472288a10eed00960da95e10eed006600780670db2119c12e80d9008e000422d804f00f20464035801900ae3fd40368025068e0dc413d8fdb029e01ca036c1191fea116c36c8275048654047d282de809f003c000845b00ce1b6423384cd008e12a403682a3009e00ec11183c3023a10540418d491aaa35646ab86b50de20e82027c23504ee013a036c00f0002116c26684a900da087411a8eab1ca63abc6ae86b313ad01b6000845b00ce1b6423384a9050e0db41e18433082a020c80480ff082e3512033c00f099a1b8c233825d01b2034c00084a9061208fc4a4806d08b6019c07e81ef0502511401482b908b6529c038835c83df087411a8eab1ca6248c7574067801e0004036845b01b20974266823f0612119c02384a900f204640358057004a09ec07e80730816088c3e4827f00ce07bc7508e5710ca3a7a0f7c03f0d3a07bc1cb8e5484ff393472788651c7d07be01f8227072e217472d8e5910165382039ce9d1cba394c752803f072d009613f8695046a300c012406d847e252400784cd0dc6132c06c804700021d4c1c98073044201b404781af03de0f84475827e80db0e4c11f846700da0a1a039c393047e252400784cd0dc6097406c80d300020cd41cc8395001e034c06c84cd0dc608fc4a483350726132c023875308d6023c014815f01fa0f8431b92bd077e2c94216807308050e6615c8541022d0e56143823514f10cd61ca844f0ab20cb415b8571011e3f22033c00f099a011c00084a908b63a7474b82230cb61acc74c4033885e003c26684bf000201b4033833508b90036019800c80f71c8c03d426384c6003202ac0550019050e0a1800c84c30e641304051873201420dfc1bf001911d639184d888bb1c8c22e40e38e46038a1b0c3610acd11ce39184d083db07b42b34217842e0032129c253001911c639192d888cf119c2b3419b8336159a1e5c723079506e639181b8875b0eb4006424587320912087c723021d018603085668047159c011800c88df23642b340db8e46036a236c56b001911ae2b6800c88d31dec2b34159801a05642b3445f801a18fc2b34459896e003222bc8e300191156365856688a724742b34451926a159a226c94b0019112e1cc9572812b02540064449873213b221ac72311b510c62e4856688574e142b34425ab5e0032034c0690acd0206040800c833f067c2b344238e1e159a175c2eb001910863c6800c834306842b340cf819e159a013c0270acd063e0c7800c85230e64148441d8a76159a20dcf5b00191066372800c88231e142b344098dce0032203c3990af50fc61f8856687fb490400643fb8ca600321fcd5c100190fce8ee800c802b005400643ef8cee00321f3c71b00190f96953800c86b30d642b343df8e4618d21eec3990ae90f66a0685668777389c006434b801a0d2c2b340c1818200321dcc39908410ede808800c87631c8c85943abaaf60032172c72305c90e9e1f78566873f43e42b3439daa8e00321c7c72326ad0e26829800c87070f9c00643658eba00321afc6c100190d5e1ef856686ab) (q (ReplayFast.packedGroup 6 0x11c3a982e2805300041ba802901fa07eca5b8003004201740de823b03be20a42e593d90c4600641bc843f01063a241378d5c80bb000401481fb0e2e0174127830508a252dc00180210856054c0e78669009610c431393d9004a007c0e582e310360cea02ec00100060a4c15e94e714f20a9c4ba86268053093c001821b0c2e0094171802900be08fc02e405f8002000c01082b707c6077c16d842a80bb0004001802105b63352014c001049e0c1422880030436185c01287b705c607eca2d94b70042181403082b30ee60bec014815306aa06f40d6869119a900a61278617004a08fc171402580021144001802103f61f8c3c78357004a054c22a81cf009602ec313402580020c1422881fb0fc61e3c001802106ae10aca2d860501860a5414985df1052112c19486650cd21dc2001c003004a00a402e807900be01a411b80fd0c6e002c04f8019066e08cc09b8ab503060ad2034c003004a300c1df83c30db200a4123805d026e065403b806900e60cc419183a7084101a60ca842308d20ad417d830e80bf000c1df805d0052000c012826306720f44058812b18e2084c13a82b480bb017416580290d36000c1df803280bb017c014800300ba009474e80af0466088c74b80fd0f860efc005828901622b0c0738ab480bf009414f405d886e009402e805f00d2087411a8eae80d300ec1118ea080bf10dc34a847b0076088c6ac405d804a10dc001805d0d2a01a202ec025086e000c01487c900ba017c034c03b046601c202fc025000606f411a8eab1cee300c1388e5d00b6154202ecd5d046a3552014c0030052017c02e8ac3004a13e202ec10500b9017e02e8003004a01a407e800b020a2b2202ec02900ba02bc5af405d805201740018069004a101c169405d8052000c0348ac3000601a402f805d1695017e1c3800300d2118c03d8b0500be0bda03dc00300d20f4c2038025060203d41118e94805300040018029168e01ec0468abd070e1f542a290cd0de60c0457f408d800201ec0148b47004a0e1c9db88f52046000466c82d322062bfa03dc0e5020a00040148b4700062af41e9856311ea03aa014c05d00f600a42f28003157e2d4404680e50ac6464a046c0030bca4b041c387d50a8a1bcc1808b0080f700a42f28025020a3364169805d16a2446c5804029805213540018025070e01ec07e801901fa18240c487be80f70094001807b01ca0efc16940298052039403dc035070d00a61c38003276e23dc45f85e50052126c25a86cd00e100a601280c7013e04f2001c001004a00a40ea842d015e10cc2fc85e50006064c02e818b09360234201808f04ce1e2408282d304d601ec1ee87b3039a257caf7938a811f000c012808d0792100a046c00103aa02bc2198029085a086404480fd0b2e2edc47a8f93248a00ca044c1e10079000e02e8003015e10cc20a840301fa06241c34003800202bc21984150b32000c014842d03aa009402e8387025e2edc0c588f50936118c463902309ba1bcc03d810104cd01ee88182d2800702bc00186d90052066407e4003847e0c2403d8002806b239c6394003800207542f682b50d9a01741c380af000608cc0c58433006a126c2ca8bb711ea23dc46388bf18e612d424280ab019210ec41188ef10f20b7475a407b80020754012805d070e02bc03d818b086616545db88f5118e31cc072808d027901ee000815103aa0ad4155821900ba0e1c119818b083a09cc5924029804a04fc014807b0506088c144407b880602bc00080fd086607542f2826700fe23d42cb8783004a102c65391a70f5601741c3818b2122078c83d402981fa00a4057805d070e34041ae40298002112420181d504ce09843d99007015e10ca012c025005204e4146407783be0372039c0770476073a035c2e11bb900a6014813b00e602bc09c8133000601ac15a4073847e0092036c42d248a100a035c0010d9a0e1c02e80af0466149c1df840703aa062c2ca86130bce126c47b88bf095e12d401c80ab0192208c43c82dd12160b9a033c195019d00a609c8025037a1c4a012c0290db2083409d8067023a049c0198025043e03f4035806d06a2025417f8073050e06440a940738b4217bc106805318ca30344009443259e11b2036c001299611bc59284150ed6100a035c1df0281009604584190eb60092033c11d0352081c07e8903009f0834019812704ce100c2198bc1085a011607a83ef02520682019c1fb02b21e2c1a74029823a04ec01481a90c7618bc36c839d024e03f4945840b0ed20f0c0198199025a0d2a01ec267080610cc2a2842c806735fc7788ed90b023742014c11d073a18ec0238025043e1b641bd80fd251631942378267164a147499d4025820a022c062841a8037095c36c4019882a002c5274013844218da007c23f0db1000600784cd00020064279820901f6004c07e869f00e210540c5874f11da1e5c7be8267080625141c58cb70859004e00780130db203f43b4820d003216a407d820909e6132c06c80d3008e000401286210242079417183910066006c0144033801e006410480fb00261b6400084cb09e6009409081e501b2034c047811707820032014c69f03860724066811305aa3ba2012c0fd078602640c54013803203ec10484f3001e13342658047000208fc1c980250c4203f40098045050d00961c9800f0032) (ReplayFast.packedGroup 6 0x4a001c127068a050c31b4001800207440014161800211d400140e380060004071415f80060004239415b8002189a0acc471000505560018001079501f603e8002829f000c00081b8821f0004087800281b7036c001414d800225ca0a0c3db000504fe0018001086904b61978002825700045a041258df2000a091c3df00050486ae78002823f0004a654119a6d2000a060c0010181044e00180010761044654680028217000c00082e48203000c000838e81ff245400140fbac0e000a07ad5cb000503c6670800281d7220c00140dda9b2000a06cc0010686000a069d1790005033e000833c819b3a9c00140c9a146000a061cf85000502fe67880028177000c00082f88167000c00082f4816300041798002815f000c00082f0813300041778002812b34340014093a1d6000a047c00300020ac2046c0011219022e9ba800281132754001407b800600049f54077a53a000a039cf9d000501b65d7800280d31ca400140678d2e000a030c2d50005017e395800280bb1b5c001405180023f2c001404f80022972026c1f10005012e3968002808b1a7c0014041860e000a01ec00103a900ce39880028053048400140278e66000a012c0011579008e0008afe803f0ddca2040038002000c012801f03aa099c013818b004610b401987ab06ea00a420194f1203900a6019860100521bcc00f8003043200f406280410c3a1064093804d0baa095401082d103ea1042020c00100660dd4001801f03aa009c0c5803d0712105404180c505a603948498b25093a067c04a403d8066007c0208415041600f2020c025003e099c011842d2206258441f9109004e062c019837508c600a438086ff0826103c001859d010649ec659852906a500f6000801f03aa00941338023085a00cc07e83d706ea0f040aa80448067000400f81d5004a099c011842d0866179488d8025003e000c0118089080600a43798219018a0134093802103be117a014c001004a007c1338023085a1e240ea80270316126c0ba87ab246a0dd2011c001003e009c0c5802504ce08640ea8003007a008c201821b04420dd436e803280470004012801f004e062c020803d000600a437984e708b6032c1ff818d0c0e0864026804b0116049c094802308220082025c3590239010607e800106ea000c00f803d0416105404180270316118c30b861d004a099c3d581d509361e0c90e86f306b21b6466e837f164a05b40ad403d8002007c013818b004a099c0ea803d005a336490a87b301ca0734020837518e623240db83c1008b2c9436c819f09390106000801f043200f4474818d004e000c21984e7013a010421481250196070c59286d902a24db2020c0010006007c10c803d11d2009c273809d0642012c16583590c8d00f60008027004a007c13381d5080617b401e843302ea4b0437980f504b20c4201ec001003e07542f680270316000c20180ed093608640128375007a105407e8041006500f60008003003e0754013818b08062314468883110a2232c41f91091192405401282670f5617b42ce808312ba3dac23292a505fa12b48b14027807a093c013801f082a0fb421993b711f2242447a9023004a099c10c80fd0f0638248bf86d9078e0fc201ec24f0006009c22d801f07da10cc9db88f520460094133842d007a440c1fe402780020fb400f81d5049e10cc9db88f71eda23d4811802504ce086400180fd1d2245fc5928047004e088407c82612222013a013c3b7022a009c1ee404184ce1e0c2018261091a157c2a9855d23c500a600084d502e9009e1dc91370b9a578200fc3bf003d008e2ea85d702d5008600081530582073a00fc0010006008409380450002000c01081270056054c0ef845f003e0094481802701fa008c5648041001600a410d4023803e009400180fd029a008c0094027803e00945828b0b004e008a020c02500062d7c564824f29b62d42019c12701ea06141c683f90341007e00f80fc805708fc481401f80021824012801f06da0e041be86d9005600cc5a38a6925aa23dc7b6823f005205cc5ac835903cd00ce015801f06fa1b648d383cd040500ae000801f06fa1b641bb836d004a0de457f8b0b25aa23dc7b6823f005205cc5818169067e469c3af82ae803f165c8a4801f0006182401287690db20efc205802b08b614ac4f180c5012500ae0128003005608841c985c480570004001812700c2008422f401f8b2e00943cf87a10d2a4ccc1e1863d0db10046000801f0022189a014c2cb0135009600080030042009411b80fd0052088431b84a111ea3e4c019811d005610041f8402b877e01b2014c0010052000c010811d006500a60008405004a08dc001802103f6014401485850b0e06340c08187052e1fac22d87b50f6e3d2c100881b08a600ac9d382b900ce01043854051800210140bb8025046e000c0fd85dd03ae1fac2b985830f161e3c02380670c4e01041b04029845600040018021080a009411b84a3005205941f440298002000c0128237080a07fc2518029040a042c08880210b5e06ec48695c5047e09141a4801d03362372014c001036616940fb40258002000c0108305004a0a141cf842707b210142c385dd05c6042c0ff81df03da092c215861f0c4e19940088050804b07eca5b8305004a101c1df9105085a4b242014025849e00a42f78351004a)))) (q (q (ReplayFast.packedGroup 6 0x6fc216806b04cd00e60198019016200347958ee900721b6408e803f0cde09d4134807b1af23b4443e8f26807f0aac76282c905360c3477c81fd28ba0a0412f831a807300cc01e8019001a0db411f8385029e03f4020842d0cda31943c38b25107a0c0a019c01900470efc1e1828d0db1006601185ed0066006447b893f001a00e401f86d907861844219403f88120e4c07e807f14c63d1c5824039823a0efc20383931e861052019c033004700f400a83bf004500ce00c88c9001a00cc06386cd231617b4153804718ca2c940018495025e2d24932849b00e61bcc1148b5905a21ec414740338bda0064464893f05520a9c06386cd001a0db400e80510cda3194181806500062c940c5849b04521ea43d8844d080653cc07e85651109006606390150d9a006401b848f004703f401e83c30db2035415380bb001a008c02280330cc60562019c13f1e5600a402a8252804700f41e186d90406008c073830302550046336803e801b003400880af006307ac06c401980320052008c00d04ee0554063875f06da1a5407e879f127e004436c83c3007a006602e848e802300343af836d0d2a00cc07e400d8022006401c80af0db2035409b812f008e00c402480ad001a00a2018c495087a01040184049a8864a2c026800d823a003201cc331007219ac01fc01d00a100e600c80110662054c09b813905020aec04440338f3e24fc80a8037017900460088019803202bc0a340198662055200bc7c7006e1eb43d7928f0789004600c83330eee083402480c70ebe0db407e80150006004436c815b00ba3f5400b80b5017202dc247838d03620cb449f811d1fb60fd43cf814b00fa091c0004019818e1d7c1b680fd002a000c02e85ed091e24fc47b879f008a01fc219860100661e8495f878704ce10b41c2877705c614b460680df0bde0062019c0fd0b2200cc59240378f620efc01e805d18cd00c610a83c300ba00f200fc66b00a1005600f803c800b049c00282a7054a0552002c039000a0c5400a40058062011c002403180720c7c00a40058072195c02c800500ea0a9c00a8309063a0c346ca8dc11b7e372c0a48227062621546e2887500610056153800500b200e432b88ef0472214c42a8fb110ea4f9c00a8031057e0aec6db4031881a0b5a00ac6570472216c40c88ef00d2011c6e4803f002a04ec9d48d2e802b01a46d34005824e001402c80390cae0a9415381550262005418e830d063e02846e981fd1be9005611c885510ea0efc16b4005800a0a9c027813d008e016434a85270c42038c034803900c21c7c06b4005854e01640348039008e013c0308657057600546918d37006e15fc0028396802b195c7e3803110b6206400a808700b63612030c6951a7e38047028d8d0efa272a027c2a7054a1a54040403980c2016403482a50276393c030813b0d7e013c1528e490576018409d8059054e0a940378e3f0072365a037c2a500c204ec0988dd480c3016403482a500de011c030879280df016403482a7054a1a54023806f00f20aec0498d351ac6349c6af8039807249c47e840938d2a34b40498d831bc6217c6f34093a216204c40a8fb1103e3f440a2407980d23b0c6b28de91b6a00e48858b9d1fa101be152813305020b1c7274059854e0a9434a805900de01e4099808480f3011c7598d6108f636bc6f292231042205c984406f80b20a9409d8e4080b30a9c03780591a5204ec6cd405980de0a9c0238dbb08f621c402c8d870266366a037c079008e02ac0378def026639b2037c0ab000a1a540378047012611ec07981331a95024e15382a510e234e4040c13304c901be03c80ab026201ba03cc6570afd01d6055857e80df04ec6eb40618d2a4d8a027c66d00a10056a14857e8007240c00a801f0006018402e804f004e069411f801d0bda017401383bf1252049c1c48081051a02f445f80c701b2014435784b3013619ac2e084392b262c0c5f38ac0809f1a5404d804501f9007e1df80150006018400f83c30db20e4c10191390356008a00fc01f004b13e4012401f877e000c1c4801480333cec0ad4015803e0054534804f0032000c03080d314be01f407e4015803e0052019c0471819007e481801f0d9a0efc05e401f81fa0e040018061003e0e148e4401f877e000c00c80fd008a1bf41c0801f006617bc91d889d01f60f1c023835f18c900ce3c380030032011437e83810d2a0184019821b0016011c0328ac1157e149491988850bf601e449e806f0b5900ce08f88f100661d9c1158b5880673d1c49f901500431f1c3d48418803f03f41c08021003e2c0c1b1822b1615007e01080190006011437e801e8043086c03a401f8bde18040ec8113017900660018061077e006407e83810b3e240c00f8027012624ac3c3890925ea1e7c0a8875f0ece0bac3a68b02803f1b3405e4019809e0efc030805d004e249c811801514d232c452a83c304061b6200ac3bf048e03f420c821b0031000e0b0815f014e007c110804708b6032c05284970d2a0184001818101fa128447d892d00661bcc08688f91212165c09686cd083e0b6401081430db20ef41be80150f3e02743af8364828708fc7db815b0569027600180610d2a03f42cb812d094223e448487a500ba008a00fc061008239da009c09d02dd000e20380fd025601840018b5f003e04445828b4b055a) (q (ReplayFast.packedGroup 6 0x32dc1a6875f0d2a0b84632849700261c52007c00b01161bf2006c00d018e0764062812707ca043a006c00b005a10b43c487ab07fa062c02e85ed00ed002e01e83bf007a000c002800b07861b6414680bd047e04d400e80d9050d002e005803d000a31c460184050051002e012803c801303f400583c30db2001400580090082017478783bf001a3a2400780d904b6106410f400f800a002c00480411e12011400180a308f9003600583c30db20014020800900ba3c3c0058003047e027c0188286801303f40058009000a0f0c1c08377001a1b645318b05013e08fc607400d8006002e219800980160efc07e800b0f62002400280410bda017403f88f511ee3e4c8119015292246bc3e3875f03c204745928267248a0034216821f0f223aac3cc8231011d002e00481e1000a01042f6805d001603f403f859711ea23dc47c9023202a242400884d30442064c0078139027604cc6e18d71015237e2007c05d0082001400580fd0bda165c03f88f5204623dc80a88f912120044209840f001e099c14181990035003e2f6807f11f2242447b901511ea408c2cb805d001d0046209840f00823a240238e9d001e099c14181990db20f1411f8891267e394a007c7ab024a458c7e7400b81fa002400583c30036036a004c5ed00ba03f403f88f7202a00240088021001200440ec8041001e000c062812707ca278c09c810e801f03f43b486d90ebe004400480050082162c00a800d001d0056209840f0bda01fc47c890911ee405447a90230b2e041404b83ab0532099c1bc80ff024a37e441380f6802300242f680fd00fe23dc80a8005008201743d883c1077e1f1c3af86d90b16003420a800f0b1e00441ad842c8023041489b81d700c5003e22d8e8902be26441bc400dab7e05a4029872e801300241df84028013100c2f680fd00fe23d4811800500820f0c36c820318062ad412b8cb11591001e379834e800b001c34a8005001a0db407e800f0082002401e843300ba17b4af58f2f085a1da41c286d8801f002407e80070d2a0014006836d007a01742f6800f0db21da43cf893f117e3db480a87c70b7e004459285910a7a0c7413b8ec8802331942d085ef086e014c070810a801f0034007804718c9003e1848005007a01742f680fd000e1a54006836d164a162c1da85910f3e24fc7b690150a7a00dc3e383c50f5a224442b88810c32503c76483231df9001e0238005001a002401e805d000e09d40078b2518ca03f4020944d1e5e07cc3b483a90a921b62007c009007a0174002800d0a6a162c79780410c423aa2003c00d0012003c5928c65000a001a007c005001200f402e800d0a6a162c78e8ec90882110c07e800f06120e141c9842d082a3d1c484823d12aa216401b88930789003e01e805d0a6a162c07e836d0db20c7471d935b00ae05c2004c02b000a0efc14e400781fa0104a268043008a017c0a084471d9500160028033001d00160238015000e005c0088039000a1bcc00680fd0ed21d9c36c8385072600ec1b7885310b221a441a803f05c20c94004804118ca162c5818a61077e2df41288281051a049c0a640099c7238d40ae80090bee0e9476b82a71b9900fe00b8007002203f43b4800d00760dbc4298869002a00e4002803f1df60e8c76b82a71b9a01d470381330262021201fc007001a01040148c650b160efc10b403b802e004476380410c42392a01cc65f0cba3b0200ac003000e00342c58c6502c2004400b800701fa01043b38f1b088e3b1a008c005000e00341b6806900661b6407e8767008a0e141c980470022000c2c58415085a31941d4854f02f620bc21940118606010475a84471dc90016006800700220a9c0a7866d07361b643668005000600541c980fd0b160114632804908b6010474e4015802a17b4001804b126223f400c40058d9a0014025893111fa08bc01e85ed0031004600880338736001a008c2ab0db200cc00880390006034406a8017027204dc097803b00820034632813f000e0efc22b80fd0ece002c560403985561b640198003002e04e409b83030502010475782c513c500ce00386cd001a00e403d866d006600f42f680fd003223dc47d88bf125a1abc064849b087a062a019c03900f619b401e85ed0556031c00386cd001a00fc019803d0556031c00386cd001a12cc024c0fd0b161d9cadf8c6508b6010446a4039807a17b415580c7002e001c366800d007200fc02488bf09661abc21b84990936062c05384ef011a125c1d4858a809300f42f688f7008e006201fc03f117e24a406480fc807f00f4ac684b3164a10dc6328160807304fc003800d007200f42f6803f03160aac06a81e901a20424019803d03d20aac06386cd2b1a1abc59284990dea13bc0b185710a9d00fe24d9265129a1aba01cc03d0bda001c006843d0316126c02386af006722fc47b8018802f036400b82a90039006607e858b00fe319421940078032001c00bc66304ee053a003c00d000e3cacb008040800f00cc0018413081e00542f680190d9a001c0a7864f00720c241c2839301fa10b420a80671e8e24fc80a8016807300cc00c80070f9a0aaa003c019001a19bc13a8269054a01ec00382cf059a07e48d5862100d23cc2019c019017604fc0198039000a043c15586310d7209a411f8241059e0b340818105080604741b682e9051e) (ReplayFast.packedGroup 5 0x17fc00780fd0f0e17b4013818b093600ac2d48013060603b400683d508921ec49188ba109ae0fda006c00104ce091c147802907ce07340ed800c8027002c07e80eb002e2c92006c00b093603f43c3817d0432536c92f92d70122155c49e88f5001a011c34a80130f3900ae00580270316100c007805d000a000413380fd085a10541bc8e85016200b4123802b01da086c0148127051e37640ee83bb051a08fc08b808d256900ae005800104ce10b407e8415000a0de4016805d1d0a02c42cf818b0bda1e1c0be85ff00561f04a688303002e0262016c00507aa490c3e9811c8057002c24d82470052049c14781cd0776095c64a9483060500a61238127051e05aa013c00f00431254005800f004217bc20185ed00ba10b407e878702fa01942cd804500da1054012879d127a24fc4a28f93202a123c49687c7004e170ca2f40258ebe1da42a686d88043002c007801b81fa2c940758064802f002c24d85ed00ba166c0228463116a10dc632875f002b1e7449e893f11be40542dd87c68023002c1ea8b9325a90006005801100ba17b43e48001082a03f40048015041623fc1308c55285623d40238012802300440078015801601743e480fd0052127459280eb079e01940914011801600440008415001e06a407e805d0bda04440c5807d008e004c077859b00c9004e00585ed0ebe0062008c7ab01fa000420a800f11fe23d48ed842d11ee405410186d9001601742f687690f8d003602384968003002c004800b0f92003409180fd00ba00041e78b24801b00340c98011092a019410d8115002a13bc2ed84fb002500560068193043616142c180fd0f0601b407a842d06f60ffc8f286d8802710b403680fc80231bcc07e800b001a0044201820f0f5647444b08909221220fc30b80650106030c0cb80cd16490046006819303c2086c24a400d801600343e48011085a03e402e85ed0f56494c4af8961204622fc80a883f0f8e002c3af85ed00ba003c006840302f2416455685c1096a12bc21b8c65164a164c29b822d033a046c1814011801a100c0bc8011227e03f2008c00f001a100c3e487ab04061b6400585ed00ba05e40ab8047164a319460680010ebe054403284950f8e2564834400f8012002a006c00b001a10cc2cc8bb711ea408c3d5800f0242062a007c99107fa440c216400d8f9200340078991085a0f743c4917d12c2242407e80dd00c9003e00687b30f92048c0c5800f085a002c66c80e5023223344b1826c801f002c0c587c9024600340c983410f120f5c04a829101ca529c00583d70f12003c05f846101161ecc3eb8961111224240bd83410326011c07e83792626))) (q (q (ReplayFast.packedGroup 4 0x54a6b86f31d7a003200ac00b01ca041c01a818a8027000413380070f22003c37e8013002a06142e784e0802b004c00786fd0002099c0038791002a086c0c685cf0c423faa00ac303001d004e2c2800104ce00144ed8006802300041338d01000d00360bb818a800f002c216800104ce003c07e8787000e00342cd804501d62c9429685ef0022030400980472971004e88980368023003400780fd000e10b4105820f00da1052006c00104ce001c0bb800b000a017400786fd0002099c07e8007043200341bc80110af21e2c01780cf07821b64742802f000a1bf40098f4b0c4208fc213866b0df605fa009c2490db602641aa4011800e00041338405085a003c07e8787005e004c0808011008e410c47c95691649004e005800500ba3a12008c00b000a17b4216800104ce03f43c381010166011c821866f00322c94978872e801b001400780070002099c10c840525ed001e0098433001a160c201842d0002099c003818b00220fca003c43308c2160c201800b0002099c96a801111ea231c00390fe80270034216840302fa17fc07e8787002a00840c580130605005600585ed00ba03f43c38461080605f42ff80170316029c2cd804500da03ac20a8b250bde009400a40178016100c000826724be07342248028801b002c216840302fa) (ReplayFast.packedGroup 3 0x1bcc38f818b000a03c42f680130f62273420183030016126c0e988e50abe0fda009c00b00221bcc003800104ce03f438f818b01e21bf40028401001a1e443028219084a091c1fd818f08061b6410b83e7005204a42eb82a121ea0c0c12680ed01d239ec6ea401180160004133800d000e564414484030022062c24d8013001617b402e8b250b1614949504013800a0052008c00104ce001c00280150036002a006c00b0002099c0038013001a10cc07e8011000a03ac59280158bde16841448047237e152c13c8c648023002c07e80130de60044078818a802300041f5400d8016004400980070002099c304821f08b6)) (q (ReplayFast.packedGroup 1 0xefc1e180070552007409f80d9003e319400180d101aa001436c828708d605fa003c0230001000e001800180160024005800d000e000413380fd0022) (ReplayFast.packedGroup 0 0x180710001000e000800f008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41884 : (runProg 6 (evenMask 217) (s41884,get4 s41884 0) p41884).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h30 h62 h64 h78 h84 h87 h88 h104 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41884 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3318,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z774,(R Z4580 u124 124),Z774,Z774⟩,⟨(R u87 Z1616 87),Z5717,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7155,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z156,Z3557,Z156,Z156⟩,⟨(R (R u84 Z1038 84) u88 88),Z4984,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R Z1862 u40 40),Z6208,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2591 49),(R Z7354 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z331,Z3764,Z331,Z331⟩,⟨Z1302,(R (R Z5131 u14 14) u78 78),Z1302,Z1302⟩,⟨(R u104 Z2084 104),Z6560,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2804,Z7746,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4129 u14 14) u22 22) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1432,Z5264,Z1432,Z1432⟩,⟨(R u107 Z2237 107),(R Z6885 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u43 Z3002 43)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z827 u78 78),(R (R Z4760 u14 14) u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R Z1674 u94 94),(R Z5854 u124 124),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u104 Z2481 104),Z7197,(R u104 Z2481 104),(R u104 Z2481 104)⟩⟩,⟨⟨Z185,Z3619,Z185,Z185⟩,⟨Z1093,Z5023,Z1093,Z1093⟩,⟨(R u109 Z1924 109),(R Z6278 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u20 20),(R Z7389 u16 16),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z365,Z3820,Z365,Z365⟩,⟨(R u30 Z1326 30),(R (R Z5149 u14 14) u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u104 Z2100 104),(R Z6708 u64 64),(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨Z2834,(R Z7832 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z589,(R (R Z4151 u14 14) u78 78),Z589,Z589⟩,⟨(R u30 Z1470 30),Z5588,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2269 107),(R Z6924 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3075 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z921 84),Z4850,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1748,Z6016,Z1748,Z1748⟩,⟨(R u113 Z2515 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3674,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1190 87),(R (R Z5067 u14 14) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1979,Z6352,Z1979,Z1979⟩,⟨(R u113 Z2718 113),Z7469,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1360,(R (R Z5167 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2197,(R Z6747 u64 64),Z2197,Z2197⟩,Z2877⟩,⟨⟨Z612,(R (R Z4186 u14 14) u78 78),Z612,Z612⟩,⟨(R u62 (R u30 Z1526 30) 62),Z5617,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,⟨(R u45 Z2310 45),Z6999,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3500,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z971 84),(R (R Z4915 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1784,(R Z6108 u16 16),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z7321 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3718,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1254,(R (R (R Z5101 u14 14) u22 22) u78 78),Z1254,Z1254⟩,⟨(R Z2020 u40 40),(R Z6464 u88 88),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2770,(R (R Z7651 u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z489,Z3883,Z489,Z489⟩,⟨Z1407,(R (R (R Z5187 u14 14) u78 78) u124 124),Z1407,Z1407⟩,⟨(R u43 Z2219 43),(R Z6781 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u62 Z2947 62)⟩,⟨⟨Z724,Z4437,Z724,Z724⟩,⟨(R u87 Z1600 87),Z5659,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2329,(R (R Z7067 u16 16) u64 64),Z2329,Z2329⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3326,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z809,Z4692,Z809,Z809⟩,⟨Z1625,Z5732,Z1625,Z1625⟩,⟨Z2435,(R Z7169 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R Z165 u20 20),Z3575,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z4988 u124 124),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z1870 104),(R Z6236 u16 16),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u113 Z2605 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3773,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1307,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1307,Z1307⟩,⟨(R u104 Z2088 104),Z6620,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨(R u87 Z2817 87),(R Z7762 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4137 u14 14) u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u84 Z1444 84),Z5297,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2241 107),Z6893,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4764 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1678,(R Z5906 u88 88),Z1678,Z1678⟩,⟨(R u49 Z2492 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3635,Z194,Z194⟩,⟨Z1140,Z5042,Z1140,Z1140⟩,⟨Z1943,(R (R Z6292 u16 16) u64 64),Z1943,Z1943⟩,⟨(R u84 Z2667 84),(R Z7393 u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3827,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1341,(R (R Z5153 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6719 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2847,(R Z7847 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z593,(R (R Z4156 u14 14) u78 78),Z593,Z593⟩,⟨Z1504,Z5592,Z1504,Z1504⟩,⟨(R u107 Z2275 107),(R Z6930 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z4858,Z926,Z926⟩,⟨Z1756,(R Z6026 u64 64),Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z7300 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3682,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u87 Z1194 87),(R (R Z5072 u14 14) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u104 Z1983 104),Z6384,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨(R u113 Z2726 113),Z7484,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,(R (R Z5172 u14 14) u78 78),Z1366,Z1366⟩,⟨Z2202,(R Z6766 u16 16),Z2202,Z2202⟩,(R Z2888 u88 88)⟩,⟨⟨Z616,Z4207,Z616,Z616⟩,⟨Z1573,Z5624,Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z7019,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3517,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1017 84),(R (R Z4920 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1818 107),Z6132,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z305,Z3724,Z305,Z305⟩,⟨Z1279,(R (R Z5118 u14 14) u78 78),Z1279,Z1279⟩,⟨(R u104 Z2032 104),(R Z6478 u88 88),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2779,(R Z7680 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z501,(R (R Z3902 u14 14) u78 78),Z501,Z501⟩,⟨Z1411,(R Z5210 u22 22),Z1411,Z1411⟩,⟨(R u43 Z2224 43),Z6813,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u62 Z2959 62)⟩,⟨⟨(R Z748 u16 16),Z4448,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,Z5671,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z7079,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,Z4750,Z813,Z813⟩,⟨(R u30 Z1636 30),Z5770,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7177 u16 16),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩⟩,⟨⟨Z176,Z3601,Z176,Z176⟩,⟨(R u87 Z1070 87),Z5001,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1879,(R (R Z6246 u16 16) u88 88),Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z7374 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3795,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u30 Z1314 30),(R (R Z5140 u14 14) u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u104 Z2092 104),Z6676,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u87 Z2822 87),(R Z7768 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z559,(R (R Z4141 u14 14) u78 78),Z559,Z559⟩,⟨Z1451,Z5309,Z1451,Z1451⟩,⟨(R u43 Z2245 43),Z6902,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4826,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5964,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z7255,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3649,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5058 u14 14) u22 22) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R Z1965 u40 40),Z6312,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2681,(R (R Z7397 u16 16) u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u104 Z386 104),Z3831,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1348,(R (R Z5158 u14 14) u78 78),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6730 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7852 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z603,(R (R Z4166 u14 14) u78 78),Z603,Z603⟩,⟨(R Z1513 u94 94),Z5597,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2298 45),Z6939,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z936,(R (R (R Z4906 u14 14) u22 22) u78 78),Z936,Z936⟩,⟨Z1772,Z6048,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7305 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z276,Z3688,Z276,Z276⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1989,(R Z6404 u88 88),Z1989,Z1989⟩,⟨(R u62 Z2742 62),Z7559,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1385,(R (R Z5177 u14 14) u78 78),Z1385,Z1385⟩,⟨Z2206,(R Z6771 u16 16),Z2206,Z2206⟩,(R u113 Z2921 113)⟩,⟨⟨(R u45 Z633 45),Z4252,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1579,Z5634,Z1579,Z1579⟩,⟨(R u109 Z2321 109),(R Z7036 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1024 84),(R Z4960 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,Z6156,Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z318,Z3739,Z318,Z318⟩,⟨Z1286,(R (R Z5122 u14 14) u78 78),Z1286,Z1286⟩,⟨(R u104 Z2076 104),(R Z6488 u88 88),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2786 u126 126),(R (R Z7687 u64 64) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4005,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1416,Z5247,Z1416,Z1416⟩,⟨(R u107 Z2228 107),(R Z6847 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2992⟩,⟨⟨Z752,Z4520,Z752,Z752⟩,⟨Z1608,Z5686,Z1608,Z1608⟩,⟨(R u109 Z2357 109),(R Z7113 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z823,(R (R Z4756 u14 14) u78 78),Z823,Z823⟩,⟨Z1661,Z5806,Z1661,Z1661⟩,⟨Z2477,(R (R Z7187 u16 16) u64 64),Z2477,Z2477⟩⟩,⟨⟨(R u84 Z181 84),Z3613,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1077,Z5017,Z1077,Z1077⟩,⟨Z1890,(R Z6264 u16 16),Z1890,Z1890⟩,⟨Z2636,(R Z7380 u16 16),Z2636,Z2636⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨(R u30 Z1320 30),(R (R Z5144 u14 14) u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u104 Z2096 104),Z6684,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2830,Z7825,Z2830,Z2830⟩⟩,⟨⟨Z579,(R (R Z4146 u14 14) u78 78),Z579,Z579⟩,⟨Z1466,(R Z5449 u22 22),Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z6918 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3067⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3420,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z905 u20 20) u22 22),Z4834,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1742,Z5976,Z1742,Z1742⟩,⟨(R u113 Z2511 113),(R Z7286 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1186 87),(R (R Z5063 u14 14) u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z1969 u40 40),Z6336,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2708 113),Z7442,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3840,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1355 u94 94),(R (R (R Z5162 u14 14) u78 78) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2176,(R Z6736 u88 88),Z2176,Z2176⟩,(R u104 Z2869 104)⟩,⟨⟨Z607,(R (R Z4172 u14 14) u78 78),Z607,Z607⟩,⟨(R Z1517 u94 94),Z5604,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6974 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 (R u84 Z967 84) 87),(R (R Z4911 u14 14) u78 78),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z1779,Z6092,Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z7316 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z292,Z3712,Z292,Z292⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z5096 u14 14) u22 22) u78 78),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2012,Z6440,Z2012,Z2012⟩,⟨(R u62 Z2751 62),(R Z7632 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z480 u14 14),Z3879,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1389,(R (R Z5182 u14 14) u78 78),Z1389,Z1389⟩,⟨(R u43 Z2213 43),(R Z6776 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z660 109),Z4422,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,Z5642,Z1588,Z1588⟩,⟨(R u109 Z2325 109),(R Z7058 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3238⟩⟩,⟨⟨⟨Z141,Z3550,Z141,Z141⟩,⟨(R u84 Z1031 84),Z4980,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1847,(R Z6170 u16 16),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R Z7343 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3760,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1293,(R (R Z5127 u14 14) u78 78),Z1293,Z1293⟩,⟨(R u104 Z2080 104),Z6508,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2792,Z7725,Z2792,Z2792⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4052 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1423,(R Z5255 u124 124),Z1423,Z1423⟩,⟨(R u107 Z2233 107),Z6876,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2996 u124 124)⟩,⟨⟨Z758,Z4556,Z758,Z758⟩,⟨(R u87 Z1612 87),Z5697,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7136 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3322,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z4592,Z775,Z775⟩,⟨Z1617,Z5718,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7157 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z159,Z3560,Z159,Z159⟩,⟨(R u84 Z1039 84),Z4985,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1863 u40 40),Z6216,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2602 113),(R Z7355 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3765,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1304,(R (R Z5132 u14 14) u78 78),Z1304,Z1304⟩,⟨(R u104 Z2085 104),Z6562,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨(R Z2809 u23 23),(R Z7747 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4130 u14 14) u22 22) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1440,(R Z5265 u124 124),Z1440,Z1440⟩,⟨(R u107 Z2238 107),Z6886,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u43 Z3005 43)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3378,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z828,(R (R Z4761 u14 14) u78 78),Z828,Z828⟩,⟨(R (R Z1675 u88 88) u94 94),Z5856,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2484,Z7200,Z2484,Z2484⟩⟩,⟨⟨(R u84 Z186 84),Z3620,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1127,Z5028,Z1127,Z1127⟩,⟨(R u109 Z1925 109),(R Z6280 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2651 u20 20),(R Z7390 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3823,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1335,(R (R Z5150 u14 14) u78 78),Z1335,Z1335⟩,⟨(R u104 Z2101 104),Z6713,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨Z2840,Z7844,Z2840,Z2840⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4152 u14 14) u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1471 30),Z5589,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2270 107),(R Z6927 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3076⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z922 84),Z4852,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1749,Z6020,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z7296 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3675,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1191 87),(R (R Z5068 u14 14) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u104 Z1980 104),(R Z6356 u88 88),(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨(R u113 Z2719 113),Z7471,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5168 u14 14) u78 78),Z1361,Z1361⟩,⟨Z2199,(R Z6748 u16 16),Z2199,Z2199⟩,(R u104 Z2878 104)⟩,⟨⟨Z613,(R (R Z4188 u14 14) u78 78),Z613,Z613⟩,⟨(R u62 (R u30 Z1532 30) 62),Z5618,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,⟨(R u45 Z2311 45),(R Z7000 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3501,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z979 87),(R (R Z4916 u14 14) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),Z6112,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),(R Z7324 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3719,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1255,(R (R Z5115 u14 14) u78 78),Z1255,Z1255⟩,⟨(R Z2021 u40 40),(R Z6466 u88 88),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2772,(R (R Z7666 u64 64) u88 88),Z2772,Z2772⟩⟩,⟨⟨Z495,Z3884,Z495,Z495⟩,⟨Z1408,(R (R Z5189 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u43 Z2221 43),Z6786,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2950⟩,⟨⟨Z736,Z4438,Z736,Z736⟩,⟨Z1601,Z5662,Z1601,Z1601⟩,⟨(R u45 Z2330 45),Z7068,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z810,Z4720,Z810,Z810⟩,⟨(R u30 Z1626 30),Z5734,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7172 u64 64),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩⟩,⟨⟨Z172,Z3578,Z172,Z172⟩,⟨(R (R Z1064 u22 22) u23 23),Z4992,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z1874 104),(R Z6240 u16 16),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2613 113),(R Z7370 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3774,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u30 Z1308 30),(R (R Z5137 u14 14) u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u104 Z2089 104),(R Z6628 u64 64),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2818,Z7763,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4138 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1445,Z5298,Z1445,Z1445⟩,⟨Z2242,Z6896,Z2242,Z2242⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨Z35,Z3392,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5956,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z7238,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5044 u124 124),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1949,Z6296,Z1949,Z1949⟩,⟨(R u84 Z2670 84),(R (R Z7394 u16 16) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z380,Z3828,Z380,Z380⟩,⟨Z1342,(R (R (R Z5154 u14 14) u78 78) u124 124),Z1342,Z1342⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6723,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2853,(R Z7848 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z594,(R (R Z4160 u14 14) u78 78),Z594,Z594⟩,⟨Z1507,Z5593,Z1507,Z1507⟩,⟨(R u107 Z2277 107),(R (R Z6931 u16 16) u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3463,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z4893,Z927,Z927⟩,⟨Z1768,Z6032,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z7302 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3683,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5089 u14 14) u22 22) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u104 Z1984 104),Z6388,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2731,(R Z7485 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z5173 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2203,(R (R Z6767 u16 16) u88 88),Z2203,Z2203⟩,Z2893⟩,⟨⟨Z617,Z4211,Z617,Z617⟩,⟨Z1575,Z5626,Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z7020,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3226⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3519,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1018 84),Z4931,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u107 Z1819 107),Z6140,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z307,Z3733,Z307,Z307⟩,⟨Z1281,(R (R Z5119 u14 14) u78 78),Z1281,Z1281⟩,⟨Z2038,(R Z6480 u88 88),Z2038,Z2038⟩,⟨(R Z2781 u126 126),(R (R Z7681 u64 64) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z505,(R (R Z3978 u14 14) u78 78),Z505,Z505⟩,⟨Z1412,(R Z5215 u22 22),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R Z6821 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2962⟩,⟨⟨(R Z749 u16 16),Z4480,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,Z5672,Z1605,Z1605⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7102,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z820,(R (R Z4751 u14 14) u78 78),Z820,Z820⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5776 u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z7178 u16 16),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩,⟨⟨(R u84 Z177 84),Z3602,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u87 Z1071 87),Z5007,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z1880 104),(R (R Z6248 u16 16) u88 88),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2626,(R Z7375 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z345 87),Z3799,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,(R (R Z5141 u14 14) u78 78),Z1317,Z1317⟩,⟨(R u104 Z2093 104),Z6677,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R u87 Z2823 87),(R Z7811 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z565,(R (R Z4142 u14 14) u78 78),Z565,Z565⟩,⟨(R u84 Z1453 84),(R Z5431 u22 22),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u43 Z2246 43),Z6910,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4827,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5965 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),(R Z7256 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3652,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1146 u94 94),(R (R Z5060 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z1966 u40 40),Z6320,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u49 Z2682 49),(R Z7427 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u104 Z388 104),Z3833,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1349,(R (R Z5159 u14 14) u78 78),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6732 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨Z604,(R (R Z4167 u14 14) u78 78),Z604,Z604⟩,⟨(R Z1514 u94 94),Z5599,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2299 45),Z6941,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R (R Z4908 u14 14) u78 78),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1774,(R Z6056 u88 88),Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,Z3707,Z283,Z283⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1994,Z6420,Z1994,Z1994⟩,⟨(R u62 Z2745 62),(R Z7587 u64 64),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨Z1386,(R (R Z5178 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u43 Z2210 43),(R Z6772 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 Z634 45),(R Z4324 u22 22),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,Z5637,Z1582,Z1582⟩,⟨(R u109 Z2322 109),Z7051,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1025 84),(R Z4961 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,Z6160,Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3756,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1287,(R (R Z5123 u14 14) u78 78),Z1287,Z1287⟩,⟨(R u104 Z2077 104),(R (R Z6489 u64 64) u88 88),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2787,Z7695,Z2787,Z2787⟩⟩,⟨⟨(R Z510 u78 78),Z4007,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1417,Z5248,Z1417,Z1417⟩,⟨(R u107 Z2229 107),Z6858,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z753,Z4529,Z753,Z753⟩,⟨(R u87 Z1609 87),Z5692,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2360 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3359,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z824 u78 78),(R (R Z4757 u14 14) u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1670,(R Z5815 u124 124),Z1670,Z1670⟩,⟨(R u104 Z2478 104),Z7191,(R u104 Z2478 104),(R u104 Z2478 104)⟩⟩,⟨⟨Z182,Z3614,Z182,Z182⟩,⟨(R u87 Z1082 87),(R Z5018 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),(R Z6268 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,(R Z7381 u16 16),Z2639,Z2639⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1323,(R (R (R Z5145 u14 14) u78 78) u124 124),Z1323,Z1323⟩,⟨(R u104 Z2097 104),Z6692,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u87 Z2831 87),(R Z7826 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4148 u14 14) u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1467 30),(R (R Z5451 u22 22) u124 124),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2250 43),(R (R Z6920 u16 16) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3072⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z4837,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1743,Z5980,Z1743,Z1743⟩,⟨(R u113 Z2512 113),Z7288,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3658,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1187 87),(R (R Z5064 u14 14) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u104 Z1970 104),Z6340,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2712 113),(R Z7443 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3854,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1356 u94 94),(R (R Z5164 u14 14) u78 78),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2177,Z6740,Z2177,Z2177⟩,Z2871⟩,⟨⟨Z608,(R (R Z4176 u14 14) u78 78),Z608,Z608⟩,⟨Z1518,Z5611,Z1518,Z1518⟩,⟨(R u45 Z2307 45),(R Z6975 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3495,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 (R u84 Z968 84) 87),(R (R Z4912 u14 14) u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z1780,Z6094,Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R Z7317 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3713,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z5097 u14 14) u22 22) u78 78),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2015,Z6444,Z2015,Z2015⟩,⟨(R Z2757 u22 22),(R Z7647 u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R Z482 u14 14),Z3880,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1390,(R (R Z5183 u14 14) u78 78),Z1390,Z1390⟩,⟨(R u43 Z2214 43),(R Z6777 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u109 Z663 109),Z4424,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1591,Z5649,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R Z7061 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3239⟩⟩,⟨⟨⟨Z146,Z3551,Z146,Z146⟩,⟨(R u84 Z1035 84),Z4981,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1853,Z6184,Z1853,Z1853⟩,⟨(R u49 Z2578 49),(R Z7345 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3761,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1296,(R (R Z5128 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u104 Z2081 104),Z6524,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2793,(R Z7726 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R u43 Z522 43),(R Z4064 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1425,Z5257,Z1425,Z1425⟩,⟨(R u107 Z2234 107),(R Z6877 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2997 u126 126)⟩,⟨⟨Z762,Z4560,Z762,Z762⟩,⟨(R u87 Z1613 87),Z5704,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7147,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3323,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z776,(R Z4612 u124 124),Z776,Z776⟩,⟨(R u87 Z1618 87),Z5719,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7164,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z162 u20 20),Z3561,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4986,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R u104 Z1864 104),Z6220,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u113 Z2603 113),(R Z7358 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3767,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1305,(R (R Z5133 u14 14) u78 78),Z1305,Z1305⟩,⟨(R u104 Z2086 104),(R Z6568 u64 64),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R Z2810 u23 23),Z7759,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4131 u14 14) u22 22) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u84 Z1441 84),Z5267,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u107 Z2239 107),Z6887,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3007 43)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z829 u78 78),(R (R Z4762 u14 14) u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R Z1676 u88 88),Z5859,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2490 49),(R Z7201 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3632,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1128,Z5029,Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R Z6284 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2661 84),(R (R Z7391 u16 16) u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3825,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1336,(R (R Z5151 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6715 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z7845 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4153 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1475 30),Z5590,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u107 Z2272 107),(R Z6928 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3077 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z923 84),Z4853,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1754,Z6022,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z7297 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3677,Z244,Z244⟩,⟨(R u87 Z1192 87),(R (R Z5069 u14 14) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u104 Z1981 104),Z6364,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R u113 Z2720 113),Z7481,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3862,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1362,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1362,Z1362⟩,⟨Z2200,(R Z6764 u16 16),Z2200,Z2200⟩,(R u104 Z2880 104)⟩,⟨⟨Z614,(R Z4194 u22 22),Z614,Z614⟩,⟨(R u30 (R (R Z1540 u14 14) u22 22) 30),Z5619,(R u30 (R (R Z1540 u14 14) u22 22) 30),(R u30 (R (R Z1540 u14 14) u22 22) 30)⟩,⟨(R u45 Z2312 45),Z7014,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u62 (R u30 Z3178 30) 62)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z980 87),(R (R Z4917 u14 14) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1807,Z6120,Z1807,Z1807⟩,⟨(R u113 Z2550 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3721,Z300,Z300⟩,⟨Z1258,(R (R Z5116 u14 14) u78 78),Z1258,Z1258⟩,⟨Z2022,(R Z6468 u88 88),Z2022,Z2022⟩,⟨Z2773,(R (R Z7672 u64 64) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z499,Z3885,Z499,Z499⟩,⟨Z1409,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1409,Z1409⟩,⟨(R u43 Z2222 43),Z6790,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u62 Z2957 62)⟩,⟨⟨(R Z746 u16 16),Z4440,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,Z5668,Z1602,Z1602⟩,⟨(R u45 Z2331 45),(R Z7070 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3335,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z811,(R (R Z4733 u14 14) u78 78),Z811,Z811⟩,⟨(R u30 Z1627 30),Z5737,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7173 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩⟩,⟨⟨(R u84 Z173 84),Z3579,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4996,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z1875 104),(R Z6244 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2614 113),(R Z7372 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z341,Z3793,Z341,Z341⟩,⟨(R u30 Z1312 30),(R (R Z5138 u14 14) u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u104 Z2090 104),Z6640,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R u87 Z2820 87),Z7764,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4139 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u84 Z1447 84),(R Z5300 u124 124),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2243 43),Z6898,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3394,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4767 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5957,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),Z7246,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5048 u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1962,Z6300,Z1962,Z1962⟩,⟨(R u84 Z2673 84),(R Z7395 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z381,Z3829,Z381,Z381⟩,⟨Z1343,(R (R Z5156 u14 14) u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6724,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7850 u64 64),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z597,(R (R Z4164 u14 14) u78 78),Z597,Z597⟩,⟨Z1509,Z5594,Z1509,Z1509⟩,⟨(R Z2294 u124 124),Z6932,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3464,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z928,Z4900,Z928,Z928⟩,⟨Z1769,Z6036,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z7303 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3684,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5090 u14 14) u22 22) u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u104 Z1985 104),Z6392,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2734,(R Z7488 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z449 65),Z3868,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1383,(R (R Z5174 u14 14) u78 78),Z1383,Z1383⟩,⟨Z2204,(R Z6768 u16 16),Z2204,Z2204⟩,(R u49 Z2902 49)⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨Z1576,Z5628,Z1576,Z1576⟩,⟨(R u109 Z2317 109),(R Z7030 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3229⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3521,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1019 84),Z4933,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u107 Z1827 107),Z6144,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨Z1283,(R (R Z5120 u14 14) u78 78),Z1283,Z1283⟩,⟨Z2041,(R Z6484 u88 88),Z2041,Z2041⟩,⟨(R Z2782 u126 126),(R (R Z7684 u64 64) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z3980 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1413,(R Z5218 u22 22),Z1413,Z1413⟩,⟨(R u107 Z2226 107),(R Z6827 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u62 Z2965 62)⟩,⟨⟨Z750,Z4492,Z750,Z750⟩,⟨(R u87 Z1606 87),Z5673,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7110 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z821,(R (R (R Z4753 u14 14) u22 22) u78 78),Z821,Z821⟩,⟨Z1657,Z5795,Z1657,Z1657⟩,⟨(R u104 Z2475 104),(R Z7180 u16 16),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z178,Z3609,Z178,Z178⟩,⟨(R u87 Z1072 87),Z5013,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z1882 104),(R Z6253 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2628,(R (R Z7376 u16 16) u64 64),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z346 87),Z3800,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u30 Z1318 30),(R (R Z5142 u14 14) u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u104 Z2094 104),Z6680,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨Z2827,(R Z7816 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z568,(R (R Z4144 u14 14) u78 78),Z568,Z568⟩,⟨(R u84 Z1456 84),(R Z5435 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2247 43),Z6915,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3047 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3417,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4829,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5966 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z7277 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3653,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5061 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z1967 u40 40),Z6324,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u49 Z2688 49),(R (R Z7433 u64 64) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z390,Z3835,Z390,Z390⟩,⟨Z1353,(R (R Z5160 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2155,Z6733,Z2155,Z2155⟩,Z2867⟩,⟨⟨Z605,(R (R Z4168 u14 14) u78 78),Z605,Z605⟩,⟨(R Z1515 u94 94),Z5600,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2300 45),Z6943,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z87,Z3489,Z87,Z87⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z4909 u14 14) u78 78),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1775,Z6076,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z285,Z3708,Z285,Z285⟩,⟨Z1221,(R (R (R Z5094 u14 14) u22 22) u78 78),Z1221,Z1221⟩,⟨Z1996,Z6424,Z1996,Z1996⟩,⟨Z2746,(R Z7611 u64 64),Z2746,Z2746⟩⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,⟨Z1387,(R (R Z5179 u14 14) u78 78),Z1387,Z1387⟩,⟨(R u43 Z2211 43),(R Z6774 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z657 109),(R Z4336 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z5638,Z1584,Z1584⟩,⟨(R u109 Z2323 109),(R Z7053 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3546,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R (R Z4963 u22 22) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1840,(R Z6166 u64 64),Z1840,Z1840⟩,⟨(R u113 Z2558 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3758,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1290,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1290,Z1290⟩,⟨(R u104 Z2078 104),(R (R Z6490 u64 64) u88 88),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2789,(R Z7696 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R Z511 u78 78),Z4020,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,Z5251,Z1419,Z1419⟩,⟨(R u107 Z2230 107),(R Z6862 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z755,Z4532,Z755,Z755⟩,⟨Z1610,Z5693,Z1610,Z1610⟩,⟨(R (R Z2381 u78 78) u126 126),Z7126,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z825 u78 78),(R (R Z4758 u14 14) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5822,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u104 Z2479 104),Z7192,(R u104 Z2479 104),(R u104 Z2479 104)⟩⟩,⟨⟨(R u84 Z183 84),Z3616,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u87 Z1083 87),Z5021,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1898 45),(R Z6274 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2642,(R (R Z7382 u16 16) u64 64),Z2642,Z2642⟩⟩,⟨⟨Z356,Z3817,Z356,Z356⟩,⟨(R u30 Z1324 30),(R (R Z5147 u14 14) u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u104 Z2098 104),Z6694,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u87 Z2832 87),Z7828,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4149 u14 14) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1468 30),(R Z5460 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2251 43),(R Z6921 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u20 20),Z4838,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1744,Z6000,Z1744,Z1744⟩,⟨(R u113 Z2513 113),(R Z7292 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3671,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1188 87),(R (R Z5065 u14 14) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u104 Z1972 104),Z6344,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2713 113),Z7451,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3858,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1358 u94 94),(R (R Z5165 u14 14) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2178,Z6743,Z2178,Z2178⟩,(R u104 Z2872 104)⟩,⟨⟨Z609,(R (R (R Z4178 u14 14) u78 78) u124 124),Z609,Z609⟩,⟨(R u30 Z1520 30),(R Z5614 u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u45 Z2308 45),(R (R Z6981 u64 64) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3496,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 (R u84 Z969 84) 87),(R (R Z4913 u14 14) u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z1781,Z6096,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3715,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R (R Z5098 u14 14) u22 22) u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R Z2017 u40 40),(R Z6452 u88 88),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2763,(R Z7648 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z484 u14 14),Z3881,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1397,(R (R (R Z5184 u14 14) u78 78) u124 124),Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2942⟩,⟨⟨(R u109 Z664 109),Z4434,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1594 u23 23),Z5653,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2327 109),(R Z7064 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3241⟩⟩,⟨⟨⟨Z150,Z3553,Z150,Z150⟩,⟨(R (R u84 Z1036 84) u88 88),Z4982,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1858 u40 40),(R Z6188 u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2579 49),(R Z7351 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨Z1299,(R (R Z5129 u14 14) u78 78),Z1299,Z1299⟩,⟨(R u104 Z2082 104),Z6540,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2795,Z7728,Z2795,Z2795⟩⟩,⟨⟨(R u43 Z531 43),Z4076,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1426,Z5258,Z1426,Z1426⟩,⟨(R u107 Z2235 107),(R Z6880 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z772,Z4568,Z772,Z772⟩,⟨Z1614,Z5711,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7151 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3325,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z808,(R Z4684 u124 124),Z808,Z808⟩,⟨Z1621,Z5721,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7166 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z164 u20 20),Z3572,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4987,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u104 Z1869 104),Z6226,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u113 Z2604 113),(R Z7360 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z335,Z3769,Z335,Z335⟩,⟨Z1306,(R (R Z5134 u14 14) u78 78),Z1306,Z1306⟩,⟨(R u104 Z2087 104),Z6604,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2815,Z7761,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4132 u14 14) u22 22) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1442,Z5276,Z1442,Z1442⟩,⟨(R u107 Z2240 107),(R Z6889 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4763 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5861 u124 124),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2491 49),(R Z7236 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3633,Z189,Z189⟩,⟨Z1131,Z5035,Z1131,Z1131⟩,⟨Z1939,(R (R Z6289 u16 16) u64 64),Z1939,Z1939⟩,⟨(R u84 Z2664 84),(R Z7392 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3826,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1337,(R (R Z5152 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6716,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2844,Z7846,Z2844,Z2844⟩⟩,⟨⟨Z592,(R (R Z4154 u14 14) u78 78),Z592,Z592⟩,⟨Z1503,Z5591,Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z6929 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3078 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3460,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z924 84),Z4855,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1755,Z6024,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z7299 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3680,Z247,Z247⟩,⟨(R u87 Z1193 87),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u104 Z1982 104),Z6376,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨(R u113 Z2725 113),(R Z7482 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z5171 u14 14) u78 78),Z1365,Z1365⟩,⟨Z2201,(R Z6765 u16 16),Z2201,Z2201⟩,(R u104 Z2883 104)⟩,⟨⟨Z615,(R Z4196 u22 22),Z615,Z615⟩,⟨Z1572,Z5621,Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z7015 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R (R (R Z4918 u14 14) u78 78) u124 124),Z982,Z982⟩,⟨(R u107 Z1815 107),(R Z6124 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z304,Z3722,Z304,Z304⟩,⟨Z1275,(R (R Z5117 u14 14) u78 78),Z1275,Z1275⟩,⟨(R u104 Z2029 104),(R Z6476 u88 88),(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2776,(R Z7678 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z500,Z3886,Z500,Z500⟩,⟨Z1410,(R Z5209 u22 22),Z1410,Z1410⟩,⟨(R u43 Z2223 43),(R Z6792 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u62 Z2958 62)⟩,⟨⟨(R Z747 u16 16),Z4445,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1603 87),(R Z5669 u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7075,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z812,Z4738,Z812,Z812⟩,⟨Z1630,Z5739,Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7176 u16 16) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u84 Z175 84),Z3598,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1068 u23 23),(R Z4999 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z1876 104),(R (R Z6245 u16 16) u88 88),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2616 113),(R Z7373 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3794,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1313 30),(R (R Z5139 u14 14) u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u104 Z2091 104),Z6648,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2821,(R Z7765 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4140 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u84 Z1450 84),Z5302,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u43 Z2244 43),(R Z6900 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3395,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4802 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5960,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R Z7247 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3641,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1144 u88 88),Z5053,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1964 u40 40),(R Z6304 u88 88),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2675 u124 124),(R (R Z7396 u16 16) u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u104 Z383 104),Z3830,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1347,(R (R Z5157 u14 14) u78 78),Z1347,Z1347⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6728,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7851 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z602,(R (R Z4165 u14 14) u78 78),Z602,Z602⟩,⟨Z1510,(R Z5595 u124 124),Z1510,Z1510⟩,⟨(R u45 Z2297 45),(R Z6934 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3465,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z934,(R (R Z4904 u14 14) u78 78),Z934,Z934⟩,⟨Z1771,Z6044,Z1771,Z1771⟩,⟨Z2522,(R Z7304 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3686,(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5091 u14 14) u22 22) u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1988,(R Z6400 u64 64),Z1988,Z1988⟩,⟨(R u62 Z2736 62),(R (R Z7511 u64 64) u88 88),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨Z1384,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1384,Z1384⟩,⟨Z2205,(R Z6769 u16 16),Z2205,Z2205⟩,Z2916⟩,⟨⟨(R u45 Z631 45),Z4251,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,Z5632,Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z7033 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3522,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1023 84),(R Z4954 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u107 Z1828 107),Z6152,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z315,Z3737,Z315,Z315⟩,⟨Z1284,(R (R Z5121 u14 14) u78 78),Z1284,Z1284⟩,⟨Z2048,(R Z6486 u88 88),Z2048,Z2048⟩,⟨(R Z2784 u126 126),(R (R Z7686 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(R Z3992 u22 22),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1414,Z5241,Z1414,Z1414⟩,⟨(R u107 Z2227 107),(R (R Z6828 u64 64) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2982⟩,⟨⟨Z751,Z4493,Z751,Z751⟩,⟨(R u87 Z1607 87),Z5680,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2356 109),(R Z7111 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z822,(R (R Z4755 u14 14) u78 78),Z822,Z822⟩,⟨Z1658,Z5802,Z1658,Z1658⟩,⟨(R u104 Z2476 104),(R Z7186 u16 16),(R u104 Z2476 104),(R u104 Z2476 104)⟩⟩,⟨⟨(R u84 Z179 84),Z3610,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,Z5015,Z1076,Z1076⟩,⟨Z1887,(R Z6254 u16 16),Z1887,Z1887⟩,⟨Z2633,(R Z7379 u16 16),Z2633,Z2633⟩⟩,⟨⟨Z348,Z3810,Z348,Z348⟩,⟨(R u30 Z1319 30),(R (R Z5143 u14 14) u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u104 Z2095 104),Z6682,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R u87 Z2828 87),(R Z7817 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z573,(R (R Z4145 u14 14) u78 78),Z573,Z573⟩,⟨(R Z1462 u124 124),(R Z5438 u22 22),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2248 43),(R Z6917 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3061⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3418,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z904 u20 20) u22 22),Z4832,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1731,Z5972,Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z7285,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3654,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1185 87),(R (R Z5062 u14 14) u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1968,Z6332,Z1968,Z1968⟩,⟨(R u49 Z2694 49),Z7434,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3837,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1354 u94 94),(R (R Z5161 u14 14) u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2175,Z6734,Z2175,Z2175⟩,Z2868⟩,⟨⟨Z606,(R (R Z4170 u14 14) u78 78),Z606,Z606⟩,⟨(R Z1516 u94 94),Z5601,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2301 45),Z6951,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z88,Z3491,Z88,Z88⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z4910 u14 14) u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1778,Z6084,Z1778,Z1778⟩,⟨(R u49 Z2526 49),(R Z7315 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z5095 u14 14) u22 22) u78 78),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2008,Z6432,Z2008,Z2008⟩,⟨(R u62 Z2748 62),(R Z7626 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z475,Z3878,Z475,Z475⟩,⟨Z1388,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2212 43),(R Z6775 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u109 Z659 109),(R Z4352 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,(R Z5640 u124 124),Z1585,Z1585⟩,⟨(R u109 Z2324 109),(R (R Z7056 u16 16) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3237⟩⟩,⟨⟨⟨Z139,Z3547,Z139,Z139⟩,⟨(R u84 Z1030 84),Z4979,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1841,(R Z6168 u64 64),Z1841,Z1841⟩,⟨Z2575,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R Z324 u23 23),Z3759,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1292,(R (R Z5126 u14 14) u78 78),Z1292,Z1292⟩,⟨(R u104 Z2079 104),(R (R Z6492 u64 64) u88 88),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2790,(R Z7711 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z512,(R (R Z4050 u14 14) u78 78),Z512,Z512⟩,⟨Z1420,Z5252,Z1420,Z1420⟩,⟨(R u107 Z2232 107),Z6875,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z756,Z4533,Z756,Z756⟩,⟨Z1611,(R Z5695 u124 124),Z1611,Z1611⟩,⟨Z2382,Z7135,Z2382,Z2382⟩,(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3373,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z826 u78 78),(R (R Z4759 u14 14) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z5836 u124 124),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨Z2480,Z7195,Z2480,Z2480⟩⟩,⟨⟨(R u84 Z184 84),Z3618,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1088,Z5022,Z1088,Z1088⟩,⟨(R u109 Z1918 109),(R Z6276 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,(R Z7388 u16 16),Z2645,Z2645⟩⟩,⟨⟨Z359,Z3818,Z359,Z359⟩,⟨(R u30 Z1325 30),(R (R Z5148 u14 14) u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u104 Z2099 104),Z6696,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u87 Z2833 87),(R Z7829 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4150 u14 14) u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1469 30),(R Z5494 u22 22),(R u30 Z1469 30),(R u30 Z1469 30)⟩,⟨(R u43 Z2252 43),(R Z6922 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3074 u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z920 84),Z4848,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1745,Z6012,Z1745,Z1745⟩,⟨(R u113 Z2514 113),(R Z7293 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3672,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1189 87),(R (R Z5066 u14 14) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u104 Z1973 104),(R Z6348 u64 64),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R u113 Z2714 113),(R Z7467 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z406,Z3859,Z406,Z406⟩,⟨(R Z1359 u94 94),(R (R Z5166 u14 14) u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2179,Z6745,Z2179,Z2179⟩,(R u104 Z2874 104)⟩,⟨⟨Z610,(R (R (R Z4180 u14 14) u78 78) u124 124),Z610,Z610⟩,⟨(R u62 (R u30 Z1523 30) 62),Z5616,(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,⟨(R u45 Z2309 45),Z6990,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3153 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3498,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z970 84),(R (R Z4914 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1782,(R Z6100 u64 64),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3716,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1226 u20 20) u23 23),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨(R Z2018 u40 40),(R Z6456 u88 88),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2764,(R Z7650 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,⟨Z1401,(R (R Z5186 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u43 Z2218 43),Z6779,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2946⟩,⟨⟨(R Z665 u78 78),Z4436,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1599,Z5656,Z1599,Z1599⟩,⟨(R u109 Z2328 109),(R Z7066 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3242⟩⟩,⟨⟨⟨Z152,Z3555,Z152,Z152⟩,⟨(R (R u84 Z1037 84) u88 88),Z4983,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1859 u40 40),Z6194,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2588 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3763,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1301,(R (R Z5130 u14 14) u78 78),Z1301,Z1301⟩,⟨(R u104 Z2083 104),Z6549,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2801,(R Z7732 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4124 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1429,Z5261,Z1429,Z1429⟩,⟨(R u107 Z2236 107),(R Z6883 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2999⟩,⟨⟨Z773,Z4576,Z773,Z773⟩,⟨(R u87 Z1615 87),Z5716,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7153,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3317⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41884 ok41884)
