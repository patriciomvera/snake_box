import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s27092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 16912769148) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866527) (lf 123157382692916) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980386013) (lf 129751902421006) (lf 16980386013) (lf 16980386013))) (node (node (lf 79791760605869320014209030) (lf 3506497) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766215) (lf 7822194189957278826520) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 9371900865823608832078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 16375513136) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3391869) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130303739125901) (lf 918844280247222300) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135037413930598572)) (node (node (lf 29139004497941) (lf 1008913530189774888) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 954855485616947240) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023635) (lf 1044957721445335096) (lf 2023635) (lf 2023635)) (lf 15638143161))) (node (node (node (lf 7158066364012550996100) (lf 3440925) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357615255) (lf 711647910256951312) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 113262180548666) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 1310768) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261243017) (lf 3457359) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727649128485) (lf 9371783742546483036184) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772246155) (lf 1004380791356112904) (lf 15772246155) (lf 15772246155)) (node (lf 16040911047) (lf 130857722298476) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 13087408144) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040386703) (lf 8264898036627138740254) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 127558315409512) (lf 123709085573321) (lf 123709085573321)) (lf 1990771)) (node (node (lf 117110136283269) (lf 1144021519816441908) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544570687526) (lf 123156577386536) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 15101272277) (lf 15839518828) (lf 15101272277) (lf 15101272277)) (lf 17114816699))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 1008894837821472912) (lf 102264245534736) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5302198343) (lf 13690830912) (lf 5302198343) (lf 5302198343)) (node (lf 942147) (lf 93469494558756) (lf 942147) (lf 942147))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 9371954879332323426328) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 1044957718224109576) (lf 130305886871749) (lf 130305886871749)) (lf 128108474212521)) (node (node (lf 26939175837705) (lf 10201096216) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 7822257243650597011486) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1004396186532397094) (lf 1745107) (lf 1745107)) (lf 16980549875)) (node (node (lf 711652314142883974) (lf 116561319460928) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622761) (lf 7822338316140471222316) (lf 12416622761) (lf 12416622761)) (node (lf 1007691) (lf 6567779555349635563528) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550))) (node (node (node (lf 11208302727) (lf 3227955) (lf 11208302727) (lf 11208302727)) (node (lf 99517413531813) (lf 756688302966538264) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 8265069196502723313736) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 97867675353126) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 80999653353768227677749252) (lf 3195245) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758539) (lf 1134999473395925020) (lf 12550758539) (lf 12550758539)) (node (lf 61028331806791) (lf 1099000914021089292) (lf 61028331806791) (lf 61028331806791)) (lf 16040943787)) (node (node (lf 720655664502898824) (lf 1597468) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 123155906297886) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 1004417077522071594) (lf 729159) (lf 729159)) (lf 8523800679)) (node (node (lf 119309428007049) (lf 1008922875703066708) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998013082) (lf 9371783757939645825076) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1663131) (lf 129751499767816) (lf 1663131) (lf 1663131)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3522833) (lf 1106053) (lf 1106053)) (node (lf 51129237020685) (lf 17046683715) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669808) (lf 139650057355316) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 97866467393556) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 110510650499207) (lf 3195205) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786663461) (lf 6862999526919656341528) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 123159530176596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 129754318340146) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204103) (lf 3539325) (lf 17043571204103) (lf 17043571204103)) (node (lf 1062944631225090188) (lf 13825064988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 950363984912433172) (lf 44535523155985) (lf 44535523155985)) (lf 1957999)) (node (node (lf 29139004465157) (lf 1008900885470511148) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 7527172394363048755240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826967) (lf 14161526846) (lf 1826967) (lf 1826967)) (lf 8389615731))) (node (node (node (lf 2483101701) (lf 3408159) (lf 2483101701) (lf 2483101701)) (node (lf 8191075032088930599054) (lf 7527028265980833103888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 9371900854828492554298) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 936849888300892216) (lf 15101304993) (lf 15101304993))) (node (node (lf 7379454317793297612932) (lf 3424597) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339370061833) (lf 1143997876692058136) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551710789) (lf 1004392885984198664) (lf 59928551710789) (lf 59928551710789)) (lf 9076870068535266164902)) (node (node (lf 10671480967) (lf 774708756306296856) (lf 10671480967) (lf 10671480967)) (node (lf 130853293572238) (lf 6641602572536254922782) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724066449) (lf 122606552743972) (lf 114912724066449) (lf 114912724066449)) (lf 16577880243)) (node (node (lf 954862087049461892) (lf 954865386523361338) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544167936022) (lf 139649252048936) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 15101272265) (lf 16376389748) (lf 15101272265) (lf 15101272265)) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3195179) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 927820693310537744) (lf 352291) (lf 352291)) (node (lf 5302181895) (lf 1144027563506122816) (lf 5302181895) (lf 5302181895)) (node (lf 1990885) (lf 1044925280483147812) (lf 1990885) (lf 1990885))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 1044928033423917192) (lf 756691601501437980) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306960662733) (lf 1004380791624548364) (lf 130306960662733) (lf 130306960662733)) (lf 7449976939)) (node (node (lf 10035389073414974177288) (lf 107213658325020) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 918821190502973470) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1744981) (lf 1004403883113906214) (lf 1744981) (lf 1744981)) (lf 139104664576181)) (node (node (lf 10330573011789929414664) (lf 548928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 9371873825534146887724) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 6789149491433807593480) (lf 1827037) (lf 1827037)) (lf 17114816703))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 125906229469349) (lf 10200776728) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485861384) (lf 123158724870216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 8560118003799113007142) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017453136398098436) (lf 3162479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 26941055131685) (lf 837768490630152220) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465414) (lf 950350790370050062) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 68726792478797)) (node (node (lf 1204243) (lf 837759151492251678) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 94569274638376) (lf 64325255864357) (lf 64325255864357)) (node (lf 679959) (lf 122607894986800) (lf 679959) (lf 679959)) (lf 2089207)) (node (node (lf 7969822186296669536392) (lf 14228414548) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592315) (lf 12080119860) (lf 4362592315) (lf 4362592315)) (node (lf 6510321749) (lf 90169349013516) (lf 6510321749) (lf 6510321749)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3326229) (lf 1597573) (lf 1597573)) (node (lf 1279072873654468620) (lf 83572547584016) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1441187619047669808) (lf 1008908577555349562) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 747687708834709540) (lf 1040479) (lf 1040479))) (node (node (lf 84122371432581) (lf 3342661) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061863) (lf 98966247473176) (lf 31339370061863) (lf 31339370061863)) (node (lf 7181295691) (lf 139652204838996) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 127555697705016) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819194023) (lf 15033171996) (lf 12819194023) (lf 12819194023)) (node (lf 53331750395977) (lf 122606687879206) (lf 53331750395977) (lf 53331750395977)) (lf 1648378493627318350)) (node (node (lf 83418980840614172431630340) (lf 1144021519279570988) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825623079) (lf 112161460944936) (lf 3825623079) (lf 3825623079)) (node (lf 9076798002143725928598) (lf 14966882372) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523833451))) (node (node (node (lf 4630618117) (lf 3522847) (lf 4630618117) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 9371702673355143708688) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 138550948364346) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 16375873652) (lf 843877) (lf 843877))) (node (node (lf 1006739467) (lf 3424599) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335525) (lf 7822347312344609701912) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625501773) (lf 122604673695752) (lf 59929625501773) (lf 59929625501773)) (lf 13282128667113555558440)) (node (node (lf 7600770206283894702214) (lf 837759151089598488) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 9297933719155262193694) (lf 26941055115281) (lf 26941055115281)) (node (lf 8265082710607389065360) (lf 14161313828) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 68727329415253)) (node (node (lf 204823) (lf 12483584058) (lf 204823) (lf 204823)) (node (lf 3825639449) (lf 8264979109117012951084) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1062972120760156228) (lf 14564270233) (lf 14564270233)) (lf 1711436586065690716))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 1144030862041055296) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 10994520700901422022666) (lf 10603446300) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886822541) (lf 1004393985764278284) (lf 130305886822541) (lf 130305886822541)) (lf 7449960491)) (node (node (lf 114908697059469) (lf 116553869975580) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089973376486105250) (lf 1144001175226941470) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 102762974726248130400632852) (lf 1004407181648838694) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 10330573028832560971784) (lf 954873085252239432) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11585104751532957843482) (lf 123156845821996) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810587) (lf 1044909887320358920) (lf 1810587) (lf 1810587)) (lf 9408965512754617893054))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 22541666164743) (lf 22541666164743)) (node (lf 125906229436549) (lf 86871619387416) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 129753781469226) (lf 7315693605) (lf 7315693605))) (node (node (lf 95117487743109) (lf 3178869) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 102258876825628) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 14161133582) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127639757)) (node (node (lf 12013707411) (lf 10940039198) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 837761893963087912) (lf 101716973740197) (lf 101716973740197)) (node (lf 974871) (lf 127558314950704) (lf 974871) (lf 974871)) (lf 2023657)) (node (node (lf 2080612379) (lf 1135023667417153620) (lf 2080612379) (lf 2080612379)) (node (lf 8523358271) (lf 112162266251316) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 101164465455116) (lf 6241820749) (lf 6241820749)) (lf 3227913)))) (node (node (node (node (lf 1204363) (lf 3473689) (lf 1204363) (lf 1204363)) (node (lf 10551960965571011592206) (lf 9663905808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 109963645616186) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 828753601639153702) (lf 2089183) (lf 2089183))) (node (node (lf 110511187370117) (lf 3375437) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999399) (lf 7822257240352062128152) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772262603) (lf 139654889193596) (lf 15772262603) (lf 15772262603)) (node (lf 16040927463) (lf 134153170223166) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 79169333723152) (lf 9731956875) (lf 9731956875)) (node (lf 16040583339) (lf 756691603112132638) (lf 16040583339) (lf 16040583339)) (node (lf 12396644407632368042000) (lf 1310803) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17114718439)) (node (node (lf 117110136283283) (lf 1008905283517022260) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228325399) (lf 9371873823335123632168) (lf 4228325399) (lf 4228325399)) (node (lf 5973385241) (lf 15571083368) (lf 5973385241) (lf 5973385241)) (lf 16980599019))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 123705863905425) (lf 9371720687753653223440) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412634141899923931268) (lf 954873077803057216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 6567788577942053109796) (lf 876647) (lf 876647))) (node (node (lf 2885902347) (lf 3539291) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160359) (lf 9298113859841822457880) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344237589254090412032012) (lf 14161084424) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15638257833)) (node (node (lf 44531361898509) (lf 918841536568459288) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369129474381414440) (lf 8264952079822667284510) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1728595) (lf 1044951123033391140) (lf 1728595) (lf 1728595)) (lf 68727329169461)) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 35737953542185) (lf 11543248940) (lf 35737953542185) (lf 35737953542185)) (node (lf 761883) (lf 1071986467847127148) (lf 761883) (lf 761883)) (lf 2089087))) (node (node (node (lf 2617368583) (lf 3309873) (lf 2617368583) (lf 2617368583)) (node (lf 88255274414894044227608610) (lf 123154966773776) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 16912449600) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 828753594659766310) (lf 1925315) (lf 1925315))) (node (node (lf 24740957921293) (lf 3228009) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550774955) (lf 92363272028188) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 1004410478438940684) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726091)) (node (node (lf 88520417976457) (lf 123158389325852) (lf 88520417976457) (lf 88520417976457)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 122606955397162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104664330421)) (node (node (lf 88520954912905) (lf 1144024269602144328) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 7822257255745224917044) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 8560117987306438590472) (lf 1728715) (lf 1728715)) (lf 17047716064))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 8264898033328603856920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668971721) (lf 138552156323916) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 13153894448) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416781) (lf 112155286831132) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092566125297862) (lf 1044957718626762766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104127590573)) (node (node (lf 46730922074131) (lf 837761900606865448) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573477) (lf 9297996775047603634216) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 1071972721737187378) (lf 1777863) (lf 1777863)) (lf 2007225)) (node (node (lf 3959676955) (lf 15033983072) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 8265096207105371308084) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241755165) (lf 134149814779916) (lf 6241755165) (lf 6241755165)) (lf 3195149))))) (node (node (node (node (node (lf 90117) (lf 3244303) (lf 90117) (lf 90117)) (node (lf 12550627467) (lf 16913031292) (lf 12550627467) (lf 12550627467)) (node (lf 17114325151) (lf 9298167918430513791028) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 10738630676) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869320014209028) (lf 3522881) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15503532199) (lf 8264916047727113371672) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 123159127523406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 1044949469739221040) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130303739076749) (lf 13422362652) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 950360686377500692) (lf 1712209) (lf 1712209)) (lf 1067481769849749676)) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 828761849185206420) (lf 1008898681950699560) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728663) (lf 1062965522885083192) (lf 1728663) (lf 1728663)) (lf 1108019664322756792))) (node (node (node (lf 1089541) (lf 3490077) (lf 1089541) (lf 1089541)) (node (lf 88521357615247) (lf 86871082516496) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 8265096210403906191418) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 104464342564912) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 6198790635083801870468) (lf 3293521) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31338833158153) (lf 954846689523925016) (lf 31338833158153) (lf 31338833158153)) (node (lf 8634004080183119200394) (lf 950340894362599432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 134156257230956) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 1144021517400522768) (lf 13892722831) (lf 13892722831)) (node (lf 16040583311) (lf 92369580261406) (lf 16040583311) (lf 16040583311)) (node (lf 114912858284177) (lf 950350791846445092) (lf 114912858284177) (lf 114912858284177)) (lf 7852679219)) (node (node (lf 810731505810817156) (lf 102265520652346) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544570687510) (lf 9298167911833444024360) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 14564368585) (lf 15973638254) (lf 14564368585) (lf 14564368585)) (lf 16846315707))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 123156108083344) (lf 9371783738148436525072) (lf 123156108083344) (lf 123156108083344)) (node (lf 6912811079) (lf 1135019264605519936) (lf 6912811079) (lf 6912811079)) (node (lf 106994141370981130044981282) (lf 828752495148138532) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 138548666662936) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 1062965519663857672) (lf 112713566560397) (lf 112713566560397)) (lf 15638012073)) (node (node (lf 44531361882121) (lf 13087473688) (lf 44531361882121) (lf 44531361882121)) (node (lf 3959857203) (lf 102265185058846) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 122606686961702) (lf 1728707) (lf 1728707)) (lf 16443662549)) (node (node (lf 1253401) (lf 123158389325888) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 8265060173910305767468) (lf 12416622745) (lf 12416622745)) (node (lf 614427) (lf 90169080578056) (lf 614427) (lf 614427)) (lf 115457101795695841518534718))) (node (node (node (lf 13355786375) (lf 3277107) (lf 13355786375) (lf 13355786375)) (node (lf 95119098552453) (lf 774702701744455704) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 113263120072776) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 8560090982201348735014) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772115115) (lf 11543085084) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 122606285078542) (lf 61028331806735) (lf 61028331806735)) (lf 15772246187)) (node (node (lf 936828446616682632) (lf 138551552344092) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412517) (lf 9371954882630858309662) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 1044957720505810986) (lf 974937) (lf 974937)) (lf 1040503)) (node (node (lf 6789122479188201341064) (lf 1008922871206674499) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126002723126591642) (lf 918833285130879028) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 81373255860236) (lf 2056347) (lf 2056347)) (lf 3260675)))) (node (node (node (node (lf 1138821) (lf 3178773) (lf 1138821) (lf 1138821)) (node (lf 1279038238836817932) (lf 17047249022) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 9372080995515052818484) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826911) (lf 101165002326036) (lf 1826911) (lf 1826911))) (node (node (lf 92919001325703) (lf 3227973) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 810731500105793560) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443753096) (lf 9298167936022699835476) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 104465953177656) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789811215) (lf 3359103) (lf 43432789811215) (lf 43432789811215)) (node (lf 129753983303820) (lf 14227767324) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412361) (lf 1044957719029415956) (lf 53331750412361) (lf 53331750412361)) (lf 69826438324303)) (node (node (lf 46731190509573) (lf 11544059948) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 109962437656616) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 12751462462) (lf 2023623) (lf 2023623)) (lf 8389615723))) (node (node (node (lf 4630585349) (lf 3440927) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 7600815242275805528080) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 123157785346106) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272225) (lf 1044936279357980728) (lf 15101272225) (lf 15101272225))) (node (node (lf 7379454317793767399558) (lf 3490133) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57728186064937) (lf 7822320290746845429784) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 950350789967396872) (lf 59928551710733) (lf 59928551710733)) (lf 1908841)) (node (node (lf 113810124955783) (lf 878296495538143256) (lf 113810124955783) (lf 113810124955783)) (node (lf 130854635782286) (lf 7822194193255813709854) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085556881) (lf 950357388916310052) (lf 123709085556881) (lf 123709085556881)) (lf 16846315699)) (node (node (lf 954862087250813060) (lf 954870335869190202) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515577) (lf 7822230229749414133804) (lf 1515577) (lf 1515577)) (node (lf 1843417) (lf 936853181668393022) (lf 1843417) (lf 1843417)) (lf 68727732084845))) (node (node (node (lf 13221798021) (lf 3244331) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 9664200720) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 1008922871206674496) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 8560090981101837107236) (lf 1876163) (lf 1876163))) (node (node (lf 11476885643) (lf 3162467) (lf 11476885643) (lf 11476885643)) (node (lf 1044936279962468488) (lf 774706000279355420) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 121510062301325) (lf 1004384090159480844) (lf 121510062301325) (lf 121510062301325)) (lf 7315742795)) (node (node (lf 10035389090457605750796) (lf 107213926793244) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816485367955) (lf 927828389891932190) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135043605) (lf 14161330214) (lf 64327135043605) (lf 64327135043605)) (lf 134706483601589)) (node (node (lf 10330573028832560988180) (lf 1597504) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 32439015923739) (lf 8265096202707324796972) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810643) (lf 8560036922513145774088) (lf 1810643) (lf 1810643)) (lf 17114783983))) (node (node (node (lf 13356032135) (lf 3359031) (lf 13356032135) (lf 13356032135)) (node (lf 99517413499013) (lf 6346391613663047041048) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 9371954905720602493000) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 129753513033766) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 954862082686615580) (lf 26941055131661) (lf 26941055131661)) (node (lf 100948774286038799349235726) (lf 1004393985898496014) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 68726792429645)) (node (node (lf 3422724115) (lf 878304192522305566) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 7822230227550390878248) (lf 64325255864341) (lf 64325255864341)) (node (lf 778263) (lf 679984) (lf 778263) (lf 778263)) (lf 2023655)) (node (node (lf 7969822190145161576584) (lf 14227767363) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244511) (lf 1144013269854847028) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 93467883945996) (lf 6510321741) (lf 6510321741)) (lf 3547567)))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 1138823) (lf 1138823)) (node (lf 10478164980977407000588) (lf 756683904920027152) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 12482773050) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 828752502127525924) (lf 778271) (lf 778271))) (node (node (lf 92918464454789) (lf 3424585) (lf 92918464454789) (lf 92918464454789)) (node (lf 26940786663433) (lf 9297969744653746339864) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214667) (lf 9372081013107238862932) (lf 5302214667) (lf 5302214667)) (node (lf 7449927751) (lf 129754720993336) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11476983951) (lf 16912449564) (lf 11476983951) (lf 11476983951)) (node (lf 44535388905489) (lf 122606956314666) (lf 44535388905489) (lf 44535388905489)) (lf 1648386740300103758)) (node (node (lf 83418980840616371454885892) (lf 837768497676632116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825623063) (lf 9371864816135868874792) (lf 3825623063) (lf 3825623063)) (node (lf 1777753) (lf 14161674320) (lf 1777753) (lf 1777753)) (lf 8523833403))) (node (node (node (lf 2483200005) (lf 3178789) (lf 2483200005) (lf 2483200005)) (node (lf 88521357598865) (lf 6862963493724590800912) (lf 88521357598865) (lf 88521357598865)) (node (lf 117111747289221) (lf 139650460008506) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 936853186835775550) (lf 876645) (lf 876645))) (node (node (lf 2885787659) (lf 3359067) (lf 2885787659) (lf 2885787659)) (node (lf 92919941079177) (lf 113259898847256) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162573) (lf 950357387037261832) (lf 59928820162573) (lf 59928820162573)) (lf 1621353597059530792)) (node (node (lf 1187857) (lf 89620398735384) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 9371720695450234617886) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 14966620196) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 68727329415221)) (node (node (lf 2080563219) (lf 12482797626) (lf 2080563219) (lf 2080563219)) (node (lf 4362543145) (lf 102266124582956) (lf 4362543145) (lf 4362543145)) (node (lf 1777817) (lf 1062977070374420584) (lf 1777817) (lf 1777817)) (lf 1711436585663037532))) (node (node (node (lf 2617319431) (lf 3178801) (lf 2617319431) (lf 2617319431)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 15033172032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 127554355527716) (lf 1892547) (lf 1892547))) (node (node (lf 15944059559947) (lf 3342691) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380184383522) (lf 1134993975837704220) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8707854109071898132676) (lf 1004396184787566604) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7181262891)) (node (node (lf 88520417992841) (lf 116559171977244) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089970077883973778) (lf 109961766567966) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 1004417077253636134) (lf 134704470204565) (lf 134704470204565)) (lf 16443547829)) (node (node (lf 88520954929301) (lf 13423370312) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104749883086422042) (lf 9371954890327439704108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827019) (lf 8560090965708674318344) (lf 1827019) (lf 1827019)) (lf 2089213))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 13745036271621) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 9297870665461944008728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455598217) (lf 123158993305676) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 12348489776) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787525) (lf 3228021) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403964941) (lf 12482723868) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 14966439950) (lf 131405666967695) (lf 131405666967695)) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 13087522846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 7600896320263237877800) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038938879508502) (lf 130856849883184) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023609)) (node (node (lf 3959660571) (lf 1144030864524427348) (lf 3959660571) (lf 3959660571)) (node (lf 69823350956063) (lf 9371864822732938641460) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389369941) (lf 107761535320076) (lf 8389369941) (lf 8389369941)) (lf 3293449)))) (node (node (node (node (lf 1597579) (lf 3522841) (lf 1597579) (lf 1597579)) (node (lf 10551960982613777399830) (lf 6198817656675055681552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 9371846811632964010042) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 11141382182) (lf 1826975) (lf 1826975))) (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241161) (lf 8264979098121896673304) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 122605076635662) (lf 13758980235) (lf 13758980235)) (node (lf 16577798375) (lf 129755526299716) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 878288798419763216) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419471) (lf 7527028273677414498334) (lf 16040419471) (lf 16040419471)) (node (lf 114912858317001) (lf 1728672) (lf 114912858317001) (lf 114912858317001)) (lf 16040911055)) (node (node (lf 99516071190661) (lf 1008913530995081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 7986470969) (lf 116559507521576) (lf 7986470969) (lf 7986470969)) (node (lf 6510288969) (lf 15838576723) (lf 6510288969) (lf 6510288969)) (lf 16980598971))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 88521290481808) (lf 98965710602256) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412670170696942895236) (lf 13422362688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 6789149506826970382372) (lf 942183) (lf 942183))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 128104447402121) (lf 9371900836136794882072) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 14966390792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 128108608430249)) (node (node (lf 26939175854089) (lf 954870333587488792) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 98966650126366) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 696403) (lf 1044957720103157796) (lf 696403) (lf 696403)) (lf 13724936101522781798452)) (node (node (lf 10268893319) (lf 109964249595968) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 1144008871808335916) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1099008066416705644) (lf 680011) (lf 680011)) (lf 14093884496544902529118))) (node (node (node (lf 4765048839) (lf 3326257) (lf 4765048839) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 9371954874934276915216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 17046683712) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 11140464678) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234443) (lf 954855485616750620) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 950373879980359692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906726059)) (node (node (lf 114908697043081) (lf 286748) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579237) (lf 113260301500446) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 14161362986) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 134705544077493)) (node (node (lf 101715631349909) (lf 13691805772) (lf 101715631349909) (lf 101715631349909)) (node (lf 855786745484361882) (lf 8264979113515059462196) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056403) (lf 104462731952136) (lf 2056403) (lf 2056403)) (lf 3162371))) (node (node (node (lf 79790579942186610048679940) (lf 3375425) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 92369177608216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013001) (lf 139651667968076) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443580645) (lf 13959299120) (lf 16443580645) (lf 16443580645))) (node (node (lf 918813498284261508) (lf 3187075) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926403915789) (lf 116553870213148) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 1062972117136277518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 107213658521640) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573461) (lf 9371783751342576058408) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 14161477688) (lf 2023641) (lf 2023641)) (lf 1908953)) (node (node (lf 10671579283) (lf 1135030264486920288) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 116560312827956) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 7674701295563557027852) (lf 8389369885) (lf 8389369885)) (lf 3244301))))) (node (node (node (node (node (lf 90119) (lf 3293455) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 17046683683) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044446) (lf 9371954894725486215220) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353237) (lf 90169885884436) (lf 16980353237) (lf 16980353237))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035920284480454790) (lf 94568200896536) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560226109437932765320) (lf 138552290541646) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 101167015591986) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3441021) (lf 1171471) (lf 1171471)) (node (lf 95119165653132) (lf 954875276826345500) (lf 95119165653132) (lf 95119165653132)) (node (lf 44535523156041) (lf 14161182740) (lf 44535523156041) (lf 44535523156041)) (lf 1135037413930401964)) (node (node (lf 46730922074117) (lf 1144021519011135528) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098979476296319140) (lf 11274813480) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1827015) (lf 1071972722139840568) (lf 1827015) (lf 1827015)) (lf 2056315))) (node (node (node (lf 872488965) (lf 3522845) (lf 872488965) (lf 872488965)) (node (lf 88521357582479) (lf 9371657637358869921808) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115941660810297348) (lf 116560715481146) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 11946688562) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 7379382255801213173892) (lf 3375445) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999397) (lf 1008889885857677336) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 1004384089891045384) (lf 1679437) (lf 1679437)) (lf 16577781927)) (node (node (lf 10671480971) (lf 107212584484888) (lf 10671480971) (lf 10671480971)) (node (lf 104465014505614) (lf 9297915704756752678942) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085573265) (lf 1004393987374891044) (lf 123709085573265) (lf 123709085573265)) (lf 16577896691)) (node (node (lf 954846693886673028) (lf 107214866481210) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512781245633052694) (lf 9371954888128416448552) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1777877) (lf 15973736558) (lf 1777877) (lf 1777877)) (lf 16846250171))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 900799095143661584) (lf 303139) (lf 303139)) (node (lf 4899528711) (lf 1144026463994478656) (lf 4899528711) (lf 4899528711)) (node (lf 1892581) (lf 11006246948) (lf 1892581) (lf 1892581))) (node (node (lf 10403045515) (lf 3490145) (lf 10403045515) (lf 10403045515)) (node (lf 828755251310133384) (lf 139648178307096) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130306155323589) (lf 1062972116733624328) (lf 130306155323589) (lf 130306155323589)) (lf 1049465172316979368)) (node (node (lf 44533509398541) (lf 1135014318682636312) (lf 44533509398541) (lf 44533509398541)) (node (lf 3557187603) (lf 9297996769550045495326) (lf 3557187603) (lf 3557187603)) (node (lf 1990867) (lf 950357389050527782) (lf 1990867) (lf 1990867)) (lf 16443662517)) (node (node (lf 31337759285257) (lf 524323) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 112161729380396) (lf 12416524441) (lf 12416524441)) (node (lf 1007643) (lf 747672308155727880) (lf 1007643) (lf 1007643)) (lf 17114816759))) (node (node (node (lf 11208351879) (lf 3309875) (lf 11208351879) (lf 11208351879)) (node (lf 125905692598437) (lf 810731499300290584) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485877828) (lf 116561655005256) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315726437) (lf 101166210285606) (lf 7315726437) (lf 7315726437))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 1135001672419213340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 61028197556239) (lf 950349690858405902) (lf 61028197556239) (lf 61028197556239)) (lf 9224444023324234301610)) (node (node (lf 936836693155233932) (lf 139651063988252) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 64324987412501) (lf 138549069316126) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 1071979318270083114) (lf 729111) (lf 729111)) (lf 974951)) (node (node (lf 7969714099905612644488) (lf 1008922877850550356) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 954862082686713908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956932425629850) (lf 10738565132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 1144052856904466556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028280) (lf 900822184887844922) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 104463537258516) (lf 794719) (lf 794719))) (node (node (lf 110511187370119) (lf 3260741) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 7822230218754297856024) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9371954912317672259668) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 107764488110136) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3383707) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062944631225090188) (lf 1135023662652096540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523123217) (lf 1062972117538930708) (lf 44535523123217) (lf 44535523123217)) (lf 69826438291535)) (node (node (lf 46732801187861) (lf 13087637548) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 7822338313941447966760) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1630359) (lf 14966833214) (lf 1630359) (lf 1630359)) (lf 8389615675))) (node (node (node (lf 1409392645) (lf 3473695) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627843104910) (lf 8264898028930557345808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 9298167921729048674362) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101206689) (lf 12751994942) (lf 15101206689) (lf 15101206689))) (node (node (lf 7379454317793767399556) (lf 3539285) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 57727649128457) (lf 109961363914776) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 1004393985495842824) (lf 59928820162629) (lf 59928820162629)) (lf 1621353597059760168)) (node (node (lf 13892706439) (lf 810737553325326360) (lf 13892706439) (lf 13892706439)) (node (lf 130854635749518) (lf 8264916051025648255006) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085524113) (lf 950360687451242532) (lf 123709085524113) (lf 123709085524113)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 98967589650476) (lf 4362543157) (lf 4362543157)) (node (lf 15101272217) (lf 1062965523287736382) (lf 15101272217) (lf 15101272217)) (lf 1711436586065756268))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 1134986279256588304) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 14227767360) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 101166076067876) (lf 1876131) (lf 1876131))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 1044936279962452104) (lf 837756396002066460) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306155323533) (lf 122606285062156) (lf 130306155323533) (lf 130306155323533)) (lf 7315742763)) (node (node (lf 79724190736521) (lf 107214463729692) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213615283) (lf 1008893184392560670) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 14966636582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16980549845)) (node (node (lf 84628054252196339615170568) (lf 139648916504640) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 67623924949035) (lf 116559775957036) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810635) (lf 828737101985349640) (lf 1810635) (lf 1810635)) (lf 17114783935))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125906229502117) (lf 711652308303462424) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 139651399532616) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 8560226090190170095654) (lf 7852630117) (lf 7852630117))) (node (node (lf 112709673787531) (lf 3342703) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926672416811) (lf 1008905279020367900) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 122605076348942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 68726792233005)) (node (node (lf 10134659219) (lf 107212987432990) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 8264952085320225423400) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 1826864) (lf 974919) (lf 974919)) (lf 17114783987)) (node (node (lf 7969822190145161560200) (lf 14228676692) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823350956091) (lf 109963242962996) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 9395634188) (lf 8389402717) (lf 8389402717)) (lf 3178761)))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 1279072873654419468) (lf 774698303697944592) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 565315) (lf 1144016568389730362) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 11007164452) (lf 1843423) (lf 1843423))) (node (node (lf 110510650499205) (lf 3539273) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128487) (lf 9371756720948718764056) (lf 57727649128487) (lf 57727649128487)) (node (lf 99740291179273090748661770) (lf 138553498501216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449927719) (lf 114361960628286) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593097067841052682) (lf 3506559) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040419495) (lf 17046683676) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395921) (lf 14966587440) (lf 53331750395921) (lf 53331750395921)) (lf 1648386740300070990)) (node (node (lf 99516071190675) (lf 98966985769012) (lf 99516071190675) (lf 99516071190675)) (node (lf 7986421811) (lf 113260972589096) (lf 7986421811) (lf 7986421811)) (node (lf 6510288981) (lf 14966980688) (lf 6510288981) (lf 6510288981)) (lf 17114833147))) (node (node (node (lf 4630683653) (lf 3195173) (lf 4630683653) (lf 4630683653)) (node (lf 123705863954585) (lf 7527046280379342618640) (lf 123705863954585) (lf 123705863954585)) (node (lf 8412670172896167502018) (lf 918844280247222336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 1062963872007028816) (lf 942181) (lf 942181))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 128104447402149) (lf 8265096191712208519192) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 950360685572194312) (lf 59928551661581) (lf 59928551661581)) (lf 1621353596925313064)) (node (node (lf 9346855575561) (lf 107212584779800) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 6862999530218191224862) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322158224) (lf 950363985986175012) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 68727329300565)) (node (node (lf 253975) (lf 13087752250) (lf 253975) (lf 253975)) (node (lf 4362543129) (lf 954857684640202796) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 1071984268823871592) (lf 761931) (lf 761931)) (lf 16980549869))) (node (node (node (lf 4764803079) (lf 3211569) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 113259361976336) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1135030259721961536) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 129753378816036) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 10994736873683535806474) (lf 810740295393411100) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8117504253868195217548) (lf 122604942131212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960235)) (node (node (lf 114908697059465) (lf 116553870237724) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061900174174208146) (lf 9298059819944828796958) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 1044957720237375526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443416757)) (node (node (lf 101715631349911) (lf 1135017070347386952) (lf 101715631349911) (lf 101715631349911)) (node (lf 94905178124557991190806554) (lf 138550008840236) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056415) (lf 101164197019656) (lf 2056415) (lf 2056415)) (lf 2089185))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 756688304577249304) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 119310502109321) (lf 9298167931624653324364) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852564517) (lf 1044936275599491120) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 3277173) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 1135009369000722460) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405532717199) (lf 1004410478573158414) (lf 131405532717199) (lf 131405532717199)) (lf 130307900154029)) (node (node (lf 1220629) (lf 1134996726899245086) (lf 1220629) (lf 1220629)) (node (lf 134702591025331) (lf 8264979106917989695528) (lf 134702591025331) (lf 134702591025331)) (node (lf 1777875) (lf 14161428530) (lf 1777875) (lf 1777875)) (lf 16577798329)) (node (node (lf 2080595987) (lf 1144030866671910996) (lf 2080595987) (lf 2080595987)) (node (lf 4228341791) (lf 7822347327737772490804) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 114358605185036) (lf 6241820701) (lf 6241820701)) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 10551960982613777399822) (lf 6346391609265000529936) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 8265060181606887161914) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297))) (node (node (lf 110511187435657) (lf 3359055) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339370061861) (lf 102264782405656) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772278987) (lf 116009483362340) (lf 15772278987) (lf 15772278987)) (node (lf 15638257863) (lf 129756331606096) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956871) (lf 79169334018064) (lf 9731956871) (lf 9731956871)) (node (lf 12819161231) (lf 7600815249972386922526) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573325) (lf 1826976) (lf 123709085573325) (lf 123709085573325)) (lf 17114718415)) (node (node (lf 117108257235077) (lf 12080930868) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228276263) (lf 9298113868637915480104) (lf 4228276263) (lf 4228276263)) (node (lf 6510288921) (lf 15839420524) (lf 6510288921) (lf 6510288921)) (lf 17114816755))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 123156108132504) (lf 9371756716550672252944) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670172895966150788) (lf 1135017065582231616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843843) (lf 7674593222366639472676) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 101716168319113) (lf 123155503644696) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 1004407179635572744) (lf 130306155323595) (lf 130306155323595)) (lf 15638241481)) (node (node (lf 44531361898505) (lf 10200834072) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381414416) (lf 837756396404949022) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 680003) (lf 1071972720797663268) (lf 680003) (lf 680003)) (lf 13724904574675183108148)) (node (node (lf 10671546515) (lf 112155286831139) (lf 10671546515) (lf 10671546515)) (node (lf 35737953443865) (lf 8265042159511796252716) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007699) (lf 76974940848136) (lf 1007699) (lf 1007699)) (lf 14093884496544902398014))) (node (node (node (lf 9597689991) (lf 3162419) (lf 9597689991) (lf 9597689991)) (node (lf 88255274414891845003001860) (lf 138548129792016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 1144052852273938496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 936839987327270950) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 3342697) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 1008898681950502940) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 1044957718492545036) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16846282987)) (node (node (lf 114909770817677) (lf 1335324) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638579221) (lf 9298086841542593069086) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 14966669354) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023543)) (node (node (lf 101715631349897) (lf 13826023502) (lf 101715631349897) (lf 101715631349897)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728667) (lf 114358336749576) (lf 1728667) (lf 1728667)) (lf 3195139))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 9371702677753190219800) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 116562057658446) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241477) (lf 15570108464) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 3219847) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95119232770189) (lf 524316) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 950349691261059092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104127393965)) (node (node (lf 46731190509587) (lf 900827139132686376) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973625493) (lf 900812289283194920) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777815) (lf 14966784056) (lf 1777815) (lf 1777815)) (lf 1908921)) (node (node (lf 10671579275) (lf 1144037461594194016) (lf 10671579275) (lf 10671579275)) (node (lf 12819325087) (lf 9298113875234985246772) (lf 12819325087) (lf 12819325087)) (node (lf 15101305045) (lf 936836692953399310) (lf 15101305045) (lf 15101305045)) (lf 3293453))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15944730714125) (lf 17046986878) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356228145) (lf 138550545711156) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 9932505108) (lf 16980353229) (lf 16980353229))) (node (node (lf 92918464454791) (lf 3178821) (lf 92918464454791) (lf 92918464454791)) (node (lf 1384489) (lf 9371720692151699734552) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 139651802185806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 104465550524466) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3506557) (lf 17043571204107) (lf 17043571204107)) (node (lf 129753983303844) (lf 13690830876) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750412365) (lf 14966489108) (lf 53331750412365) (lf 53331750412365)) (lf 1135037413527748780)) (node (node (lf 46732801155093) (lf 810742501865848876) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319124) (lf 1144006672785080360) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023647) (lf 12751364158) (lf 2023647) (lf 2023647)) (lf 8523849851))) (node (node (node (lf 1409359877) (lf 3359007) (lf 1409359877) (lf 1409359877)) (node (lf 105014166282383) (lf 756683906530738192) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943859833552900) (lf 9298113878533520130106) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 12349341752) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7379454313395251101828) (lf 3391829) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 10201071640) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162635) (lf 122606285029384) (lf 59928820162635) (lf 59928820162635)) (lf 15503777959)) (node (node (lf 113810124955787) (lf 878294296514854936) (lf 113810124955787) (lf 113810124955787)) (node (lf 130854635782310) (lf 9371702681051725103134) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085556937) (lf 1004396186398179364) (lf 123709085556937) (lf 123709085556937)) (lf 16443662515)) (node (node (lf 954862087250813074) (lf 918836589504331834) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544570589206) (lf 138549740404776) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 14564368537) (lf 16376291444) (lf 14564368537) (lf 14564368537)) (lf 9372081034555501134010))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 918813493921579024) (lf 319523) (lf 319523)) (node (lf 6912860231) (lf 13825065024) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 936838887815643172) (lf 1925349) (lf 1925349))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 1044936279962468516) (lf 9372080980121890029592) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724033677) (lf 1099000913752653832) (lf 114912724033677) (lf 114912724033677)) (lf 1925227)) (node (node (lf 44533509398537) (lf 1144021517937393688) (lf 44533509398537) (lf 44533509398537)) (node (lf 7718002739) (lf 9371783745845017919518) (lf 7718002739) (lf 7718002739)) (node (lf 1728659) (lf 950360687585460262) (lf 1728659) (lf 1728659)) (lf 139104664576213)) (node (node (lf 10330428896601853558792) (lf 1335360) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 113261241024556) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 6567788562548890320904) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816751))) (node (node (node (lf 13355835527) (lf 3375413) (lf 13355835527) (lf 13355835527)) (node (lf 99517145063557) (lf 900803493189877784) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135164195684672269221896) (lf 9371900862525073948744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 7010591501604692099110) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017453136398098442) (lf 3342701) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1144008871808172060) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1004392886386851854) (lf 61028197523471) (lf 61028197523471)) (lf 1941613)) (node (node (lf 936836693155233928) (lf 878294296917508126) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 680007) (lf 1099000916034355242) (lf 680007) (lf 680007)) (lf 2023667)) (node (node (lf 7969822190145161576596) (lf 14227767331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564735) (lf 1008905279020466228) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 936836692819181580) (lf 1810525) (lf 1810525)) (lf 3293443)))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1335429) (lf 1335429)) (node (lf 1279072873654468628) (lf 6641512492847125954576) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 954865381221597242) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 129752305074196) (lf 778319) (lf 778319))) (node (node (lf 110512261111943) (lf 3293509) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 8264952076524132401176) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 138552693194836) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 114361557975096) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794823) (lf 3408255) (lf 43432789794823) (lf 43432789794823)) (node (lf 129753983254668) (lf 1144030862041055260) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750412305) (lf 122606553661476) (lf 53331750412305) (lf 53331750412305)) (lf 1648386740300103782)) (node (node (lf 83417800140907063963435012) (lf 1144008871808360492) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325427) (lf 8265060171711282511912) (lf 4228325427) (lf 4228325427)) (node (lf 2023575) (lf 14161576004) (lf 2023575) (lf 2023575)) (lf 8523833459))) (node (node (node (lf 2483134469) (lf 3490079) (lf 2483134469) (lf 2483134469)) (node (lf 8191210140627843072142) (lf 92368640737296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 9371954898024021098554) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 15839002732) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1138699) (lf 3359063) (lf 1138699) (lf 1138699)) (node (lf 57728185999369) (lf 112160387203096) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 1004396184519131144) (lf 44535388872717) (lf 44535388872717)) (lf 13282128667113555558440)) (node (node (lf 13892837519) (lf 878300893584719896) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605737) (lf 94568603549726) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 1004403882979688484) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2007157)) (node (node (lf 2080579607) (lf 12482723875) (lf 2080579607) (lf 2080579607)) (node (lf 3825639465) (lf 9371756731943835041836) (lf 3825639465) (lf 3825639465)) (node (lf 1777865) (lf 1071972722542493758) (lf 1777865) (lf 1777865)) (lf 1711436586065756252))) (node (node (node (lf 1105927) (lf 3309867) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 1143993478645547024) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 1135023662652096576) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 8560118002699601379364) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1004392886252634124) (lf 130306960629957) (lf 130306960629957)) (lf 7449960523)) (node (node (lf 88520417992845) (lf 13086752796) (lf 88520417992845) (lf 88520417992845)) (node (lf 837768498751226002) (lf 10603724830) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 102762089264516544363790356) (lf 950363986120392742) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16980549813)) (node (node (lf 10330573028832560988168) (lf 139651063988288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11585104751532957909018) (lf 9371900847131911159852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056413) (lf 9127198728) (lf 2056413) (lf 2056413)) (lf 17114718399))) (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 8264852997332330070040) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147913) (lf 113263388508236) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 11408900138) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 24741897609229) (lf 12080021532) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 9530138638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 900827138461597726) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741530132) (lf 98967321215016) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 581655) (lf 122608297689136) (lf 581655) (lf 581655)) (lf 17114783975)) (node (node (lf 1269787) (lf 1135023665269669972) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 6510321693) (lf 97865930522636) (lf 6510321693) (lf 6510321693)) (lf 3211529)))) (node (node (node (node (lf 1597575) (lf 3424537) (lf 1597575) (lf 1597575)) (node (lf 1302559) (lf 79169132396560) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 7822320309438543102010) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1044925284241702948) (lf 1827023) (lf 1827023))) (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833174537) (lf 837753097870065688) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893214411) (lf 139653010145376) (lf 13893214411) (lf 13893214411)) (node (lf 6912794663) (lf 129755123646526) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 3539327) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819193999) (lf 6862945487022662680606) (lf 12819193999) (lf 12819193999)) (node (lf 53331750363153) (lf 122607895838776) (lf 53331750363153) (lf 53331750363153)) (lf 17114718443)) (node (node (lf 117108257235091) (lf 107214463828020) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228325415) (lf 9298086847040151207976) (lf 4228325415) (lf 4228325415)) (node (lf 5973385289) (lf 15570985064) (lf 5973385289) (lf 5973385289)) (lf 16980599027))) (node (node (node (lf 4630814725) (lf 3227941) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954577) (lf 94567664025616) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 927851479636181056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 747687701318516772) (lf 827459) (lf 827459))) (node (node (lf 2885804043) (lf 3490139) (lf 2885804043) (lf 2885804043)) (node (lf 101716168335497) (lf 116558433779736) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114947140) (lf 1004403881100640264) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638257865)) (node (node (lf 26939175854093) (lf 900827138058944536) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 810734798640676894) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1008921229187940496) (lf 1004407181514620964) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 68727329300533)) (node (node (lf 10268893331) (lf 1144016570873266234) (lf 10268893331) (lf 10268893331)) (node (lf 3825541145) (lf 1008900880973955116) (lf 3825541145) (lf 3825541145)) (node (lf 1007709) (lf 1099005867393450088) (lf 1007709) (lf 1007709)) (lf 1139548161054703836))) (node (node (node (lf 1543626759) (lf 3244337) (lf 1543626759) (lf 1543626759)) (node (lf 88253503491431971867082756) (lf 116557896908816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 40136939708425) (lf 1144037459110920256) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 8560226089090658467876) (lf 1990891) (lf 1990891))) (node (node (lf 15944059559941) (lf 3211625) (lf 15944059559941) (lf 15944059559941)) (node (lf 90068884532266470469812234) (lf 837761893560287260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8707800064226900869260) (lf 14966423564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16846266603)) (node (node (lf 114909770817679) (lf 116561319460892) (lf 114909770817679) (lf 114909770817679)) (node (lf 1089973376418857106) (lf 112160789856286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 1071972720931880998) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664461493)) (node (node (lf 101715094462601) (lf 1144024267454660680) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276715) (lf 139649520484396) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 7010591485112017682440) (lf 1826971) (lf 1826971)) (lf 2072801))) (node (node (node (lf 40133852274697) (lf 3522875) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 7822176175558769311768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128106595131529) (lf 9371954907919625748556) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 12751192112) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416805) (lf 1144016568389681180) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 1004417075643023374) (lf 131405532684431) (lf 131405532684431)) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 1144021518340046878) (lf 15944596496403) (lf 15944596496403)) (node (lf 99517816152213) (lf 102265856147496) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827033) (lf 14966734898) (lf 1827033) (lf 1827033)) (lf 2007273)) (node (node (lf 2080595979) (lf 15033720928) (lf 2080595979) (lf 2080595979)) (node (lf 8523341883) (lf 113261777895476) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 129751768203276) (lf 8389369933) (lf 8389369933)) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3391773) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777367054) (lf 6862900443329807499280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 112162668904506) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 11409817642) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261177481) (lf 3408207) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786647049) (lf 9297996766251510611992) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197963) (lf 1004379691844468744) (lf 13893197963) (lf 13893197963)) (node (lf 15638257831) (lf 129757942218856) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 10939924496) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 7822176178857304195102) (lf 16040583335) (lf 16040583335)) (node (lf 114912858316945) (lf 122608298491966) (lf 114912858316945) (lf 114912858316945)) (lf 1144045712696983758)) (node (node (lf 117110136316053) (lf 1135014320561684532) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437260579666500304918) (lf 9371900844932887904296) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 5973286937) (lf 15838576735) (lf 5973286937) (lf 5973286937)) (lf 17114816747))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 123156108132496) (lf 837748699823554576) (lf 123156108132496) (lf 123156108132496)) (node (lf 1630279) (lf 1144024264971190336) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 8560036937906308562980) (lf 942187) (lf 942187))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 128105521160357) (lf 9298167903037351002136) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 1004417075240370184) (lf 114912724082829) (lf 114912724082829)) (lf 15638241449)) (node (node (lf 44533509398543) (lf 10939990040) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381381648) (lf 7527109338470707314718) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 942163) (lf 1071979317867429924) (lf 942163) (lf 942163)) (lf 13724936101521842143284)) (node (node (lf 10671546503) (lf 112161125400640) (lf 10671546503) (lf 10671546503)) (node (lf 101716973658265) (lf 109962706092076) (lf 101716973658265) (lf 101716973658265)) (node (lf 679963) (lf 828750301493657608) (lf 679963) (lf 679963)) (lf 14093884496544365527102))) (node (node (node (lf 10134560903) (lf 3195187) (lf 10134560903) (lf 10134560903)) (node (lf 88255274414894044026257412) (lf 139647641436176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 112163608428616) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1044926379994775590) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431499) (lf 11274616860) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1071979316256817164) (lf 1695823) (lf 1695823)) (lf 16040943819)) (node (node (lf 114909770817673) (lf 548892) (lf 114909770817673) (lf 114909770817673)) (node (lf 64325255864371) (lf 116558836432926) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 1004410480452206634) (lf 729171) (lf 729171)) (lf 974963)) (node (node (lf 119309428072601) (lf 1008922871206674467) (lf 119309428072601) (lf 119309428072601)) (node (lf 1126004372998078618) (lf 9297996781644673400884) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056395) (lf 127552476479496) (lf 2056395) (lf 2056395)) (lf 3227907))) (node (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10847144904496058220550) (lf 774702703086764056) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 9298113889528636407886) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241445) (lf 15838576688) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828891648401546) (lf 3375485) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130303739125925) (lf 139646432968732) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 950350790772703252) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135037413930598604)) (node (node (lf 15944596496389) (lf 954855490918711336) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025317) (lf 918826688061112360) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 1004407182856798264) (lf 1728711) (lf 1728711)) (lf 1777849)) (node (node (lf 12550660251) (lf 1144037463741677664) (lf 12550660251) (lf 12550660251)) (node (lf 17114325179) (lf 9371900851529957670964) (lf 17114325179) (lf 17114325179)) (node (lf 15101305037) (lf 101164599672846) (lf 15101305037) (lf 15101305037)) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p27092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e34311500d87d21032805c61b08023ac2804c19f0ab1401e3c38f82a00b0604107500380ee0722800c67f04e93f963c38fe51d4d3ffe2cd85170c413ff630285589ff724344858f849ff317bc7bf4ff7823e090a7d6c87b110224344638827118a3eb410d4ff5832a0082799c5411e653fce7bf81af1192086c418c88510610da67138e3106d238527f8c5ff0a5618ba7f7c3a310db23e44364fed8bde16747bf81cb1fd723047f4c8f9102d3f9e3b587670cc13f961ee8f829fc71e4c7bd4fe18ae6204c48688ae9fbf21ec440890d118e209c462821b0b72188a7eecf4b04353dee1f88f7b1f093d1e7a3890a9fb721ec20548f391ee23ca7ebc61b1fad3f661f88fb89faf0ff47584fb98c2217bc7dc4fd58c363f4e1fe8f3e9f333e644134fd18f3e1e743304fcf8a8a1e743964ef98a823be27e6c90d104e1be27e5c6190f4210043e84fc98a82180c2ac4fc78a8215622aac4290aa93f161f4840e9f8706d47b64fc18cf21c027dfc5410aa93ef646388c49f7705c41a74fb98b3a3e443114fb78362072a7dac1f3041d3ece7a788149d773aec0e54fb1835e3db2056c1bf089e1642055c0ab001202b27d7c827121a21ec2074fad8aca188a7d5c7430ea23ea638b87190cc13e9e3a287530cc13e960c18f598a763d627d1ce27080e38827d0c78d0f5d3e7e1a18e869f3b183475488bd121a209c7534f9b8b66079a7aec6111eb93e6648688bc9ebb188c45e890d104e242c7ae4f778c223dda7cbc1fd022e08a27cac34303d93d7e2cc853b1ebd3e4e7548f91881a3e3e46288c711013e3645e8f8b921a242a7c4c90d12163e0a7c3c7871f0b18443b183f10f793e0e308876307f61ef27c0c5b90f5d3d9e7b388229eff16743114f7d8f7a3dee4858f79921a21ec2064f778bda3d147b089010ac6240c45f86229eeb07e43c68613036a0d0c1fa83cf10e6240c414821a9ee71d8c1f88f609ee3112c2444f6f920624027b6c61307d607e410d4f6b920a22a42a84f69917e3aa2455c8ab1ecf231c48387ae9ecb1ebc7678ea8915323e44544f638a7616542a88ed71d513d8630887871e8a1ef44808903121d3d7e2a881cb114f229c48188149ebb086c2b887bc9eb7209c48688bd0c453d662a888a911f220841074f578f5e188c767cecf12013d562a087510dba19827a9c72f0f5d20be463882e9ea33b441074f4f9206207a7a6c3ef0df23d2e2068f49904e3d1e486887a9e8b1e1c3d74f4383e21be41078f41904e243440e4f3f83723ac2250c4a10bc91c1e30a870684b700dc12d4f3d8c0610a42ab483d80fa1a9e41e88fb0fd91a9635386a50b2101ae12786a700d53cee06080f890bb21744194103906a23f442a833a8197032c2f240ff81fe002c0814f398b661da43c1437b84a60dea79bc6d11e69212602c8245109209fc318863904b23cc479a4849848a20f441f88fb11fa20cc42482590c663cd21bdc17106f63bd279ac0b705a93cce2fe8558884f16bc36187828203105425a8426817f179405f84c302013cc64238832911f22ec4474f2f9e2220ca358c6910d613cb622780209e5710542a584249e5302c409b80e09e4f168c2c8406b80d60a1236fc0490dbd3c9642b88d991ee2362791c6d50e013c86101820100413c7e02780208ff323f43fc47db8fb6001a78ec137066d3c6e10083de8fbb1f740034f198d0a1c0278bc8f311ee238a78acf0d067d133e20a86730a96109a260c4cf0982179242ec8fb10b93c4e0e787eb8fd6206a21ec419087923d60358590911b1a6436247e5911a1f9447a873c91cf1fe447e88548fd31fa44734f1191f620f246fc24d00961a2c13c484191be1bba3f0c7e11081234e32187e911a5019e20d806709ee1a8422946d98dae1b642f24f0f880e0ce2786c83d11f6214a785c85306753c2646a86ac9e0f02cc17582d09e0b0934393868904f600341a94f03907e3c0647e88489dff001c39e87db11f623c2431c7e510c51fde42387f69dfb1064025868b08713bee20c804b0d1610ea77cc5a50ab5211e47d884690bf23f442f44dd809e0a1226bc4dd0b9a135a3fec8bb0ff93bde3fd888b91ee222a77ac72706a93bce126804b0d1609da778c8e3106f23dc41b4eef8dc6033417248cf8fc2233c3214eed908e23ec46f47078bfa168431747058e0a191c3834eeb8492016413f4ee9921a209a773c0530d2209fa772c0cd0bc93b8e00b80090d0e10ea770c6150a8216842c84ec18c2e3b0276fc7a50f46198276eceb50462122e0fe8020890b122c2bc84848dbf10642a9868708791b7636f86dd0bc93b6e2d881e89db316c40f54ed7917e1ad648188a68d671ad431886b29dab07f40674ed38bea153c10688a911f22082768c81f1d9f240c45f4ecd891e12e2765c6190b221f142f24ec9833e07a22b5c5710ad61ef2763c2d906553b163cd8ec385b20f82760c44b09fd3afe3cd87b69d7b0c6c1f04dc59b8a373414c8dd09d77209c48688129d731ef41eec82f118e24520f6c1f3079d078e0f6857d03c50f6e1ee85e307b53ade34786d10e213ad60de81fb04613ace37886f70cc11be630981f11d551bce37986f90cc13ac60ff822a9d5f0eb41f4834307453ab61a1836e9d570fbc7534ea98c1a16542f486229d4f06d410d461f8bd6145425c40c38b3a187a05fc0bf01861792752c24504b5) (q (ReplayFast.packedGroup 6 0x95a43bc88510ed22c646388b09047231c41147df91ee1f7a406c8f710191fc647b87f0916723f445947dd91fa1f72444c8fd111120d647e8834917723f4470480791de201a2b9c8f90ae521a647c88688fc7240c3f1489b9206226a44bc90d112d21c6486887090f321e447648b990f22372448c8791121228e45d88a2900b22ec40247f391761fca407c8eb101d190e47d86428fb723ec3ed48b791f623a23ffc8fb0ffd190e4658642916b234432148b3919a190a2e3c8b90b8d22c645b85c6912f22cc2e347e3916a171a2b9c8b10ae5125644b8494800f1f8c00347df8fbe001a81cc79303f240e283ac1b50437184c10d46218c1a18822aac5a30c0615527f8c1b904551f0630887c09d57184c7554fcf8c2a3fc27ddc2531f75133e01a84ce9e6f092479b4ef584a63bd2782c3791e0909ee126827a84f3093413c4435883210d221dc41908751cb62a2872c82e7151c0b94275849a09d213bc24d04ed09ce1268272850b093c142462f8c2a18ba2aec5410ab9155e2a085568ab715042ad44a3883a128a21bc419086d10e620c843889f7185c27d44538836114a172c25105c913f630b84fc89f3185c27c44ff8c2e13fa280c6170a011f4630c87d086ab094c1aa435784a60d5a1a9c25306a50d3e129834e86a3094c1a8422f8c3608ba114c61b04513ac630d8eb08457186c115422d8c3608b23b6c76d1f9d3bbe1288eee9d6b186c75a42318c3608c2839c44d0b2141c62258523091141be0d880c38b3a18340e78feb01853c4e2ce8f131d5141b624b84d89e273c4c464506b8072028a834c7b90fb13e5e30d8f96a0cf11bc2c84f6b8e723daa832c183150f18341db8a86a0c717ec7da4f598e723d62830c1f11fc93dae29d85fb1ed5417e0f8820ea0bb19fc3624f578c1a3d5a7b5c7af031a3daa7fcc60d1ff1045e08b811b00413d662fd8f58a0b706e480546238c1a188a480c90312021eba800c613035e086a7f1c5f503063ed25e9ca8503062f322acc7d30ab12ec61269000912b05d47e3455997722da41d988950ab21f5c5e94559977222542ac8fe30fae2ec2829c17503cd3d1e7a3840a912b2ee45b483b311293fee3cc87970cc122565dc8559176622545eb489391f2224a40fc90302ea207c7da489587da1e4c7fd85631ef9206e40d8467110a2252818c8c91f6a20964428824a02307c4753490b921a184448587bc9ff717bc30687930c463fec45e486191ee2182804c60d1ff23f6e45e8fcd921a242c5e1c7930c220fdc5e14f7f8bde1e4c0f983f91ebb3d742b285631d712f0e3b187bc977b1e4c1fb8f9482cf06e430d811f02ce08a4042809103f6122a5dbc5a720a52ed606884ba913b03cc010454f8a76153a40bc89d102d2a0e0c18f5e94ff0fbc7e68fda90d73d3c43e45598fae1562413c5f92061156643581f116d229fc5da8bb715060ef40d786f9104e2434409881d1efe164c2cf8599177a2f2c2a0874d0c0a15545e185f90ab13dfe80881cb17963d6e0ba8bc98b4a2f225dbcbb5176e16745424bb597a22edc2ca8b6910d629fc5da8f5b0b662eb48048bcc9eb71d3c3a68baa976f21ac5db8a7e977709341c24bb78bde07c43098f5b1d552ed61dc8f4c94ff21ac0f88613176e17bc5da8a7f1efe2eec45e4bb590d62edc0f885b3176a2eee4868827177541660c6820e976b17bc40e88bd1d522ed42a0874d0ab12eee75387d3177523161c288c5070d3d660c68f588fcf001c45d87e6a0af0ecc20850558bde07c47f9c6131fe5414e3ac9008a0a306bc0e5504f9f9a22f22acc6050ab13a9e30983fb1d4d156610781750ab1413629d81750aa1379e06d85151bcd3ff645f8903103e0842462c04704ed21ae3eb886a913b23e44624809910a20220e8c90d1139071e0e88565038d3f4e30a82351fa53de62e285b7041d3cfe0e58f3d9fd221fa5e4c5411ef115562a08554975f150479e4a8783623fb2435c7d310d5231643f841290d721ac5998bbb16d22f4c4628a87077a17bc30681b1175e0ff4826857d0b063fb40ba81831ffa2f3a5d7c72f0e9e1d345d78bcf03023d7a462cb691776413c0dc81ff0c3617bc30683b307fa3cfc1188233147204bc4628bc8a09f186c19a8a3904663f4a435cbb910d62cba825c17503de083a7bcc74d1ff921ae1fe8b6907661e6c0ff83df0682412c82681ad07e21d8c1d18f7910d541360ff861b1d623fdc118504b8c362da479f823307e239dc51bc335146d231628788c50c4941262cc9010a01315043029008a08f06e430d8233045207ac0f38117208d371672f82af1b89411e0ca9020918b231446388810825411619a8412a087060c1074fdd8c263f72820c54120113d261f581af081a3d247b6503f9ede21f281ec5fb0302401481dcfb3039540e61fc8eb98c223ae27bec6111ef940de0d08199004140d60f99004a06718143db503181b60832817c4970bc9403e30685ed0f0e403a75cceb9043540b62e785d107bd40ae2a087590ab140a67a3840ea04f05d410750259206207c1075023813a3b62810c091010a008280fc78d115521ce4818872a03b2434435501b888222be48688af0ae53f0e3b6876f0cc13d2e1f78f4b1f8540662e28f84a02f17147c14883910a220a450c8ef1141405630f85c30421404e03b81cea023060c0e54fe58c260fec7f2500f8f7a) (ReplayFast.packedGroup 6 0x1240d151ad8b9e17441f051ab85b20c1a1eec3fb07ba40428d4c2830d51469e4179010a34b16340df84fb093f127c0104baf8b462eba8d1c041008a155a08bd18f022d46861408324822f045c245d18f045e08b40df848aa33f046408e8020a33b024c0438020a337167431151998c920d428cbc6af117220ea894c1b503e20fec894821aa32b177c269519383fe08b28c8c763201d463e0fd81bd0455463639c88e0a13b17a484e5115a22a108a842c1fb2109462e16c830aa3131abc03e88db8fe6236a8c3c8bf1ff140ee0d8914ea06b06042f7903b206913ce2798532a30b00e407d51838a0e460624784eca2ff0b641ed5097837e425a8bec1830b3207c475d517b977a21cc4878bc2a2f3047c117501b8c1e406a541c5f503622a0a8bbc0db0bf208427afc1871ebd45d625185e4a2e70d0c1fa8e86915722ac2a851718f3e1f4280fc5990be61ce480f90cea2df1bb43d85169a2d245c48b78e6ea2e30ba417a8deaa2df0bbc6f651699c8a45a4720516d85d20bdc738516b85e239fa8b4c2eb1bd1459e0b681c0a2cb011c8b1c68904f53aee0d78ebb20013e36024843c8d3b16dc31144798f823e34310446d88f211b42c8469b8d3a1a6c2c851618e3e0ca21b1c3631c61457e4858620a2bb10842a74f5f8be63d7a1b1ce2506c638528adc5b90b6e3ae28acc2d90609455e16c83e29fdf1d8c7f78910a2ab3c0442a515383e617ec108505f8bde417a8a8c3ef036a23dc206503d876240f28a7c18111f13bb6366866d0dde3bb416a514d83e608428a5c84705a944ce0c091329ed33f945eb490b921622f20d5cf4f1ed1069e0d5800d034d45260c188f8a28f230c2774f5f83621ce47af5145836223e289ac5f5226a3aa28a1c897103945063978900a27f031c010513d8f0e3daa78cc6db1e313d460c185f51ea144ee83191399da23fe289bc1830bea3fe489ac8bf1e9e417a7a8cf511ff13d7e1d88f5ea2670ec40e551319d5244be85988bca25b10742f2512b8bd21882894cf991d510f761ee87c0a24f1ce47d051258b1e08c2891cea907ea07e445e8ee920e9405e437886d105e244480b4f5d83f20fe43c98f5c8d83010c13d46bb8d761b04330512185020b1288fc681223b1b54330511b8f420f7a10cc10b043213b288cc2e307c10e964608fe9117a40740d881cb039e05d403783a4a22f1a7c0048284874b0e1c165834104fa0e9288ac8911075444e3418438a223114c2c85039836a40e2887c78d112d21de1e788771211443624d84daa217417c7688622a2133ef43114dfd821637f2883c0bd01f144163d087d0a207112c27c50919e9e3dbc84851019f7a189287fc08b0376438a87ec48f112d43ee3b3872ca1f3163c0f350f78bc2136287ac4412009426e2f485950a22108484d509da13a1542879c23121e304940948020a197432c3db48418c862102365c6cb112d43be140806ca1db0f14875c09b03c543a62bc858d03d1439e3b19094a1cb1afc33050e38b660f140f450e18d1610f2461c8a11185437e0dc81eaa1bb141c80250db883e121a86cc5290906058c21580ed0041435e397841f211943561fa81f920e908662e1821880e701cc0a450d3808a10e2868c0bd01f9119e4498466a19f17cc0c387390aa143363a68fbea197177c26d50c98b461d442168fbea18f041411840a580ba0292862c911036215ca861c8a1105943063c390a4a09b1cbc82650bf8f0e1eea85ec5f91e9e226c10685c3097142ee02080f8a17317043dd50b78b8a1ef285ac2e107c142ce7748f8b202f405c7534fe19fc20722858c1ff046142be00c81a2a14b0fec8528f82912b1cbc44a44f58dba13d425150ad889613ea855c49b09a942a622084ea91671ab445988d6886f00fc21b50a789321792852c915105e087a76bced70a99428e2f7862303e222f47748218a13f027c84f50a19f1a188a84fc5af0d8641c284ec6b5117e188a84dc54f0d6a426645f8620a12f06f401050958f0e1ef2849c5e10a0142467bc87aea11f047c0b0508d8b5e1b0c7f6cfed090d422e3558782a1131c2424b84f8a10f170c2755085837a05ca841c7791f8d42063f388b4a0ff19f421c507d8362412283dc5fb1f41202e3ed880aa0ef41dc0e7507980961a2c13d50779fd22304313506f9dd222f43135005891e13a27ffcf4f11b93fb62c587829fbf3efc7e381a108713eb625b85c10f613e9602484389e6b3cd40724f65892e13ea7b1c4bd0bc93d562e1820e9e6b1f7c3fd4f07876e41ba773c03b007e155a76ec0630b213b4e2188fbe946f05d42ad490d808e156a481c6e70f6123f63a18f5491f717b47b248f98c1a3fb247bc60d1fbd23be2fa8fa491db18347d644dd849e1372475c61b1db923a629d8ed291c317a47b148dd8bf64012468c32f146d23363068ffe84b719dc12d40ad8c3602b2465c2471e6904063378100918f0a6c773488584923c1a10ec6130439189e30686268693092c1a4427f848e09fa16ac24905a90b4612482d085af092416b42d384920b4a211c4150845109620a842484b3091412c425f848a097a275c60f09d5154629d85508a9b14ec2a646258c1a18923dec6110f7908663098218843f184c10f47bf8c221efa3ddc6110f751f0e30887c289e3183c27844ef8c1e13ba274c60f09d113b630784ec84bb091412e4257848a))) (q (q (ReplayFast.packedGroup 6 0x19c458f8f2f04b11b7e679813f1b29182e0ee82408a63101c6be44d186b20b9c0608b1d16f60d64014825710663c4430b861b067604ec67981310626013c56e40b986b21fd46b68cd7163a0c0c17383070dbe20cc41c8f11108e22dc44787f309a2364401b80b90c16185c30d8531067604cc09d814719ee02f4098804f00ca286c6a946938da20b52298cb7b0a61182e03786170b0a18542bb845509061334299813302ba054403e805119c502e61738d91006e19dc3738b1d01720b9c305842305ce185c30a833b026614c4349850d0a2e320a298c6170c2a133429846938c2e186c349460b8c2e185430d84a5067604cc298860b0d27358465f86d11e6e0b5467b80af23e9182e30b86150a2a14242898c60817705348fa40b99b22115421284230a7617c46ae86d11e6e0b4c16a80bb0172182c19d8b79097622640e888970f261c4c387869309d52de630b86150a2a142464144d18dbe0d6402284d10d0610e422a8b9316f11b7e1ac82570dbe09625bcc683008a134421c8b790da220cc42382d5015e03ec5bdc13306752de66b18b7b16f12e4e335868f232e09625c7c68f0d5d2dee2388d61028e0cea5bcccaf08ee358a590c23d1a391b7e33a866b0cee198c011802900663644268843916421b7c6db8e63198d2c8665284771a152c7612282e710ae214c41b884704b6095c12c8003005200cc33186330cd619d43388b1d06020b546af8d011ace13442a98f8c963b2c746d94b1b84ae096433a8ce10cd6337433b8cd9005200cc64f8b1b199521265908d73063e0c8c6a1884919d92c863688f3705aa33b4002831d1436350a58fc05914352c5e5b88b1707e62dea58eccc51a1a36ec6d88b1b8aa6476a56eca1b1a9928b602c827e94531a6430b86190daa1c7a50dc69504fd242e05b91e891431bd4330482d817a04c23fac3031a6512c602c869104fd0c0e18182fd19ad0c0e1818cd6895b0f0c11e44a783d208f2181cd1d04c21fd44858303094e12b430b81b507f6087c4168ee9114222f450d84b11729286e30a861b01ea08fa258c4b1145247cc2f5848f0c42158427544b182ba053c67b85071721129e30b8619173228c40ae80f5029e129c5c944ad8c2e186c58e8a1b02ba03d40a78b1b094f141c67b430392161fd41818d1d04c209b4135860b0c32185430d85c90aee2e945908a2d02ba03d40a78b8f15ba33ec64d8cf7095a129c25881f119ea10f41fd907510523d3c3f1820d0f0e05d48158ba292171fd41308b1f121607e45bc83f9043a20c448b8bc296f3186430a8ba50c2e2e6428781f90b1215dc1fa90d5105a3ba440388bd029201bc5b98b9f16f2167453e83c31d912de630c8615174a185c8378b9896e71654895490b84c2185c2eb85d50c3218542e4857712162e945cc8b7b0a1e0f8c1f0837706f20f9c7e381b523f62e7a485c30304c2175c2ea86150b92242c5ba83e306f21edc0da90c11745242e181826107f61d8c30b8b9716e6143c8078b790bda1e1c4858624a01f17542e48b9d8e9e1eda5cbc6170bae17542e4857707c60ddc1bc87b71f8e403c5cb8b9d0a1e06d48fdc59522563e6410f500f8f0e403c2b290a4963f0c0c13085d70baa186430a861b0b9215dc5938b2123f62c5c1f183e106ee0de41f387b71f8e2c7a8fdc61b04c218545908617163a143c8fd47f59a3a1fd40ac8b88a3f72b2430d8615164207cc2f78d079ffa189258fcb1f164a1d8c2ca900e9713185430d823e8feb347430a861b047e0c0c130826d04d6185430d85c90aee04cc0ae80f5047a2e241bf837d1f8e10f46d08cbb1b2a36a46c88d0700a212b43fa4b898b0a16242bb81e9033e3e342418da1197636546c8845d095a2e228fcc27f0d5e47de45c8844a3eb017409851f38c2e18545168a2b0a0e28a28aad155066d3606017825687430e846c08d69054234ba8f8c1b507f6405c1d443a1874235c41528d2887430a741558d3a873f0e842b8839e9def00c42118ef701c547b60148ea49de319c48f68ef10ddd47be05991e8a3db00bc75251eb88e63bf28f4c6d1067645568aa82d49e1b016478648e78676239c0724f0d8d22224619d8f0d04fd1fd6013845d099e01f444887f4a3cf02cc16a51e58b5a08e47e7506f8216143c837821ca3c7110428584eaa3c31c9c1a951bd807205348de51dfa3be317c2858c6ea3bf141c2888c62a3bb1b5437f50cd8b4a181486651db88ee19f401f843a9fdb16bc7f651d98b36142c31040c582de031401051d78b36189a8eac5610ade18847cc821a9227244c48a88a11f7a13a42b08620a3a7169c048819d03c947462f791cf9f22188a8e6cded1c8a0bec73f46bf8d7e1e0a8e5c78303d2398e01f867d08ee10e2381c6db0d0a0bfc3814dd386ae0e2a6e3cdd3054e0a3c6e34dd39cc60a346e951c3871a05c41ab42f1a396470c6f582f11bd1470e17991c2a39737dc72a82ef1ce1472601e868504ed471e1278285002e1bca8e2c8091191470e17d8e40a38320547a7820aa1333d3c84c50358362167481a42759f7e06a210ac68504e9082e10585b9042904ae2f58620824f04ac0938020a37f01148dec0bd01f5405645f889b1e9e17bc80a51bb86260b228dcc2d904f546de023804b0aad456e8ad91b5a25e188a407c80f032546ce8308b3aa35f3efc8d78fc6a3633f1c7df8171235f) (ReplayFast.packedGroup 6 0x175c2ea88858c32186c202831707c50a3666583590c32186c177828d199a332466a8ccf195e101458d831706460f1c4198cd319be211c424c6d105a50a361778ca9005e221468a8ced19ea32c4424828d063a350a424c35904ae20cc7888847062e21246ac48858172185430d888519c632841808b68994f1c8c1a44ca185420a7c1448cf919420aec6754885910a0a7c6578b99194d32be67a831d1631221601783590c32186c12b8833080a3c44423831706460c741e388851a2635046b28cf5099a32ba654c6190c36343c6738d29080a0c5c191831d078e349c69f8d25110a212c3f08cf519522c642664cf58c2a186c0ee815304810bbe67a82ef19ce34a417583171a4d0bbe17a82ef19da0c5c6ac4cf59992335466782e9062e334a670cb6919af335c6708d329997332c2e9c5d31a390c0e1818d8c99c30bd46b64cbd8c2a186c65e823e99bb186430a87d899b31ddc1c44cc78cfe331a665cd1d199613443428b890172185430d8cd919ba00f465e827699bb161c2bb84a707021e0a66ccd7d09a21a1412680b91292331c2538377118a35dc15a83911a99129e30a85890c3615dc2534cd192921e0a665cd1d1afa041466b80b1171204cc05c83590c2e185430d8d331ada00bc17a829d16d2360441c87fd01ca129411e809b02c60b34361852e998f0b045cb4cc58b0e15dc3c14b97807a09da15dc2bb172d33062ea85d706320f8a65fc2591b1932f604d823c996f0bac8f74cad97123472652cd33053e32ea593cb2719820a7c69d4b2785422c9a64fc2db00412e76351828497330a1c6878289054234445cb8d2085472e645ce8d29054632c25cec2a9053a32a25cccd691a5e0a7c65b496788fa029a05ccd1d0172174e1e18b168173174c4b380b917322e7264dc1531711318651484d097330a1c30c861b080a35bc6bf829105522e625cecd6d1afa0aac6cc4add9a5232c41538d7094631a7c14245d38c2a186c2e98b20944b018402e83288ba728942ea85d705b20f8c1a5825301720a1c30b86190c2a162430d857714620ddc0f381e9047e2b740a985d30ca619641429160946317542eb82d907c60d3405c82870c3218541d08307173a1a7c8e387d8944b175c2ea82d907c602e41b883c30c2a186c11e8d151a1e0a843be8d2092cf175c2ea83e71d860c0a2e9c5d70ba6056451846df944a0fac52143038c32186c4b386df06062d4261ccf3104bd2e765ce8d691a520a2c6a14b9d973a349414e8d48973b0a441448d2e9733354465e8b978d3e2dee030828496f31b3416a4b27855a32a258ecb191a8632c41468d2896332c64144829319512c66656829f1a492c5e30a861b04791fd63fa8b171a4a0a846aa4b17852a0a2469d47f59a5235c41478d428c1704d4028807a8a631d8c81c410388aa129429740b9817203443058103060a14c416c89668a63182c05c80d105ce0d641828d8d06320c5c6d28d3319e62de46c08f2f163d09662988d6c82071fd4081860b0172034417383590c2a186c18282d905b609645c48a7d047a094c2c48577013607a4162817103360a041ab865d004129f630a861b06030efc11e42598c2e186c6878d151b0220d442a83370266050412c91f506011fd630580b901a20c1416c8a7c8207040c3fa85d70baa455c53e49818d720a0c163497d8b3630e23fac0b901a2182c18783c112920e12081c60b01720b9c1ac85d70baa34745c481330fea0f7c4b38d371ade040c6c0496787e2186430d83e907de2d1a4a4c6190c2a1ed43ec47f58bae175430c861b22ae1012305c5d70baa1fd4305837122ad182e3fa826104d6093405c80d10bae175458b83e306ee0d2c68e85d70ba618542c4861b0aee08f411f8add038607a40998153013a033c010860b130225244b3897d0bde166c8da4b1785b21fd256ec6150b12186c2bb823d047e02140f44a7d96e218545c18619170e186c58c8f7f15b128c60a9902105b6033a3fac2610fea186430d84051b191fd630c861b162e186430d87f516320fe45c347f58c32186c1f583ed164d1b7e1fd83f71679182e30c85890aee28c453e8985204207a2266c05314350c0e1fa8c148603185430d8133047e329a12cc6150c3604cc09b823f19c502e618187f51ada02e412c835905ce00a412b88331e2220d442a84cd060113462ea86190c2a172426844cd899a0cea268cb9d0fb1133609d8cf306363692180c24505ce0c1c18283011b4a28a4266833b027633e44638cea899b0b9c19d8133028e186c30b80bd0262013c36a86190c2a1c7c346827f1aa6133427943019b4a185c30c86d50d461c7a12cc0b91ada1fd4181835906020c1c18282e704b2369205dc6170c3602ea12cc2591452366212cccbb0c2e186c2688259017702f405d44d18c2e1854266815b0a6509663358259106a215436f833a860302e43fa82e706b213441808cdf14523374335825910663c44305831519a1182e348827f00b20c6c66444d1817235b43fa82e706b2182c41a885509a1182e12c86711b4113461738b7b05ce0ce42688da506323632268c6150c3614c43058cba817335b43fa82e706b2185c30d8cd7163a02e406084d116f62b74098805d19752b761ac87f51ada335c58e82e701720c042688b7b0672185430d8add19762de4298860b8c1634725bccd4d0622363256ecda119e6)) (q (ReplayFast.packedGroup 6 0xe3269dd1c3070934de7dd83628ad3191c32487a686ab05c41aa444f889e15a2699c24d04a20c12697c2830cc134a613083049a4f11c483f464f8c9e1bfa692c10b09d5348602e80a29a3f1e343c38c32997f184c65f491392261f0268ec5070255345e342827a99c70fec67140fd818203f268ac2df07c1344e34482789a23185c22585689a1f0b641934d0d818e0cb2407cecf1f41001e40780069a17141c6234d0180c2029a67dc51108423b5c3104cf9a3ba45c437f4cf78c321e8477283e099eb09341c14cf38bd6466a676cee703c92d1e1f883e9168d33ae81f840e8a4316a42908f7099cf23441998b6899bb33747134ce38362072c75d88130b8a3e22670ce2f19bf18b474e4cdd8c5a3a3a66bc65504a2196c8b04cd59d2e39c41e48e8899a7106c2a1859081d703ac078802099a30d2c0b9c1b702e5333e2bd90f8999b06ec0364ccb889e43ba664ce791d02152c7034cc58912120c33e843c9983017401c80a692a7243c43983ce8be314ec2f887e28107254c4ab8020810302040008082997f07e48874cbd871a0e0c393835699770ff48c94cb18a4642b2656c22f045a15f42e8862e9953048c38e84fe994b149431785790afa13ec2f08228993717c48ae4b9385422e4a630c2fb1de1312614a8f0c973317bc8da4b89836244ca5a5c1b5214923ee39c88fa96930bac8f342e985d245aa24ac4170929263630c898c84b716648674245848a096a080c0310201129e2d084a6964f0e048b24b21869a1db258dc18d22692c667d7821c893f13fc27e8451093d15a62a08f2689d3142c22084e889eb3ba4309878d1eda07e42b488968193179406484f4962f3d642e28f6a95bb07fc30d879b0c0e179253ec1ff0451270e11981b903d63e5c810498d8a86106c2d987690b2125b674a84071d1d25264428a0291df026c36248ab8e7222aa442c9db0dda26323d9c5a10bfa3efa3d6c41d0836149409184fa8d7714a42e446b98f4e17922ebc419083616c424345d38f7a15c410d45c98832106c04e85b1090516262f48ffd16e516162d285568aef06342fa8f4289a309841c244a78bfa155a1efc2d904da0c121d0c6b921c90c0e2cc88ee86031eb42db87b28547028436182cc84b318947cc821c848344bc31240b98b6e17147f94093817602e45dc825919ae35b40498cad1a3a05646524093817202ec5dc825919ae2e1468e83df1936024c1208cbd0b1215dc5c481ea8483185430d82411a39024e05d83df01260c0c151825306960c044e580208603129c04d80bb04b2129c07682a306820f7c2c48577058a09f40f5815d1b2a0c044a483a0894f185458b40938c2a162430d85770082024c0f48b2086070f7c12c8087810e4482151c3df04b20a8c1818311058a32b40ac8d1c87bf29f468e43a18c2e185430d8b4b169a141c5a443018c2e186430a8c571892141c62242598c2a186c12c8d1d0602096468e83a1197a129a1d0cd1d04b2099c134824d0172185430d8b8906ee0e0415183a108320f7c0ac814f01822b747fa823c87bf093464d85d50bae0f7c66084190b0e1cb426886db0cc21b6c20c824d0b0a161c18883170d52331c35d8163098a3bf21d0cc9b05c20e82268c5d50b921edc66e43a186ee17542eb83df1a3a096418b8577070217247df8267049a02ec30c86150c3632f411e8add032a00844e789c312da253c89489c08607175c2ea8b1a8547175c2ea86190c360f8c18142598ba602e4151825904ed0a8e344867f19890966023803d094e347205dcd1d0c2a186c11f80b904b213440ac815d017636540a78cf3110a36942718b1905460bbc1d04b198c2e2e52442c4d1017632fc64d82590172330463088850742331458c8b689453094c12883e292931d8c8f844d1817632fc64d82590baa161c2bb894909a21afc3c186b9145236945c4815d029e33cc6ca8b27173209441eb86db0e5a19825ccc0bb129215dc2c3878309a228a46d282591712053c679815d1b2a2c9c0ac8133050e326c2eb85d507c6094c1a58add06520ad41c68041004202bc6b68d5d1a660ba48f44b278c2e138c4ee4b1d8dca198205dc3c101752c5e30d8b209123016444848c7848e231a56ec5850b1243ba42ec85d06911fd603080a281770f0c65483c3162e0f0c05d87f504b22b7401c8061014605645cc4add8efa2c9c56e47f59936175c2ea837107be0c441f140bb84b21fd401c8043163a02ea3fac0bb01721df43fa82770d0a1342657c15b01f102ee3be8779017532a630c86150c3629ec5d08b23175206c42ce83f30ec6456a58bcb171a29328647b8410817709646a68d991b52091c34886670d5a2354788827f118e016465d80bb19e5326e30c861b0607101418149499292134258cc3791b4235b417b8d32910b161c2bb8cd087430e8402182770d123312177c67f051b010c13b4259999633cc58c8259051a332c65f85d70baa0bbc64d8885094d2c6612c828d1996338c6668d171a2a101c1758d1f062e344a12cc2591a3912b67988d8084b309641468ccb19e6326c2538d8d0bae1754256888586ee2212256cc9b01720a8c5b4831d0589096612c828d9996185430d828d095a338a146cca1051a175c2ea8ca907c20c4c68e80b919ea29f46b68b1919c132a6146830299430a342eb85d506e22c6e1ef8302851b332c679828d06e2) (ReplayFast.packedGroup 6 0x49060dc81eb138605540fd8228994b149465250ab837608cc08d8228831f02742d8860308522ebc294804d0906065c6bb80ed215501fe0b5818e80ab015403f4a5188c22942582c5e90bd617bc582523f83e23e7291ec5f90bf631d212cc1f104b148ee28a80dd244e47168e2814a9ea73d4c6be52399da2418a062c1eb03ce017401d80c4a46f00f491ac67f04f133b62d3819d19d948ce3938350a13317dc06d909922a5350e1c08d42a4630144012813500f948be33488c70846222441f522d83ba028a6f4c50f0b690bee17d8de8894710040ff87a10c32128a686cd0d05c93af60ff87a11d7a3f2a820c5a720811b9628786e4a39b0e4474444ed83a23e2c27650e58bf63d3c7b7906321ca3e8247fc81d11fe418c83d90e582ea439236bc6db0dae0f82727c37f1a2502a603082b30151390e7218e4f052a38ea17dc2fb239a0bd46fb42fb85f60bdc6f64de99caa37a48e6522b8d4a4442914c763074d489e2f585150c49489630785eb21f9488e0b781a2a1731b0c05085208adb047c11881631d6a06fc07544ed89de13b42b690b8994b048465282370b9a174427d858d045148860dc8235045d487e22f8422a43b0fc48148f86a4370fbc0da921983e23c3290bc3c3208f411c0fd89c29ec3158c7b0521587ce3e72909c5ef0c45185e790861688130eb42044ed38d7a1adc7e845b58bda189210fc21f117a16d2665c7510b4a3b4a047c08f1995470e1dd8f48968f0fbc5a34ca5846e32928d2c5952385326e2cb8c9a99830534660503d837a4692631c1b1207923f647e85548dcb145c631449989321b92407c5ed101e36ea906c74d0aa9430e03786c3090d34960da91fc8b6b042c287920d0c4e16e42da8561043a430c69252118ed22402907c71d12010866085850f241a18941f388bd0fa23ba40e88709043110ee1d6840c807f476c01f843b0d0e1e0a8ebc51723ad48362878625043e22f2905c6b7089b11342405151875a4542904c70912030ffc88248f79fba10342e2890110f91a761f9887b110223dc7c58fbd0d3a15aa903c787240b0eb47bd4de985f237a2218d163086209ea901c7870f6147be2a3854506a53fd638e91ee8e773fd439d52018b3a0ed48a851ff85c2033a75cc8131fd23ba44608eb8a2cb01bc8465087a2ca30ea166c3a10599400603a90869d73466c2dc9000817316740d783fb0ec646d405c85b91d7147f63b18eb8a3f716947e45101a2022452843c3b7039d15be39887351169087e0e88ee90216087c10e856f210d47ce0d7821e995316746dd45238a4632a2817c3bf205d44b624d80ce9aa3150c8964c379aa222f2522ca450a1e30da8f8d1f11875292628b850b149147c628b8a4a9e8b17b47a24cf584a633d2046c08d1db547be091851f23cf125c27e51dd8dfa1eda8e3c78d0bda36ec767cecf0f61470e2f4854ca35b151c2a28356999b0a0466651ab86660cd45b4502f81423b6a30bc617205d440e2198556a0ef145c03b90768433440c10c51a39112235a10cc50f0431440e2b784ee8a371c7424b851b2205119e285846723b13ff61df8ffca32f09f43848328a21717bc88551719636313285acf21216a00822a8c1830aa145ae007801d034515767e3855d0b463bf28b2c50b188d10f6341843ca2c33df48aed0f50819456e45e91d6a2af21e4422513582ea3ed2899c44123ae22f40e890dca25f4424440512b8a162c22894c87d082508060ca8200a2430b64192510f836a0fbc10f404d8b62067402650f9a04e3f1a87ac87d1e9e3de2877c8ed0819413e8278ea8a1cb1cbc6be50e184d60c1286dc293099932a62258ca8a067094c12883da8eb31d6481950cf8b863aaa662ccc5204543060328284a15b1a0c3408fbea14b09848d54f658a3e3d9283fc0eb060941be1fa8ff2a07f44e48a9503998ca142c63e4cc58b1a33120c3c5f3030d40ae294842909a93fce2f68ff299a3103c435821084030804668500f804203ac08c81609ffb025c0cd81e29feb190c4784fad8bf23eb27d7cba7065e2f527d6c0df04213e361ff8da48eb71d6c218c4310ab93e263a5872c9e670bac4734ce7916221d2468c8d119ce28ba796c3490c6a097a793c333081d3b9e06c8210809b10bc77391a3236e0132786cfaf04353bc628290f49dcb10a42d18d770112120a76bc7e114353b262f98fa099d71e3467587ae9d773e3c6dd4e818a5a1c1a233c4671181393624c82e30dc936ee2f686229b6f12ac3d84db3895608426d8c5f71f5936a621f90da9b4b0b648d64d7f891e35fa227c1bb089d128e25185e49b3332345db8c049b2b17dc8b747578eae1d243304d9184c203441824cf78fc21fea5dac307060a1b9c5da44a38f4233dc1f086e3094536362848ecc9aff14242754d7d8b423cca6bbc41b1e5922ae34186790901061e0c388aa9ae71e1c3c68c149ae31cbc1d583869adf123c2f84d6d918e014c41e4d69865e104a6b3c2930821217e41f885f069135963ab87491f51358e3f388429ac3148c7604567891e074444b85672009357e6af8c1107e630ba6afc3eb07f2315a6aece4d1d0a0d84705487790ee3e826acc6a50509193e322864e99af093c66b46b98cba196420e86b89aab0bf45934d5381420b2a6a8cf8b0f81353602590e09a930df46a1c04704f10f56124824b07a935060ba8d3f84c2)))) (q (q (q (ReplayFast.packedGroup 6 0x219c4ab81f3076a0fa4806887b10fa21c47a78f6f0fa627c43c685fb03da454c46e907b07a21ec41a380b305e623c6366866d0e7a452c47848678ed2186420c90cd0b4a334c0d687d51d5a155c2ad931f0bce1cbc3aa899f0f1a3e84433890703023ef47fc899a933f267c1d8914f13f53ab63ea87690b4a186466981ad02ea169420c90cd0386004400f81a30eaa3efc2f383b51d5a27ec47c89629d5b49641da89591f6a21ac8064867a4b20ed41f4899b1d5a0d0c433886910e224147c083cea63f10642538963263b49644ac531b8832004400f84a70f664c663aa81a2a62f1e6c6a841878b32061a98ac1831f6d4bde2d292f6a62706e44c652f18eaa48da6a8c61b03fe354291bc5a725e1431e16092369f9b03641098fcd103917562ed85d50b211c56108814903de431a389c7130c721c52988c15d01fd4c3e34086609c9f0af4727530d8d9a2d22985c4c701f523165dd88c4a613091c34a88d2a333466413c53078d361e0a982c1b925814c0e11b8ee4a0530084878927a94c740a45e14a1594c608e450a53018fae2f5297fc28b1ce91cee2a8854f0ce61cea971c79325c54bf62f084d2a5f740dc94f52f9876a2ca27ecc3b51fb14bde3aa855aa5eb0ed45dc52dfa5be489a979c0db244e3b4410552f1833e156a977c19f253d4bb60dc82331fad4bae31192e98aca3db280bc1b5202e48a2973c7551af92cce3ea8b32a5cb06e408f8228a5c740a43df4ae78faa2b9a801c59f200548ae8db916291eb23d491552e1876a2a0a7a0c1f120be3d0410d52df9da245da70ed01125ae20a2708ce1d054a3842757d01d1d5d40d61d89034a5bb0ed40d88fb39fc63ecc824521f8056487a0e0c017003e070466952db9cd20a8472c52d98a52136296bcf4f22ed4b562ce81b120014b4e41790d4a5a3006c00f82051aa12ef65de81f310ea208c82c4f9f87d23e7a967c0db2382404a7f5cfeb1f6d4b36028845f00fa236c3594eeb80b23bac088880510854b2e2638d26817f011405f52c98cfa434a963c1e11ab11cfe3d4873ea3f30f1c1ab405f80be075c05151f7851e1a4402c91f89c3f1a4402c91f6994f05ac6534de5a58a38846f282eb1c3d4b1617380fea587236442552c181364aca82bc33520ad4afe206887f257b3fa47db52bba1e223aa95ccef30ab5341e2f781f301b2341a2b5c90f10521e4c2b58f6ca56f090c11f81b9216145f61f783b522f94ad684b85909e1b07e478652b38b660f140f54ebb9d76103a958c3ef07ea304a8b7c5fb22dd4abe2f780d9066647122a7c1830a9d4ab62f78fb4986f30dc7fc52ab8fbe200c08852a984c20e226cacfad0b8a3652953c67d0ab54a960ff85e4a54705d494f52a184c245622a8c5f50aa13cf60c083bb1e7a082c4108f4f1fd221f40e3814708253cf60a2814308263cf40e3529f8eaa47ea94ec5f50306083294dc6c3250d4a663b484269b1b17e406d8d8ca28718442fa853b03e63f8c3c99142a52f40dc7e352958c0a1792949c81d1e9e3e2c45f87bd0ac6188a948c5b3078607a253ec1b9046629f2947c1b907fa42c290bc5b3242d4a3604b81e8a5171d5482051c5a38a18924b6c96d1cf5488e2e084650a961eba815c09b03d13b9608f8cba82df4a242f085d10a522ebc815818f02de488c0768ee5206d4a262f085d10a5210ac07984d4812b10ac04a8482a197181c37e90caa50f16bc2445285898e46fa92dc1b924b5350e3448d42a43f19a490f528383fe1e8420083e0a48f1a54368924691973c444238eeb0c72232a8fbc27f23ee1ab276cc403025e1f442ef85e30a0216341184b2d81423b62595c1b7032a42da065ceef0db6032c1724b299f223fe2572c5330aaa14d2535ca7f07e2104443d88811f163ef47c38ae514d62cac75487d7165929ae1f8841110f63e2c7c38ae514fe1d8c43e8f4f1f0a17149418b2911023ef45db87d714d63fe45965283a0b245847ad8b2a966305d46be4ae5966229fc572528184a609441f2527f91a22ee493ecb850662292a8b6c3e916853b760dd8edc9c83093c128832885d339048b682e91cdd39067228e5505da39020e6c3b700ea073293dc1fd045147f60da81f123f934560108f211a2949e61d68f4ca0b317d482c505b8466416a93bc6070dfa3afa93ac5ef1e8543ee3308edf0e8a0d3487d5273857228c289dc181227549c63c983f712a70d0c4a98bc283db1e340f64ec583fe3b12937d12f081d44262b19108a4db3e2c7c3526b876a104a934d07b02ea0d043978388a4cf0f0413083a1058d49963c39252a4c7429c3304ec587fa3b1292dc2350b5a496c91052618776060492fc76307e2458292ec79324a5496e062822aa4b317b42ce912f2485495e43e900c90ef1e3443b5255878a109a85bc3c31f351a7643d869d11da3e2c2b190b6a4a70ed47bd5125a24a1f42928cf4f1f59493e2ce8b8888cf166c22084669fef03bc07b80208257141c095922511793e8e1158ff704613cae7d18e2c90bb18cc31f885d04bd2c762a185450bb2176c58e436b9c0638c41b58e269da73b4c3e8443588e210d23f2c54b0fca3caa796c84b106e2184796524d8d3e01a6035828500d21642925c2ff198d06460b58190806719d41b6803304b949264228851248f09fc00282d4a48b46fc8de8482a4870ed48064fb7876a3eda809c59f2025) (ReplayFast.packedGroup 6 0x141c2f58133090e030c0ff8ee507fa0522243d2ed1285030e3b1860f0b3a06c41da862122be030c45e88c1119216f480e8fe9110622bc1d38fb70822110422490db004e0a4c41e41c18a0e07fc77283e70f720fc40a4c5eb0c3a10641198625129e24d445f88c11f461ad47f4858f0292270486687d8829306c42ce81830aa2412484d8a870e5e0eac4dd842712f5005e10f89db003605244ee8973010626d44e585070bd6189446488830ed218641ff89010e1244cc4e985af038216bc20c841b0ca6005c04e85d7090e260c14283ef0efa0ecc7338d671bad05264ee89730292282a32cc09d1db5052628385eb048103ee2cd8ef103a224aa00dc21f01f6006a098c8c91012052200dc61d0a66005c00d813113ba248430e897313b608fc4cb40fb81f6272a325d2b7197503ee10f864b12c62774490861d0022006c32c80fb0a66282c4ed850f07fa3b1435d80dd01b6252a35dc3f11bf5196610f8b990c97192c3e98a028c97020c4da87a90c96196437f861d0a662774490850f0d7638d444289d90fb11aee35d861d04851aee3d4861d26261f6210fc6bb043e248239ecf990b69087e4e889dd12c628dc10f861d0ed21e8439e8218843f28dc4ee850f043e0fec4914a3792e6258c9898a36973318743ec49d192862e644ee8dfd0b3a143c30e873d0c4223047f4896103621674756818313a2404c1da89c09d5b06c48018fb713752e662ce89dd0a1e187420c841b0b5e1cf46fe862111823fa44b08b99036240040e490c313052e660c189ec93433d5427446bb8d76258e04189b48d7725844d089631d5a1aec0f889fb1f3a248e1f789ce8d7707c41fd8b9901723e742cd89430d76248a756c9a112c6418450549a1934225ca4b1c9a112c625ca6fec4190022007c2d286031f7e4c6468ec6030b09258e4b0861d0e7a27743e989630c4a22f477486f9139533ee1ff87a10c3210742a18da50bc9258e4b0850b139607c44e983ef12c61aec4a14963a0aa3fcc4b149a19dca08cc51b87a11aa2180c4d089ca95bb0ed48a449a192c226844608fe91286167498a89ec946f187420e854315ba1f62506c59d1fd526867fc8942925f060449789a093ff3ffc45f49d98f4235442008da493ab05d4979499f8bde410a4cbc5091bf9264615f8d48928b08cc0dc8944930b08cc4bbc1b9204525be89c8fe2920f0fa448349598bf6418c41289091f4125162019178927708cc8bc44a7894e2c9c3d949398b2a33ea49bc7550aa924be20c817503064bdc4fa492b917a3472493c141196d24968808bc28baf028436185d68e7b1cf44ac85fb0bea266a491c41913a243344ea473d8bda3e0235cc99722f6273a041c0831395081611b8fce81070814041865d8fae280a102c0830e7a25cc4ee865d078e007c00d82050d71208e3c685fb22a6418c3d8802d016603943fb8b788d731ea430a83c70a86276c2ff86b88cbb1e340fc860f091e19742f888291d551e9e3ea8a0a8cbb1ea430a83c70cb219743ea87a713da17f49684083810627e239ec0831046250c39e89f892371ce47b9473d92c24c4c11a85b30c3606e46698a0b0fae280c3b985fb1f0e3e6c40f890e8d731f5435c45c984664c12041c92312e6277449189250b92106448d873d131a06b47b68ee9117a3aa40418ead219a27b2041c5ef0105246e4ee8923124a17247c08f5c8e7b07e41f5861d08322834866899e8b9317240da873c8b93246c2e48fdb12ed246e4c681ad0e7a25ca2e4c5ed23b218946f4896f0a06172448d473d8bda1e341f581f91fba3db478688291dd221cc7b788bd079e0f443d88fa11d521894391835f0d9a0bb433685070e7a3c5c37749259046250a491c82313ba248c98989250fa62512492c5ed0f1a4c4c1e3865d003e0fa41ab8937124a07cc8e88dbb07560eb41d988bd117e2324497892710e23d3c7b7888307a2454c7da87af081e0bac0ba872f255224aa49bc9250b2a24ec2cd89370abe1e34008801f03e6255c49c8baf263215524abc507244a253645e85b49247208c4ee841913fe17b4491894707da24947bb872f1786464448785930b2a3d3c49d8a371f69248e2f6878d078e197400f85b306ae248c45e88bf11923e2c7a78f6f11061ec43d78bc30e5e25344fa912713420f0c4b283e90bda454c7da900d081e0be40ba83b313220e241308984929b10642ad913512c9248e2f6878d08323aa4491881d104a21c47c589090f5e0fa45e1872f13ea48dc4a68f951341248e2d9894d0bda476430d81b919a61d743c684191f6a18946f481750a06248c1f689569247248c2e489d892af06e47b98f7d0e5e0eac2ad81e70466295a4a6c5ed083225944ab8f730e5e48dc903894c93ff208c4ff8a0d128a2f0c48a8fbd1d5a3e062f785e901053ab64ee91d913aa1894281850f0b9229724ffc419219a27b475488bd1f162f0c5054867883227b48668a029047219c411499f93fe3e744fa4823933e3ab44b1808312ca2f0c48a87d710453ab64cf92dd24ba27ee20c89f5219a28324cdc41913351cee1dd873a933f267c3c689fb24ca49644ff49fb83864c6c92989f4933f1e3496e925312c9266e4fd90cd13c9020e20c8011003e006c00b8083219a258a483c1f91f39208e7de88231fc63aa44ac486790ce06c41da8fb30faa4c7443381b1076a3ecc3e9896290cf)) (q (ReplayFast.packedGroup 6 0xf341e38d7b1a0a05ac6a5802d05d602cc167863f0e121a4c42587e121b632e468d803d057a07746e883288c7f362412682cf01a215142a18da30c7609b418586d51ace19846cb868d052a1f3c05984050646085c67881371dd518ee6d18d8905d602cc1248bb90f9e1014191821719e204dc02c840d022221ec4018f8b0fbe1efc4c746359ace1e0a16bc2eb016618d416b8d311af60dfc68287f71b4d0b5e17580b306b200bc16b816b1a090b5e42e8f2d05ad18d617580b3059e092406883590bba17642a185470c6a2134419873f10c200b40b5863b0692190431f8391071e0b5c42587df009e352c12786a306420a14067831f0042099c69a48618c6a0e441c78cff063e3422426c84705a118d631a8da28fef270431dc863109a0b4231ac2eb01661a4c425884710a618ec47986351a091cfe017829d04ad18d6430883705d602cc1248359005a05ac1a48391071e18d4320825f0fbe013c3fb82870e7d1fde78e87f719ca348c18e8d3491e70bac0598693108e214c31d8d9706730aac19c463b9a0a02cc175869310962364430883707560d041248359005a05ac1a48391076618d4320863b04ba1f7c02786ad11e6336469c48f39b2e1fde39f82b51a951cfe5188d4a8c9f193c20f80d10cfe356c2ec85410b960bac39f84db0fee23cc66184b5169209dc5e080470a96328a5a4c0d1061523ce0688d5b05d60c2c06885cb083e176426d854104ee2da402382a91a0637146c147f78e7e356c175864f006202cc65c814111e6360c25a930d0fee0392479cd5b0c9e098465c82eb0a82160c2ba88f302ea152c0e281e9150123ce6ad867f056a32e414386730062105412685450a8632ac34c86610d8e352c0a082eb0166014c5a4915510961fc41da807a8e7f356c175864f0ce61054059824d0a82160c2ba8d670e7e0a1c15a826111e632ac0ba854b03d24bd45404cab856a0a1c6ad82eb0166368c368869310a232d46518cab06ee4c243918cb2996b0bac0598ca71a9523ce65a8d85194e351a39fcd7b0c9e09346b38d5b05d61cfc65c8141006202cc6d18693194e212c6a587f10d3e13746e4845500f91cfe1548cb88c9f19cc6ad80b306b2093466382c105ce37ec6b38e370a9638ec25284af1b46364c349847d1b92212c32788f30e7d38ee05984cf110e211c3498da29c6f37ec33984151c6e12bc66382e70582356c05982491c761b44349884b1a0a364c1bb847d1aea3724391868d119d38f618e80ce9c7709346b38da29c6f37ec66382c10062356c059824d1ace0b9c33984150cfe09246828da306ee1b446ba82d50e46212c44588cf08461a3422a86c49bf7331c1738d5b1bf635ec68283771aea0aec71ac3911a9537ee6ce854b01660404443884716f1376601e82bd2459375e2528d4c9ba3054c6904dcd88aa3bea6e5c6890f051ac6335828f0d61372633c86c49acf1a646b34dc58a9612d45e049db88be276a6b3c5450a8619e488e4d5180a204ec03e4cfb8d2a2c7c8ab8710999b01642718ccb963e210c4028112995f39fc6f682f31cdd32b677e8d431f7d02862d880a11ee12c660f88b18987b30f42108c4e994f1b442668f0305a905c60b881a494a307fc88d469d87e61a7251bc14714a127762008ebc93b700ac91749d98a2a4262491c59f20ed00de01b89228c170094305421f8b2a087a4e9c5fb240524e60458ccc8a9f16642a745eb8bd624e24e8c2ff1e3127061b28ca693771b547e0415182a24a122a8c5990aa102a601e80a8932f17bc91e47ad8f5a005a4c1c03d1c9d25963018cca8acf183c2b344318c0610c24b1c5f3224d253e2ce90509297036c2fb8f4f1ede45dc10585c502ea3d4a4a4c1f11dcd251e0dc91d3022d24ee5e48175125f06d47a0492b8072030465749238cee4454122437d808e0df4139491b8c06440a489c9131236391c14a8e5692370a3c1448e82922739b472e82a11c791f9633987e4852f0a5c4898dc505560aa46e54913852e372472c82ad1cd10a5e14b891305260a546ec4913852e373414d8e74852f0a4414c82971ba1221648988851c860a4414c8e489227244c96d829d054a397a489ce3b1c6e0aac71f488585120a3c97f48178c3617942c1822a8f4f156c304442b89b214d421584da8d773a943188a2c8cbb0aac35642598bde0962329d00b0b1e3f2a300c71d1db1175e201871d025e3b643e291248b7b1c740dc8403025e3b64118858b212512ee11b852b1959121e2ca8f6a889309841df82c4884b0efc81543818756414a180cfbf0702155a10fc183213908760dc893a8107181498b4017810625cc00b89ca840b07c410e4017802e1f5400b89610df220c448b865d1f0e282a0a4c5f31235030e7a79058802f005c4fc4083802e27e44e5808301861e9c11a894312c24c6c1da81b1136a27b482488131f163e1c0a48a0283830ed440b8fb68293180498b40c393961e9c04189b51faa1f5c50192651285006e2d58204802f087c00d80170186276c4b181ff13ba141c2f5848f042e04cc30e81490ed21f4c7e587a119f61c246a88949226618243128549117a22fc0e8889b1ede460486e84b70976112405880310222200c44584250ce60c0443341499396258c976894712ca0ed40d8892f11f1030e04189b5043e006c00b89db13ba141c2f5848f03821d8c48981c10f72) (ReplayFast.packedGroup 6 0x95c25a8d8e850b150412b84a509660a146c9425798c21b246d1402f9b3a091c08080e501a20c3c1ac802f022a095c41a885510761fa410480571ab60b541ac867116d215046d18d9719e21b2417a8b9318c2363c22a84a5086e46ea142c67d086904560728d3082030454072c20900ae356c2bf858101ca0b4416b810105090b5e16880e5048e082402b8d5b0afe160408082d685a30394123820900ae356c1688b6905fe0b5e2a08d9d1b46365c364868f0cca1ab446b88bb05ea1bbc6eb8d8e85a315fc2c082e7050a3bcc6828d970d0a0e246c7802d04ee1aa401e8313197233c40a092cc850b0be46ce4101a3520e22072c0d10b960a142ec839109b6091c2a080e5058236746828d8f096a2e342a587771b4d039606882850722091c1048d9d197234146d18d8f05f20504012866f096a0bd447188e511161fc43fe810101ca03a4002818300f50a1602b8d5b0e0612944e883890d3e492c12382090a821ed46a58cb91a0a368c6d38141004a436c029883f108622243f984cf05a1091e02b8d5b050e0a14149824705ae0bfc1e542d785ae0a12123c285051234c414282950522091c10480d11a0a35ec6ce8da31b2e0dc41bf86c90d2a0e446ba8da71b1e1c8c336854b082a22d444781008797472465c4285850a352a17ac6c9096a1bba142c2f5050a1a7c69882a11b2d0a1617a8287050a01841e58d30879315142a382d90792374a1e5c29f19710f2612885450a860b74987830e85eb0a1c17a8b7b19720f2402b8d5b05ea0e2468282a9055a00b40688d9d1b4e35ec6cb837106260e446ba8cf11b1e092c0b580b100a210542a587db110e04021e4c37f19720aa46bd43918bb215042e58d4d1df611c426c438984a215142a186db0d0a198217ac69f05ea0ab46cb42f59972191414380571ab609442a18547007a018464f82768413015c6ad831b04110a763bc838a84ab0a542584209853a00bc104825505ea34c21bac059048e3c443ed863d14590bd617383590512095c41a885519e20b5609b833a84ab015c12a8d5a8413015c6ad8255053a00bc10482d505af0a2469842d586b234c46788059026e02c417a8257106620e43ff87fd177204447a68f28853b015c6ad831905390b4603e8dcd1b1d0a7614e837100ae356c18a8d751b120e746a5429d841235ea12ac3151a95082602b8d5b062a015c6ad83191a960e5c6c4411585ea34c202bc05704a6095416a86a3053a0eac08a838d04120bac1ac8d3105a2367208ac25505aa1a8c14e805704a60b3c06885450a860de408a82d685ab034414e83ab00ae094c12a82cf0b0215d416a837905ae18d418542d79a0a15d41d5858105d61e0c2a085830aea331c57181e917a50b56068829d07560bac167838d060a1ddc163c2c7110a2da2168c73f1e624c3214ec057053a35ec1b88d30853b015c12a82eb059e0d642ee85db053a212c41b8d81051246b41f0831f1a950a7602b82eb016615142a382d0805f00bc0168cfc80af015c6ba425580ae35d416a829d06f20dc417580b3059e15046a58da31b4e35ec1488255194e365c65c864f23b6363a16acd31053a0d6402b82d705aa0a246a542d586b20bac05985450a8e360416a883285af0bac0598d791a8a34ac349828909590b5642382d1a3f20b4214ecd0500ae0bac0598359005a35d414e837106ea368c6988da70d2619d461c429d80ae35d41ac829d05aa0bac0598da31af634c43498f310e7d0b561bc8da6853b093c16785450a86150414e82d51b2e1a7c15a867f0c9e2c743308d8f1a9a1bd477942d58e5e0e3214ec72f0b0215d484542558cce368c6bd86932586095212fc68f0cce197212ac68f0cb90456136911d0615015e6828057005e0bac059824906b205ac08a86931096213c41b825704be0a1c15082890c6e1f9c0278d4b1462365a08ac11500ae0b5c1e583c9079a0f1c017816b04aa0b3c0688d4b060a18ea08ac05704aa0b5c1e4834105d602cc1ac85450a860eac14e873f071220cc41d8835108e22e442a8693022a093c5bc82d50d8e18cc31c8391063e36e434086610d3e1ab46da4391849e36bc6d686a3041315142a1911e822b02cc17586930722355c6a78115026e0c8c674411585d60cea02bcd3105ae0f2408a82091c6a015a08ac0571c6a02cc1758693109e1c2416b83c906821374136826b087a1a7c05982eb07560b3c06883871b2e0c2c15581151a3632dc3dc81451b261ed431687d8887b093405982cf049203442ee85d90a8a150c2a085470cc22c7437a843d1a0a36246c7802d02d610543f3804f1c7a008226ec4dd05d62da415582a91b2e331c65c44dd850e0acc4938cb880af0bac059863f00ae0f2c36886931096213c6bd87fd05d602cc167824901a215041bf82b11a0a369c016816b09ba363c6a68ef3094a0c2c07284c5028a364a26ec723082a19cc3f388cf0d1a13721e5c2d7079208266c4831f1b45015e31f82d707920f2c1e683c700ae33f208ac6d10d261a3c42888790e1d015e6968d35005a327413e82eb016614e418f831d1a7a33943688693026e213c42887fd100a21e479482090c82101410b8111022a013c02b84e524e622c469c886f0d1e48a4387464181660bac69e8693108e214c4288879109e201409b86d10f7232dc19e870f050e3d3434684dd022118fe69882d70792))) (q (q (ReplayFast.packedGroup 6 0xfd437c882910e607b41a08f6f0bf63d0c0ba86351e9918de5bb81f10bf606d43c683f521aa3d04414817510e63dbc1e783410c6e0f2c7d08a750e5e0f0c1c346379e9618d66b88fa0882b2dbc31a841515ad18d693c8f7516e118b6301910c8c5710e42ad45d99ef21ec22e5c78b0d961ec22d0c3c50b42438a098c13116e516860f181b9047d164e3d083e4870b17bc8188ea882e3069c0b883848b0b0efc946457f83f20fac87745758b021b747f345538bf642422a1c7b31f4a35f229cc235037242da272c40114a113761bc8d12899f01ec35384cc896b19ac1538ea488e30a6c23844878e821cb2238c0251ad910de301906c885716bc24143cd80a6231c230802710790b1e18482c6872316848d74365849e09441934257879222fa01dc42b072210dc01d879d0f42095c23887d506a2314c3e4834322e607cc3c284870f923a1c2d985fb0b9e389462683c9079a22fc7428625072e39845a7824f0b9e0d942d985db0c3206e411986a523e243247e8447180762fa21d7c5951eb1095e3ea843708e21e843ce83510ed210ac1c8803b0f3e178c3c285cf0f8e1f248b983af154a2d3480f82571f46312c3bc877f037a46ba1d7c34322e644ec2438935126629b45518fa30b4a16340de91af0ef21ddc3a88e850cc20ebc354828314e912b62478ce71f2911c62158391086e07cc01d8a8b0faa2f9c7a88be50b4a0f248c3443d801642ba21bc03b0f42304a21acecf0c4110ae01d8afc84af0ec412b44159eea2b22205c0791e250f2e0fc906e872300ec3ca8c58871319f433d8fbe86cb10644c681d30b090d8e00680a685af16741da83e923a102d63ea823e80771e5401d8c07016a0d8c2f187c91fe208d4119803b0f421e741a885d705ae28ec6008aef0f0a17b41b288bf1ede1ec43738f4f0372178c7f88235046607cc7da915322ee05d40688173002e178c2ef85cf133a2fc421590f286cb37a45fb42d780761e845ee40b58f4200ec16b87c90076362c6c38e2d0faa08fc099836516761e140f885fb1e9a486c37c8f43076620a47a78f6f0fc608443d880b5095600b417c88e686cb00ec577436380760d8c1da8a9086c71e8401d87d50b9e1e142f1836306ca0e245328a8f03e647448068f930b2621f41e48a8c87131e8401d87d50b9e1e142f1836306ca49640d88f4915da2ce47d981f308063e8c5fc900d0afa0f2443e436595d22a2497c8bda86c70f9c1f783e915d22cd45448bdb0bf60ed40d88fa31ff245242be81bd117e2f648a091ae85af0fa41f78b3480771e843ce803b06c60b5c1b287c90faa0eac1a88e8706862bcc54e8b2918550d9601d839085af1f243ce87a105ae38341e58e9906ca0e221e5c79d0f421de4745835d07130d4474342d783b60b5a0f2d02103c90d8e01d8388859302cc473403b87ce1e843ce83511f3e1f5401d422b837208d4115403b85920f2c1d683ef07ce178c2e78363086a08c475a81b9235e10dc2e785e3046206e475a91af0b1a0eb43d0879d06a21e7c2ef87c70ef214047328017049e102c1d68e85049605d42a9803b082a3a3221bc7a10f3a0d4413e8779087910d61d683cb05920d8c21b87a10f3a0d441f385e3044a10d413e843d1f46173c1e64435875a0f2c1648363086e08941f3879d0f3e178c2ef85db0b9e18643e28ecb086a0f347d1443599a6399412786a500d610d4330443787ce178c2e7822b231e06e421b91ae887b3a141ce8e64886f1de4713436385920f2c1d683ef0f421e741a885cf12d625a421b8e271c4a1de41ce8fbf06c6386c15888de886f1da43d0879d06a21e7c2f185df0bb6173c30c823d079a3a141ce8e650816074c76586a500d63f4421ac7510d7d102e2c28fc71aba1a1c69788de879b076c84142c985921e843c287d5079a23ec61543cd8f4230921e5c57d0bc60f9c1e5822b0c5615f42d98fa287971e8416483ef0b4a164c3c28acd1ed62d021e4c5fb0f0a173c7a78f6f041e22543d743918f920b5e1d68e8a85930b243e4927905ad0e263e48e2c85af1e5416b87a1168a1e741a88f9e860b0c148b48bd4868b1a6c22942f587720cd473942d788061e843ce83511f3e1e843ca8c3080770eb46ff8e851c160d140d18023008200ec6f88dd5016204d402892aa85931e843ca879d15ea0d441f483431d0e0b242018ad285a321c443d42c98f2a1e8457a834307d21e140fc83cf25a621d2123cae3048e2da41d982c905a23d345978fd50faa0b5c5198a3907d22f0c48b888311a2102a16bc24716d20ecc16482d11e9a2cbc3ea8fd50f5a262c5eb8bb3242e45ec5d642d1838608e411a8a151e9a2872164c24716d20ecc8d582c905a208d45658a6b16650b4612391ab1c410b2612391ab16d20ecc1f7921b082221ec8598ae6848f2b8c12387d526022cbc0f88f68853b08e48754247878a1f5498081b9046a3f547cd8175048d0a161d6825786863a12123cbb317ae2f0c4878f4f20c62b8a104c3fd21e504563c983ed081a3df4884888082030b243be82c481cb089c0ab823e80af0f0435f402f822a091c072810100ae356c2a28547005e0a0c1048cbd06ae0a72104c2d916d1045608a82090afe1604354802f848e0404072802f00ae356c36d82510a8615143308681071a03441e083c916d1045607287770efa0e32017c247022a08240178d9d050a) (ReplayFast.packedGroup 6 0x16642fa8fb7102a3d3c7b785d881931824064487596362a42430c7d510c2218e53881f110c521be93c8a8e90c72af41f78f9c90c31f5442fd17d16c221760d88adc90a33fac7fc484f96ca2c5c59d484d876a4afa420c261107307b49349062810f09841df8239053a026c0438ffd032a403a419c1f107d6334208dc11b00d9204616c8201077e1f12405c4010c951ffe1da8f4c812b14a40ff8fa3032615f42c68095212d1ff69328c8c8fef144463247e9837607aa31cc639121d1f6e2838c888f933dbc7a78d948f8b0984043907e8f7f1c147494715a49e2f62366c1f31f59190e8bd8bf8886b17b43c684348b27048400b451f828a18920c8d18f21e208ba02ac7150b2601540c88c4d0a3e251452b8bcd0b7a190c683451f8d9a159436d8bfa8323015438a8593038607cc2f78c7105ce31341f485650a3e1efc52b87d3191e1e342de8643032218923dfc715128a164a36dc9e913da485a28fc51f0d9b295c64883e90f261b6a28fc1b901ea08cc7cb811f02ca08a40b0851f03f6005c66b90208c6b03641998cd0832322f445f88711e9e3dbc7da82110f6241ec016866d07a20f3c366863503211b6e0f985ef1f0a249494989170422220c36d471580aa1c54626856517f62d7c1fa8c8e8e2b1f4c38a44d58b9e177c26a425983e617bc1f588ed081e1efc1088145026e09623dfc81d1e9e3ba445f92ea8e2b1c545af473793de27c490b47159efe3242364c09d11dd164e02a8ab705ae31322acd00905ae3142241c0b31e650cc60f98ee684071c34364863a80ab2c2c02a8c24832703b424d8203023247fa02ac1930906187402a8b5f1faa4bb41fe92b714ae04140978643189a0cc49578bcd05b24a0c3ec4331825e005c094810525da295c1fe81ff04021e6c7629281216a0f8495783130ab20efc13384ec80ab18745af8fd525da0ff495b8105025e31349768a570c860ff40dc81ff0c3617bc2d987150c4a4abc45e8bcd03a20b6402a87690b2624048f787090b2210fc2778c7c80ab06e40e1833113ce27ac5fd8c9100aa323a38acec5255e2f32321c50f18f913b604b82c489d71b9c852433197ea32049038c7e80ab143c2da88bd09da1c3438588c9101222fc7b78f4f03a21e1c2f78f450f621ccc39b863b0c863b9c06c87ed0b86082c38a91c5215213ac0c4833100a91c962e18ee6814331f436180a08de31af487d46598cfe372a241cc710326313437886f705321da448087170e3a1dbc1e180170b6607c42f786f907de20a477488ed1e9e22f490d8211041e1894206814502ea140c81c83b314ae196404e858d25364a1c241897f0cfa43ea37bc72519211bc63cd86070b6607c42f783ef11da1dbc1e1874f1d7e1bdc378840d13d227b41d98fe717361e0c32083a08edf49e45fd40f781ee4382392d061191d1c0e1de8d6883271c0c3928ab7032630923a8c7690fa1064e6388b0b032607fc0d8859d0c3a3fe44608fe9191e0ff47d1857d0b1e1d4462683b5039e1dbc64887a10532175c7e592810782005c38b8fa716421afc7d4478b81da22723b7c1ff0c3a0ff47d181bd037e16342be878b0f42175c940801700de2e6c96a807914ae1dbc632478b80de27cc4fa8b9f25aa01e452b8c670edf047c86c47519ff222f47c58f871899064e0d8859d06b21d444a88955161a2bec5678dbb076a0fbc75c88bd20a2073c7f98ee9004e07d40fb910f03260144405475196be3fe445e8ee90df231323a0c58d21611cae16c92828e4b2c2c55b8ff911823fa49278bfa8e071c0c55b872515f61b7439546ef87e20ed42ce86ee8e4b1c9455b46dd876a1b72392c3590e4a1cb239fcec5179d1cb63e98c908e4b06c47fc88c9110623047f488bd1f1640742ce8763189a0ed47db83f11f0a30dc0e7922902ee0e8c20884cd8f1e0a4c42f84cc8e072adc3818aeb15f61c94395c7d3161d1c961d886dd87e2167420686dd24a51c0e55b8ff911823fa49278be51ff223047f4924f1fb21f4c5ff46f581b2082a377c6d508221b762db912e8acb0eb41f491d1201a15942b18eaf10f51b6e0a2840e8dab3e141da8f46870310341c090628abb35fc6d48ecc8603157477e83008abb46dc6568d130ab91b2e30d8353069e47bc39592a48d83010c91a46ad87763572354cb050c451a9e5ce832489630a54258468d80a61a448c444b19e2a12c21f1c79b07c5033e2e685d1019d1a1e792833e88e3117c2384681856a19ee34f90c08c67201442c46318c6218cc38846758836107427c80168ce739cc6f882f91d2519c61a58f1a8cdf030417246658c1e35ba176ccaf05da19941758df68ccb39c4176c2f905da37aa00ec5412529003e007801d03510dee878848a86d704bc00b40198032003407c43698d121b021afc03d04e50a6638c876f12010a2e1458e111c310a2e14c8e2b0516385a14cc28f0532384a1aec79d0e4a1f421adc35b06ba0da41bd866486bb0dac1adce271c4a0d6c1af835d1c6238546a18e028ccb389c70a83671c05137630391dc86d70d541b58ef5001a13721aac04706aa192413c465d83e621da046c1bb0119193e3cd90b48c830d34396463f8c0616947df463d8b5618ba31dc66d1081105620a8b2285a30fa47ca82d1087518e643981ec8c6f12ac4114415842e105231ac6ef0fd2204220ac41515be18dc5ba8b8307eb)) (q (ReplayFast.packedGroup 6 0x2b0c8be8877a6062d9241cc59926290a76351809526060a740a4879f8aee2d9a14ec6a3053a41843d6879f23ca1e1c9818b3b12e22d5c7c38f7b121e0ecc3e48b231022091a3cfd06126064994538429d8d4602542fa879f107230241e18f431e9a05d41d9829d175120e69818b668f3f4c0c04a8b6722fa2b12351c0950fb10f7e16c81ff023e4bb41fe864b1d6a0c941f0832b037e0f7c3518ede8f0b0eb492f47498ec6458237dc3b50de645241f88c048de7060c2cc884c8d9316548c88f93076a2b12352cc9724a62af2325c1ff07fa3e8a31bc3b31e9915ee37d88a0884b15ec2c784248bb31d2459045d587de07c431a45898a2a036c2c445c18766104a2c2c19b0b0913c643e81ef204913be37990a4899749fc71044bf8bea4124453854e8907100c241918f002e0dea241c4030c0204bc2c7822e88db3f2c200858f21610f9620081ff07c9114e25f84cb0bc90e5618386c106150bae00a81b72221062e43b8abe82fb0ecc53c40958faa0252095c71d002e3ea204ac09505d613c40be812b111505f6175809509e204ac2ca85f502fa062c1ca8623117a23247748883081e112637c916c872b0cd419987d30786188c45e88bf1dd221c47a78f6f068b1be45b28b2f16862c8c13088388317288c4838a4082fb1f4c1e185b30bb104ae095817d0b2a1da430c85f50fa616f420186231192220c1a2818b037216cc1e28395180e159461843958b2a17d431188bf1ede2c5c5fb8bdd0a1e0fa47d08e951b121cbc29a846d0f050d16201876900761f443e9861903fe192c18d83e510d6062e0c5841303d30eb431b418b866a2e9c58b8b6e82fb28ec1ca87d314b904ae095876902fa16f498981b90b2a18342d987690bea14ec31188bd1192220c0c5840f08260fa41cd8399076626c46108b77115e170422087190e2e30647d39254831722fc7a788bd03a221c420185bd07864c4c0dc85b30ed2186419a8333031607cc7da914d07d205d40a2802f026e07a42c88edd08921f441b283450f0a1e7c7d383d10d4a0b3c1934449887e1c2438c84ef08a640bc5ca418b88060f0c98985b30ed226c45bb8449176505f6201817c825716543e98a5d1b76232444188bf1e9e22f443885f50a7616f452a88b5148207cc7da914d07d240343c6818b081e0ecc1e8812b0905170620187690fa2175421f8413081e0e6c1cc88ae89e30bac04a86c9180213c42bb8b6089e330040c6803b0ed217d43e985bd0806325464187d10e721c242a98959162e227c61585610c96041427885c30b823d9c82c46c98fa61e745b086c9110d1e7652c88b518560fa42018e7708060f0c4fb89f90b661da419a833317422f44224c4490fa21e7c3ce8282889316f40dc83c30b661da430c87190e2e3e9c14192550a8a23d42c884490116114a45ac4030ed205f67e5817d0c9522761d9889c916339cc73b83971cb50dbe0c6873906dd22761d68b6c90d70c840dc85b3078a47bc2c880670d86354a427cf6f10710d163b487d10baa176c30c878307260d12141c3a124ce1e0c1418fa685d7025443582eb0fa625142ca904f109d225631188bd11923ba444186f908762cea445c5950bea1f4c31188bd1dd21be4427463787662dba175c095128a222c3e985950c1a04cc2fa8623117a22fc4648f4f1ede220c4388ee90bea14ec37c8b6516861e348a981f307d2103c44b83d10f620bac31b488b8fa60f0c2d9905b0bb316543b485f512020a64384871d0e2e188c00b88bd117e230477481d11e9e3dbc44986f912e22d945ad8fa716421e0c7d486ab0d7a2d4c28584e90882170c2ec486b812a25145b0886b128a2d8436487d3128a2d84443cc95110b0fd461548419e9e21cc7b788408d931da448082990e2e1b24435c57718011b264fb89f90b661da41e18fa716421e0c7a683b307422e82145c2330b9206e42d983c3208e42dc86f864d0caa093c12681750d920a2c7da897890c7105459245d9a446083a1cac18d231902563ea85d9012a218a1c9c7690b5e3b4c3c140958bb202544358abd0b2a17d43e986231192220c45f8f6f1e9e22f443888c10ed21804306853b128224f454e8ab3158628440f983e9201a1e344ec81ed1f42172c77387b1068e0e4c1ca863b088e15ca435c24308cf1e842334861a0b221ac20445d9812a176442f485d83620ed47d991491855176696e885d0f42176242ec24308ce176642e8c2a8927217461644678ed2100c3e882c9a32605f618d9282812b1f5443081330bea14ec2ec88850b2a188c45e88bf119221c47a78f6f1106025454e81f307d23ed48a6900d081e062c1d987690fa618045618ab30f1a0f443d8895705e60b2204ac5d90b2a1f4c5618b1715221da47e5870908021e840ff8943127a250449f85f50c4622fc7b78f4f117a0744460860d0a76047c30082991f461c5c75a8ab31f4e06b40df86411f520f7c54287c9155e02540c98aad212e142c22084e9004613bc2b985c30b8212442498765041e1ebc2b7817d0a961f9c028846690730fa441c43df81d60f7a442c5d9157921fe3b487530e8a3ea43e8832d05063f42428c1ff1d6208b42c180c88bb316640c185d910a24b746154877a5ba30b22ecc1830b3221443e981830b3232541da8fb70bb220547f486e71e9e21fc105841301a20be48c58bd0824304847b245d98306) (ReplayFast.packedGroup 6 0x43fc1338783233e42d40108f2107420f5c06784a08653025418283290606103e2a481a707aa08f42078abd10ea29c2207c1831c050f5632581ad11161bec5484329812a021c182832906050e0e6158a9d226e2d0a181c85d157a0c0c54e432986520e0642f83f1157a48fc53843298c9607fc1fe857d0b1e0fc43798abd12863e4c04b83b314f50c1664b8a5f060a3aa445f8f4f117a3ba42fa83291812063458d8fb516ce4bb461943298b66281c50583c3208e1be45b34305992e3aa44608fe910722b12171c74f0bb61e643cb8d3b04da3fec7f39306851704cc65d8fd703fe3b141fe812f0afa163c00b8097099507ae0c68fb4802315240dc821d0466047c1f3822903de07ec0f580110756103443d887d1f163d3c82c8bc31809004611981b90b66003c0f38011035107ae5ed888b185d06ee05d85b303720a2c10e811f0836107400b8cd307ce13ec280875d0a061c2423c4085837602140f542c7824616cc04e8cb11ac241c435e849d0e3643ea0d9c79b0ece0d3424340f7a51e04bc00b81290f360ff40ff928103720f0c100874f0c9e066c1c6803d2521025e3cd92810e9e19041e083e10f060b8c1d04087810e025c52e80f7012a1a8c6188c9907da497456181b3174e0cd453141b3986232640d9853116c906ce5008a03060a041e8bd8c06812f025407b8d1f0d46021c2fa838307aa07cc04b83ed020e18d40848f87243a3dec38f890f122a0cd41d58f4f10e63dbc417834482130fb42d581b9046a3e1c48789171e9e220c1c0410787da0b1c51d86d71242247c1828539145e05d41d98748812f0f5452f8a05141207cc2fa853b0926025c5b3861307d62c6490c8833081e042408581070366036c06b887b10fa1f7c27a8f6f0b96125204bc493046a025c5d481f30bea0fa4430905706523022249cd1f066a0ccc5d48bd7078a281c50582d1181209841828b670df21b2441443d5986626d44d885f502923e1c8308bdd121e2d0c29c8f4f037208d40ba819b032a083c87881ef04510e0e04a80f71a3e021c2fa853b070607cc249861107da0ea431a84eb066a4b8c2078cd119d621ec43e80db0e6221c47c588971ede0f5484a84170d9e274c3b0863a89d7025404380f70706124c1f685f5075207cc31a82c71a3e0fb49328f871ef62a445428a7b121e0eac42043a9a4ca28421c1cc3324ca2a72194c87d103e14e2182c1b9046a3ff49598b2b011640a204bc1b90bea0f149598b2d1f36025c04581750652306c182859716562c5c5f043299f6a3d3c43e8fc4860b26e44db902881ef1a8c043809501ee13ac1828c071fa615dc5b2430594ba32647e98b6507e607c41008a01140617d4808882910563ba47a7886d10f63b9c5ea82d9060a415c5d34305836a1d8c1f981f10786098418280d1041a05d487f838306820ea413e83dd09da1c2401080bd06511c8e13084d1209a0e0a275c0f70d46021c04a872309d63f4c38fc149236513ae04a80870d4603dc391871f1fa61e1c7c390611ef6487448783b306663dbc5918b2f09d6274a391c72318123f4c3cf47238e3e17d47e98b6703e21be44148ee91e9e21ec4a4821117ae03445b383ef05b2415c6948ba88e3f297c7e986d7a0c2288a32ac2d91b2103de3518087012a03dc64c8ac314ba060c1f88763107206c48be83b5102620545b2901d1f163d3c914865504fa3de43e1870907fa343a32dcfe70f050a0e8bf90a505060d343b5857a850745fc1a683c10505195637a930081ef021c04a80f724ca05241f88f8714222a4448789171ede220c82b89d31e4e29ec37390a5150903de5628a5f1ebe30245628183107220547a7820b01b631ec06c8bd725c21cbc2cc854905b203dc5d48335038105c62ff830d09b613642938efa81ef0f04130838d01ee05c2141d0a50dae0a0a256c06f25350f3e0ff83fd1d85062e097928e82cf2d9c5629137192d021e04a808703161a8c1e782390e4647942fa853b194a0a7464c86111862301c63c8c8503e60fb43c984ac801f06e42d98f9b001e49040b3429d994a08e48f287ad242e1954127865b053a1c7c72043cf812a021c0c586a3079e08e4391c405168e38b21e7c7ad0bea17241e787871f0e3dec487872303d11ef63c385c916ee1cee1d98f7a8e473d3c14543cf84721eb41e786d38f1a281c90b86a585a230221e7c5c9136e485c5f0835b0e721de471843039fb63aa20c5c6a50316021c4278ac3010e062c352884f10ee07cc7f183ed0f26450c181881d10423d3c20b88711f1622a443e83d1079e0f5436987230b3217d43de840d0ec21cea43bc08703161a94618884f8b56499454e81f30f0e18442fa853b20c23e1c538890f194a08dc3f18ab31f9e123c55746c99e9e21cc42746a5810e02546198493a5ba2b120c5c08710ee1a940c58ea9117a22fc7c58f4f09262f0c54f44939fc6124a352c0950f0e1a941f886c8910f30cc64b896f158921de04a808710ba2b1237fc24f049a0b12163c5f50e723d8489e429d8b9216cc1e19217130a437c3268655049a094432d8cc10dfe1b1417882c6848f3a4c2038e96810f1a8c4438095053a32643d6876307e208e48f2887703e215dc85983dd103a1c245008c79180e3eb41e18201048e0b640438ba7076629fc80b827d05120a4c1948e131b7e00f48cf488b831a1e12443c29d0d46))))) (q (q (q (ReplayFast.packedGroup 6 0x4063d081ff08024a043b48fcb0c02005c7d58101062a4a0a080c11f1d6a169419282d905c2467484b810120f224320bec17d0eaa2c843b48fcb0e121e840ff84012502416c2d2872b0c0204ac02b8425155e2b0c219ca8514f61f24197887d0b8110962d28ff9117e23247a78883084a103c06f87c904163ebc0ba84130ab60eac33e8782881f2da41de8bc7228a03ec0ba840f177d10969358bc5065e2e420bed05b0eaa2c843b48fcb0f4207fc20092810b4a1cac0958c7300ae10c455f817d084910c61da8c95084b2e845e8832f0f9244a2207c42d0ab50f7e031801108120f7c4a28ab705ae3092204c01119110f7e0ff860920b6175c32585830945018e00d8062849f093c128832480c70044031832b128a12940c985b30f5227ec90682331792065c0ba821d25ca0f9c0f78c970bde083c7a7887d117e103431183ab0b360f764eb89c286b70d6c3bc8d371f8d0f261688bf8865725143ec40638022018c19584a50fa6064c5e4920d158a05d41e483d5941a3fe21e4c175185e31ac2cf836587d22132195c607094a186c3e981ff0f36064c2a0874d04af43342608ebe824346bc0b6864a817f14a490540638242018c562812100c600442528193192e16747fc88c11fd23edc0ba8181253e0b5c5f04063894a004419583d500c6047c30185a508063ad47fa80170ed22af405f85e303fa1f4438b82e506ca095c8d743658b4a150420440bf8b4a2af408f860308063ad47fa80170c363e8c0df80bf007646bc89282579f5624c42b2892c817f180c2a0896507ae17bc2d28ff5002e4a7c3aa863f0aaa02fc5568ab315862a748ec81f304ad02fe30185410bca02fc24d8eef206e09341788928865700441e483dd00c7180c2d280f5023e100c75a8ff5002e1da419585e303fa1f44212876908061f444b285a50a8203d47fa8017023e186c94f8755081e0f7c31f8251037e3ea42c88f8900c60ddc0b184c5061d0cae7fa801708061da408f8fa3037e10c43e88365065600ec16d92fa8863100c7d181bf023e180c2d2854101ea3ad47fa80170c361f1c2f2849b07be10968d78d331f550f7e7fa8017253e103c128903687bb12940088382879312941c189650b4a3fd400b84030ed20f242f78ff9117e3d3c1ee81ef0bc607f410782110fa205d40c080d10e2e4a7c48d91fb08621c041728fab05e2261a1eec11f07923fe44608fe90b3a100c75a87690c360f7c3e883dd00750f7e30185410b4a3fd400b87c70bca3bbc1ee91af1f56093c19243dda53e05d47db43c98c0625942d28541023e100c75a8ff5002e1da430d83df1f460f5c0df8c2b192a0f740f983b50fa20f2492b43df8c06169408f84031d6a3fd400b87690bc607f43e8871705ca0f7c207c5a50a82100c7fa87690813047c94f87550342155419280170c36093c84b88f487bb180c2d285410f8e179477783dd07bf0d3c8d7877924563eac8b586ad13310f7624d929f0eaa40dc31f824d1312130c1784121802204821ebc6d90e010f5602a8ab4824304843ec419380aa3232090c64b0b1a048400b81bd037e0ff40c9811f03fe12943d0846d250200841c0838380aa32221c0c4331f5618fa182c41f06090ca630790fc860b123426943038caa082a171c3171d2d047608e919f01d609ac8ac400f846606e42d981e721be02440d4801f001d0a2e4878f86845306e4119811f0452412c85b4259876641120f5c6b311b602020ddc7870e75059e385870d11a5033e1dd903a81870ff48bf825307bd02ee53e8593242d02563b183dc810f0f0469f4011810e1f5c008402f87e21022008c087012a004401780bb0186109464b8b6716363022061c0bb0186033c1eb8c2b177a3002067cec5019e3aa4464888307e2222c7938bac818717d464b8c091d52063445f8f4f1f6a082c61980d91d8a2f5a05dc0bb018606ec1e183f1036604cc11f874f0bea389c1d981670b2a46d4937897112e62c8c1998b2f09de09844c0416796c207c470e85d518e649dc5e840c3992e413c5b340bb818603dc1e1874f0bea02ec75488bd117e23247c58f4f11060fc45e18f8520ae3c9c7bc8b771a822eca05dc0f703720f0c3a780bb0b6630ac4fc89f703e60fb431a8bd105c62f0c26e890f25ae31ca061c0f703720f0c3a780bb0b6617d464b8a0b140e30cc75481f3117e16247a78c7b06622f5c17184dc805f004404a85f5005e0a2c0b3840f01860e0c12c879307da4a4c0f5428b85160f54181428b992e221c5628c090c960eec0d69148805f00440438095005e0e040b3402f8266090c1458303110d0046043809506520c140178011084907ae2fa8b4303d62cea061cb611856357c60081f1018615aa212c5f5019e16541f88894819f222c6004011805e0c14067801107af3aa445e8f8b11162f0c5ee401180222962067d2ed111628ea017c305005e033c0ddc5f50376165475488bd1f162f0c8da8b4283772d842988c2a819f033c2ca85f51d5222f445f8f8b1e9e06ec5e18a40819f29644fc89f7242d00be3a7879b01ee06cc1f88201078617d401785951d523e4c8da88bd117e0ecc511897112e63e2c7a78b231f0a20442e28f79165e05d47d6838d21fe2d5c1338193004100be10083c3017616cc5b08a5913f227dc0f890b31e9a3d0c90d881d076605d41088ba1070e0e34068802f084a) (q (ReplayFast.packedGroup 6 0x202c2d285410c3604540dc93130b221a840338a53022f180c47e41159016090c20081ff0f424a043b48fcb0c02120c18d8017070237943958a348193180c40b849b0702425a031c72d14ae045c63880db00c607fc30d8c8919222adc28a92f3244e1da440587a11f9605d446484f30192220c66d8259237a16845cd40638386090c08b8c910c361da420087a110a23f2a007c01100c6003c9818115043a1f5c11b8ac31862081c08342379f0e243c87287bd15390876008800f0fae018c98181150f720fc410e8ab9184e0a740f9879312a62ff210ec00f0022018c08a835b090d0456981801b046e32943eb80bb1d020ed41f887b9043a0454066c755166102ee932925d184d003e0318011001e02ec834838b1792433420c8175019a16943b183f107ba0e8c3c28a891326065c4e183ab22c10f761c58bc9019a0fc43b1817507ba172444e916087bb2a6c8bd8a8e87930fb41d1438b819a0ca45e4817507e20e2c1d1c5ef0f264a4c7da438b976e2a72194cbb71579033683480cd1792433402481ff0f36020c0dc82332156065c7cb8a29004103368348bc9219a0124041879b03fe047c1fe864b1d6a4a040df864e8177004403180bb01990b7e7fc88c11fd222f47c5901d0b3a1d8c1f883b503621bbc1ea92291f0a30dc1d181cf02ee1332066c6dd0199095e2e881ef21f1033600780cd179208a60ba817d87e204861da8114819b499492e8c2c8177018c36e80ba8187020c06140bb8022018c05d80cd001d04568ae8096819b1d8c1f883b524ca45840ba81811792300a05dc0110176018a061c75503fe150430d879b019a181412b40bb801e1d8c1f883b524ca494c2069161133617142db887d02ea3d3c94f8bc9042231d406f80c317a9025e7be840d0ae2158c79f400f812e02ec09083f10ec608a40be85b3037208cc972800f1f2e07ec1d585ef022a45844d489ab02ea0792114c055094a17bc1f882df046608a41e18f4f252625dc45f8793182e166c35442df9532249408a85110a0e0ecc1ee41218176025c4f289e1156a308c90b8793079102ee1f883b51652025c92e8c22812f048405d8097022e31c41f88ec525da2a04546843b240a21f42e29250824302ec1da83f11f72048205dc0970f3607fc51480bb156e025c3a7811718e20ed41f88fb913be278c4f281b10ec61e6c0ff8a2906b217e41e39253081a45842e2878f10f621f40ba817f02ee40747a783a31f5a08441a08349179603541c5908507c6219413582df1e3e1f9a04bc09703fe0ca424383011571121e0dd920716d61724546432987e20ed49328fb91915025e19480970e6e2ae204bc3f1022e31c42fc87b90f0e025c7c381bb2526464448789150b363dbc7de87b10c4a12cc283820b02ea0f740dc8233216d0f765588a77213e2aaa1adc6db156d0ca693286dd19150c0611992e4824349845fc4117894a0e0a04bc9e113ca485c3fe8ab480c7018c04b87d50242045c3eb9303046e17f47408ca50b560874194835b158e0c04605435b994a005c3c686d305a22a42194caa117c20c062e4830106b508762fe85410c36070c1da8e270ef235f41c88543087a07ec323856922e9045e03180970faa048411b85fd1d02329400b85ab0eaa081c7ef8d7d0c9a05d40d0811707ce2b14426859f18d90486008809702031f54648409780c6004408083290f5227ec09080970b4a2f240ba8479032e08cc2f792e5043a07bc1f3820f1e9e21f445f840d0c460eac2cd897707b911e65e4817507aa2b12066c79b03fe28a406640978f5227ec4f98097242e4bb423c40979576025c2ac8c28812f2aec7fc88c9110623047f4924f17fe2aec1da81ff0f5227ec1fe864b0e7e15f42c7809708260cbc5cf41218f5227ec64689fd18ee2f2486685f902ea012409081b90b9208cc6cc8197174a3e5c4a383b900420f9c85584f1081904865e4817518ee17e45608121185e3ed47a781b390fa490a090cbc90e9a18142d289fd0242033630d860503fe15043cd85e517924334024874d0b4a06cc75f819922261b648568fe70cc202b435b80210f0603341b983e288f332345ff8565185111b680691d110fa220c2af8f4f1ede171c6db915288673bf41c643df91861892194c7d902031f4c080417d951a159454c41018202018c1ef817d023e25142018eb5069e0ca42198a910aca2a72219ca9b1f3e2a3a194c32907273fe44608fe905ae493c5ee432998563e7c6004207837208cc0cf90b682fb1da43008017080625143aa899702fa2af45578a9d15862acc49f81f307d21e3428389570c4a157c6d588bd23a214bc2b383ab0e120e4a0bec7690c02100c3aa85a5132e05f47fc859d117a22fc46081d111363fa419483b503620f5416b81cf02ea05fc0bb89af136630c46108fc70ab6123c28385cf083e12e43e884b701aa081c38486e90dd64604802856700a2111c212c78921010ca616b8c1e82fb265c6398c2b192a320c1da81f307d21e34206887b1b0e0ca2080c3df00c605f4212905b0ed210042d285410c36047c3258299020201a45578ac3224210ca212c4251ff223047f488bf0ed2100482d85a50a82186c08f864b05320404034846d249e301c3e49121175911b67fc88c11fd2493c5f8443189f6005a212c5410b4a31cc3b4840120b6186c08f864b0532040403491210861) (ReplayFast.packedGroup 6 0x8a45398b5d12ea3fe41ea8109117a05d44b281d10ab62d64778842d16a908a63b489010e3a1c242d2875504520eac1e08a7112e23fe48a28109117e05d44b28fc716ae3e343e4840e84531da42d287550f0629c44b883d5021205d4953410180c604040b687d90eaa410497792f10786067c2d287690f0619f40d981bb110a18dc5d141bb8ed20f0c92a8432836717442e783ff250204220b6c7ff15790426590810782562402080c00f16c1018e0088063001e03363b78b5e80c7003c0088063191e2d7c1fa8c24817743a424440638fb21da4480871d16be32246478c7d0df20154283873c801f018c3eb800e810f0fc436a400f80c6003c00880bb046a03343838503010e06ec3ea81011932041c5ef8785075a33740ba87791af90406066808703760404084920717b904063ea81bb02021e3435241018faa30ca066cc8f010e1f546488109184902ee008800f00c6021c05d81010faa3264066925d1585033654f926102fa03345ef410180c602ec008800f0faa021c0808ac5153a439414541018faa021c9328c3321ca06ca05dc011001e018c0438101157202ec3ea8c92820300440b6806300220402043cfd3010d06ee0cf8538810f08b404381bb0451070698d81c0845308a45619261180d08a65618755045235f20ddc087045a08dc0dd9207152108de932808683770ea43aa8d7d02ea49947c381bb243a243c1998f4f14f60c0c542422d9fa6323c0b680868327147424b83fd025e1d0427d416da4ca2ada043cfd30faa2b140808193010e1f5464c81ff0faa186c1da816d181206041168c7b01b6082c40e88211e9e07447f4887d038e3edc209825900de04ec2b08ba91afe1b0c2908c86845b06c41da8c7b259e31b20b6d31b02da07065d7916b024105b60b68181181105b60d8816d0e5e154c40a900318d905b64b281b1076a17f498d85410b5635f43d9839122d6107c0b681150b2210fc6368c0900ee167c8098f3d1035064e043931b03fe1f5456283b50eaa35f40ba819318f6036c10588211e9e3fa443e81c7082609640a38ba9078233720c9c7551afa05d42d58555140e31b42cf81c1109a0cd419983e717520a0c5eb41218b56149c21485550e861ddc2268116810f1f5452f4063801e00440318087032604841168237176e2f240ba83c90f0a2f7211bc12114ae015491388bd1f16406496f422d824208b45e4817507920f5454e422d824217bc52b805501b6489c45f88c11e9e3fa48a68a990e2a17bc02a80db244e22fc7a7914d15320d6416f4121824208b411b917b180108de5e481750f0a2f6a116c643184504860908bb7191104861f8822d17920ca40ba8120845b308c92e8ab4843b3e3c82b40f78b4a1d5494b408780c6003c0088193010e06e43cd80f701062f240cb819d025103de0438a5707e23b1407b928f020a322402a8515053a4abc1d68baa810f08dc1f88243078e295c10e8055244e22f445f88c91f163d3c4418f8520ae10ec79385c505be2a34540882714ee1d3c0ba8086843b0fc41fe8ec517960ccc7114193a0d2018a094c1ff07fa0d6a033c3fd197604940948da5252d018e007801100c6019c0c987d3043a0b445db85ef219a107c5e4817506ca08b46198fb50aca3d3c5f988bf241a23345f743659486159451e42d183261f4c10e8c2f1b322f240ba83e905a243d421d421d843a1f4c23c421d8fa630bc5608a5b03e62f240ba83652486167c43e8c6b1e9e48348bb8c768327295c3e98193191a30a40f992de80cf018c033821d0fb108b606d9015244d087600783810ed208740dc838b262616f4201822d07260fa42b2899d17ee143c1ef4393843a1da40dc838b045a30c43b481b90716100c01d87d10b7a4c4c5ee89b118420eb47d5850f1bd22b944648e8f11060f1412c8b76845b29042b28a3a843b090c20183dd081208741c98a9c843b1da43008403048616943aa8ae5090e4a7c7e3855b0b9e17443e88fa3045a06b48df8de7134e0872243c17503420f5449884828813290416b8a1087471db40954381801e0e041d18c94871716943aa819f25e20f0c1c543e39cc61e0a1efc76900763a543e88fab15c90e8e615878d0f3a0b4460043818ed21804201800f04860e8c1c084a50a6630ac64183e90a1238ca1c0c403001e090c1c083dd87d238b21c0c7690c02005c20185a5135a3074241800900160e0448d87d1206e00ea1d1c00f14b10e2e97791ca80cf018c008800f14ae019c204429d9f22489a033c05501b617bc91388bf1e9e45346124063801e0044031829d00cd0d6e94090f2853b08dc0dc8bc9032e433402480830fa607fc5038208846f43345e480490186020c8b5843d212e192a08bc54112ca180c76f9262822b1dac7f38edf214d019e008800f00c6169403385f9022a325c52f80db244e4bcc45f81751e9e226c7b791770b86171430f841f0ab61cbc3d78c98822b003c45a40c98a0e0f7c8c1406780c61f642d2854103fe186c3b4880b08021e847e5810525021c2408a80c903724c4c2c8843f09ee1a84033811718e631e46378de90a1e451a064c115080207fc3d092810ed23f2c1218eb1035a0324639821d84861da42d286010906005c7d58aaf076a248c1ea8c5f02ea081e217855a8193100475881ff0f424a043b48fcb1bfa032208ac7691f9610040ff87a12502))) (q (q (ReplayFast.packedGroup 6 0xbdc703407583220b4417587d700e90ca6173800f06510bae16882eb05bd0ca607f80df0e0a37dc181cc590dda3102175c00f169e3f4c1664283801e292a117c7051c1d037e00780d901be291a062c0c5045d07060c0828280230704008800f05d62f9c625818d06050bae1758bc902ea003c181cc57050707c414190b3103a3de2175c00f18aa418462b41c18fae0702141c3fb1a4907060e08010840717f42d5854307121e0a0e0c2d100eb003c8308c5880230a0c0088191001e2d3c007807517d1061e0078be880eb01d40e082d10f0e061c0e3c00f189901d603a81c1801e316203ac2d100ea003c1669303149501d6168800f177207043c38181001e0b3462081b10ec60ec44a58815113e243c5c49003038e439c3dd8561187601bc03a83e70e122e143618ec70a4204146bf8c4683830b443c38611030218540e1800f1392271416681ff03621d8c0e08c3b0b3e400c6318813040616fc7c588af188e1eec21f851d21110b5e2cc8b1685a3003c62d42038bf6204c40a8f8b1ede154c4a587bb0f621ccc101401180220a0e3eb800f17722d340078be718ae3b1414142c7801e2ee2141d17b182100460088191801e314a008c2eb058e0b44166800f17d631744e68c1506860644628873912c6004448283e710d20a0c1d5836e8323003c5f58c151ae6273c4e68235037217f4676819107ce0b5a168c00f05a10bae16f8fd3001e2d3a16fc00f154d0b5e7ca887111fd0b4659e8b5122f62cda166c00f17d2003c8bd8c12858f003c54b8a8b22f62aa20dec1bd03f63e8a114c5d90532181c7598ebf1aca08a43ab420983fe082214ec6d100a61a5413f91570e1d0a2e7e48efc850748841b5925a811f023c95d4259808a4c2a120c3fb202d08de34a8710806b00d43f2422d8cea127a02bc75300ad08a63d28e4c841b1e841f241e986ee0d520f2c0290969074e3d18640837717d42a741b3808a4b2a0bed033216905b637f82cc820319ac8fb40cd89c633ea064d079094d02ee84b812881432f0c7c588fe8137068448d4095837208cc7cb81e480c747ec31540118bf61972007c063002217f400780952516026c05087d70175028637c8831122e17f49458f870faa49e4604409b8bfa4a2c3ea87d701910256031809b012a1f5c05040bba4f2301a050c7d5014249e43ff8a92814341843ff8228812b026c0f8801100c61d543ea8d7d0fae05d41f786f9017620a44158ac319323d3c7f483b51f6e349453f9017038e167c2db8293041a050437c88291e9e07c41f78d250b6e083404a882b1fd20ed453f9017038e014c86d80251079026e03187d700c6003c3ea8b65045a29c2008c0630fae018c007801116be1f5437b4063801e018c00880a1019a026c0be8bc902ea04043c28b3a82031f4c5b3409b8fa62f240ba81010fa6026c1f78bc902ea07c47a185b71a49040659c878516c5033606680a1820202840b6817d979205d493a416d979205d45db83d514e102863e981010bde1ea402a80a116be07c41f788ed02da219c6488b9b13d214c41209057184a1f6c3fb8a57058e31f2050c1010fa601542f78b5f07de415455b8c910482140c3ed80a10fed05b682a8ab682031f4c6448101176e05b2080cbb7179205d45b1817d14dd025e2db8096819f06ec52b40638022003c0318101019e03340d9823703d249e451d41b381922d845118b650bde00ec59d83ad12e225cc2b28b430ed218642a0823f036610ec44a829d1102166c5ab8fbd16a6180c6f4844f009a185c5ad41b392e225cc3b483e70fa21c747d58ae516b6143c6f48e2911920f1444182591645033e06781b303a607a62f781f10df220a47a782111dd222f428f921a83a70fbc93c9055141d06ee96f8054833b0f0c2d98755033e4bbc97881e3199e0f8a07dc3730f0502ee2fd8f42813749e46024063801e018c08081bb046e026c2f785a524f20fbc37c88951dd2166c45e8f4d1e862fb431283ab03d205d404e86c30a0602ea04dc09b0fb1032659d8b67240e2d9204dc97116ca25cc59d87690c3217bc2d285410aca2d0c1ff82991202026c03487090e3a3eac5ad80fb16a6063c5ab85070192189408288bf0f92448459740fb8bde03ec8ec8b57117a22fc1458fc881371da4480871d002e0a641ff86190b4a150404d83c50dfe3eac92a86bf05d606748fd855b0a5e434c141832102c5067604d86ff002e15040ce919f03a623d416291b90649074e0e98f2a851705d40e88f4f134108de080800f16c249e46004229a4f22a520ddc101001e06cc067920124f22a42067c1b31676033c53841b396c21ffc437410180c6003c08082290fb21d5497892ef033e08dc0d981bb0c6e2e9a0d9c23725e216941e187550ed21e0c33e904125de067c0d981bb0c6e1052141d2551dfa0b1211bcb6525de4bc42d283c30eaa1da43c19041033e08dc5a18b5707d20a0c1d981bb10c50a0e3c681f30bde183423642378cfa1da40d9422984521f62116d26516cd08a6007810100c608a43aa92010df23d3477483ab076622f453d92132532166c5564229845208b41d58a711ff22ca445e8ee9089108b611b8a711ff208b445e83bd1dd21124594423794e60b5c5a2422d9ff222f445f8ee910e23d3c7b7822d0f920d12116c7550b4a0f5416b81751f922cfa114c7690eaa169448087090e3a) (ReplayFast.packedGroup 6 0x2bc03c861d0c96163c2be83fd206607fc2a1800f13960f040e9874f0fb102be03c80d3001e1f4c1e082df18b202bc60940d3801e112420b8c1281671d3c1e087970f3234ec1d082690cb5026e00781830376115c0e4841f22ca303203cc07901361e6c0ff861d0c96163c0d6857d14521f4c061874f05be07fc1fe8543001e02cc8328c4c81673fe44608fe9117e1ad445e859d0c1a003c4bd8b8717021d8c8a4845707562df429f8782813701e416f800f1772003c27d8c1280f301e42018b9880f3003c62c800f1772187416f8ff9117e1f2404d83ab0166192c0d688f9229205d403c805481670eac7fc88c11fd2003c5dc88bf0f92167405981b1228a1d542d281cf02ea01bc7e4855b16fe3bcc3be82a681370b7c30e800f17723fe445f87c9037a0bcc04d864b206615f42c781bf0fb2240430082c9020e005c12187530cb21e2c3c189bb05f5026e2ce8dbb117e3dbc00785ef09961cbc05985a512ca026c0698277118a1e0c394835085e72ee418184c10f7d034e2d289650aaa026c3628277118a19441a840b3801e13dc28040af8bde1e347fc88bf1ede1ec47a788bd10e216742828175015e1cbc81f81f30c1a003c069838706820f4c17980b310462de4255884707c6214c19e8d6a81a716742f781f30f1a27644078ff90a0a40fc39788bd117e05d406c80d3070e21c47b783410f623bb41e942c98592194a1f1c5fb09e507060e083f886cb0adc1b24381851e0e021ebc3d720790a8e1e282a285d70094175436f855a0dba05fc5af017d08be15983e2829b053411745098a12157208ac5810229158e30d886a8abf093c43f41218c2a04822a9c29b0d19153e2c38574879b0a6c1e64549852a387a0e9c1d307421e0a097c12f002e43c22a1c7a5223114fe35b86f08a7b003c58a408f837240bc0ca819b21e2023a29ccbb7189913ee7fc8ed103e617bc366820f1eb613ea22bc53b030606ec4578457039114ce4e589c7242d14861f9852082ff42845e140c5837203147f8417782ee05fc840452190f61a747748f8b0b7216dc2e9444988922a9a28fd06115f9141691c8dba89670fec8fe441798b6402457e4207801e2b42084c59512f9041e3b481070e8a042206ac5b30f061cbc40740af8bda3d5a03cd29f188101c62a4878d0bda18347fc903f117a22fc46084171e9e3dbc7f490631f421ec40bf81770cda01e425980d509562e144e28f0709e601c429f8efe80f3156c20c85410b3a26fc5bf89bd25aa06c40e7807100f230d40568207004202bc79a450196e2419460744f79ff222fc7a784f718990dee2b6824306f513ee27b805480af015c08344f783e6267a20bc4170a7a13ca103c5a3040d13d6301875a89e71e340f9889689e32c4c5348f5f15dd13be5e48b0a89db003c19b44eb98b2003c58940779876311c3088077088206c43b18fe0892717cc24944cd97863112265cfa1182513163eb8b1289873f4c60944c1876e2dfa25ac59903060722253c5fd2515128652783f987f228821bdd18f06f5127e3eb8c58893b41845a7449b8806047c847824f01e2122a0e0c3f30381125e20f889b1ede36c20c0c821104a22a4484890303010fe61fc8a3e892b18443b190c51f0d124e2fb8c708863003c581441d80c2356220dc00f144d0f7e8ef8c6918e614146414279807a09e21ebc41b083a10c2006c00d069d0f566f18df30a9637e20a1c3df1b9e37b40a18e7a83af01840eb92c6855f0f5c73e8e73055e373a153c3d51c8a373c1538e7c89130ad423e803d1a0103e611e8e2e8027002400980f8890f3c5486d447985062862236c1591c5d02ae3ba878100be419c055444d8ba24bf2224c00f14d110f62e890f6886f2e140078ade885b314c0078b10882b19fc44643519a760d42207c16b0fbd0f9677e84371df50f7e1f283de8813186c95a43f5a12e08c21f2c147028237d21f1c03d0fe9038e05880e281d3010c02584da81cf039c00180e887bf36f40a28ddc8157029c05585b31db90f76423924687af0f5c6ef82a91d210f5e15682ab1ba90d96030803902b60d921eac3d51b860ab472943d585420a7c6ef43c983ba38ba1b7c45f06dd0ec622a845d25923a6a09ac15d1c5d038e012813501c504f6028813d022509fe34886af11aa235c788888904fe000421143a9a3462e3a071cb1f19ee038a1c9c5b1072306dc6ac415580ba05521c4c29304fd0e0633586910d62235446b8f11106a09fc0008ea486df00ac334836b9aa2236c5c7436580be029c23d8d5886b700e40ad896686ab1a4435788b9249108de86d9157046d0d1609d833a860b02c409c830482ab055405343298d320b0482e430588b612bc3348ef685d702c409a80e085af1a7c82e42cd9e223c2a117c0391a41082e10583e907e22bda105caf107ee2bfa0e0c3ed143d069e2fb92028323192432b8700830f08e404e852d1989060629d81bb060a171a064cbc307ee18e203ac0110fae0642008c07500221f640c381c30192069c0c0800f045e082c0e08c5105ae3172105c01b041508be1738303045d082e0c0800f059a036410588211fd20bac1d8907d189d0bae00782d718990b360078a4d05ae295a064c2d105d6032416642eb85a2070600781c1169d03260c081c3260607fc17380c90bfa150430a832912ca0f5c175843d21760bea175ce051c1e)) (q (ReplayFast.packedGroup 6 0x1e4411b41ab95a229a405c8b14835316740d783ef076a3ae40e740ff894a0374376870501fe37da0d0c6e51431065e4e5800f12c1063618d818483170bec08e418585da05e6185811c82970fbc47b4131820e04b63a98659071902b60288179004e14ec0d880ad0fce200c4218051203a044c09688af074e111c1c4412d90ca210c3af876506920e241cf4125877a16542f486231192220c45e901d07e206c4914841105263c4a091c3bd0815016e3c385990a760ed4120849519c63f945a5805b0d2e05e40c281f71ac628b208ec2c715c5046e2f6857e82130f040e940bb85c202ea06ac46b08ea1642069c9c7001e2572067c50d187502fe17d8f3b05d102ce2ce859b14cd02be21480be815b06140bc87de813706c40e6408b81161fa204cc72f070d025656b8a6115aa407c570400d801a4662047c515160d005e0918017023902360da83fb1fde401a041d1b11e3646ba03cc201033e169c8209237071a0e1c2e7841904d601e4046808280af067c2d3875500d6015c817858f24a9015e1c68057070d020e8198d1480f30ddc145855a80e31adc3c1405786ee4ae202ac175092e156a026c9ff1ff1005600a8362807f04b404c401f80de10aa00ec01f00f204cc30e88b505a2015402b803f0b62007c0ff861b00f2026c3cd801d091a013430285ef244e145406d88bf113612e420f89d50aad013602b803f00aa026c302804d003e020c3cd81b9001e04a40cb807080ab015c00f818b001e313403c8ea9117e226c45e81d1013601540998057007e16c400f85ef001e3b149478bb9020a03646208515247604c493e8c4700de1b0c2844055803e015c0c584a500aa01e4754809b003e181c98b879b11922024099803f03fe015c00780951d8a4a3c1fe8bb9020a4a0406c814b026201bc5dc81b924fa023c36182a3078a438c83c8b271fd902560078094807f007c02b818b00f204cc007803f013617bc31288bf1e9e22f40e8801f00ae3b149478bb9020a311c61d872523c5026e3dc8b988133114449c4079801e292c00f92ed00ad007e00f800f182501ae0cf83c30eaa4bc49778432807f2924522401f80d607cc02b81b90bde003c00f876900f20a0c01f817501a6083c6888f4f117e189404ac50f188d00fe03c81f3001e0a0c96f803f019e01c65d78c40807f00fc007807117d101e601f81f30bde003c8f88625117e3d3c3e990270bde003c8f88625117e3dbc7a780570b6607cc30e820f05064b7c5f48c5900e23e84067872f23f6156c5f185371dfa0db4728403f80ae06e43b481f3071602b401f805703724a4404c83c3011a33d44c687d30ed20e2c2d981f3019e165420188eb00f204942a3840908de0354275403f80ae06e43b4838b03e602b402b81b90ed20e2c3e983c30b660f1c30d929119ea00fc04a872f0ea61d1400785ef23e2042431088bf1ede41ec35a8f4f03e61874067821101a2469461e8c430806180409587d10a6a135204ad291078616cc1c687830582025200fc06b03e617bc007801f173202cc0578bc9241a05d404d820e815f07cc2f7800f01a6033c2ca818d015d02ce2f7800f23e2189445f8f4f016644d45e440b383e617bc0078109015e01c406740af82fe2faa00fc05700d607cc5cc8bb7003e02b60ba80d2813720747a78f8b117e02bc91384cc80f3186c669812f257608c42ee80ac803f015c1e1874f176e02cc2d983c70372186c948838d070e46b404d811b0e9e06841e387830ece0d5c00f81f30bde003c0678ea9117a22fc7c58f4f015e0cc496f8bb9099a09b403c41a184a62eea08dc77120cd034e2f7820f0356033a059c05707860f1c0dc861b0bde003c8f88625117a22fc7c58f4f17321d3c05792ad1a0e05d45dc838d04c20252057cbc3149d02561e185b325220e341c3803d014e00541ab85450ece3b72035c057128a01aa048c0211aee046a035c0b3078e015c007806b049a197c4e6917b132a0f0c3a78d3a80d702cc02b81b904663e5c30d800f0b664b04299809101a62fa418085d10bba17840fd86cb20420254057917b06862e1c3b9877d0b2201ac6e38e4b1c720a6c6e040d3801e1ae2048c5b3046606e486f81e70122034c4e181fb0601034e00f8419219a06a2059c0570c3a0caa057cd4311be011c13a409b8ed641ca03ccffb09b901c60c6838480af0b7c2ce80571ff223047f4800f17122fa202bc05700e23b1403880570e562e62038c057001e01c43a782df013626944d187d3182a1d8c03c8bc9219a16940ba81a1150e2dc405980af09ba444c3ac40af878209843a784d11a761ca4213409b8e9e1f4c04d8bc90bde3fe440f88be813740240f98ff911823fa445f86b51e9e22f47c5859d001e15640c1929d037606c48a28a870392034420f83ab170e01bc865908d099a426c61f4071801e01c46094079801e06c47fc88c11fd222fc35a88bd0b3a18342808c0f0782087c397809a80e30b7c0078c5903e63fe445f8f6f1e9e22f4438859d00ae0b9c2f7861d001e1e3481f907b0a0a1ec4068872f09ee05d437385a5253e095c2ad841917321da40388253068207b41e983e7059e0c3413583710f06349c731837a80e3003c27b859d0a0a05d494f85a51ff222fc7b7907b0e5e0d641c3908507560f0403840578c3a01e405783fd0c9640cc2be858f01a613941a6805681a7) (ReplayFast.packedGroup 6 0x2bf4099838f05b20b8408e80d91c1242ec6f740778b322bf40c1853b0a3a149c03b408d89ba0472045c6fd0239021e3eb842c80ab10b402a87d709d5015602d842d0036023c2498055010e003c5689265089208d42d6808a810f1ea400d808f15fa00445a78087018a2a9a043cafd030616640d8808710262294801809b039612d42a881bb187610dc1d5806f21ad021e57e8c4101b6060c2cc8087182607fc3d480751f16439c1f3917f0a860d348e081b10b32060c04d81cb096a10dc1d5806f04c205b2043c7870a7618440f9915311d220744128897121212a40d340558926016c216801b011e147c0078b07011e003c4af895b07e61e1c0a4853100aa3f948598b4b03da2bcc22485c310f622640858f2720ae2c2408e8adf05b242e41308b030a262ed203ac13301fe047202dc1c71615006e216847900b6006c224800f162a1f5c93284ea803710b462d8afd00ea127c1ac8afd20c22d3c043801b1881021e57e9061169e329462385fb0f0e18442479303023e304c0f98bc301920fdc487834710e63dbc3f185f107a245bc7d081a719de02dc478405b885a16ac3eb823909d6034c02d8afd0022129c1e18b2b065631340428b4f03e2316c3c391e5188208e41fd9007121e24547b78665105e45bc6238205023a149408280eb02c9016e0078b1500761f5c27591e5001e2c1c11c85ab094e0f0c585805b02ea066c0c38b03193649b4452405b801e034c1958ad1078617dc87681e3086e02747c383b31606243c04684210b2e1ad41a080990a9901560d787870b320ed48598241010e016c409805481eb03d408e40d180ea2bf2047c53d18b5015614981ce807700ec30e87d70faa004457e8b1509d6481c0f6403b83da034c2d980c5085a03443e9876909d617b4047800f03e227144e483af189a06d47ba8c130076484c85188bd117e07447a7905f042205d40c4817b0162483c480833d188e1c247e4810f1882342c86e80550ace111c37486eb084900ee047800f085a13ac0f885ed0ed200ec2cd8c3b025211e410c92df188e146c6204129801e166c61d856103da3dd460981f1075e31343b480d3031e31042918c471a1616d445e81d124124372047c42d09d607b40948b0b15fa17b41f781b5075a45440a5840d0b361cbc4408b031f7a15542da8b07011e141c50c8523161104a62168afd043e07b2068c0c50fb210b40f680d1179204a4007917082532c548988b0a81a310b40f6817501a22bf458a83f30a4210ea068c00f125e0fec62d40c5825206840628257169d031609480c5098604a45a740c5834204a45a787d50c3a01d411a81b903e616b43eb83c3033a42dc62d89c709d60b7c0628c4d02ea18443c985fb08f20f9c29d81e7023a439c4878f4f10e63dbc3f1821307a21ec424680d101b60b3c37381711881079e2fd81f31f99068657e8129801e00bc58a8ad102521f4c4a2847909d606e400787d50ed20f0c1c58b111616165475488bf1ede22d45798ec90e5e100c2de81a1086e0cd41f48eba8343003c5888769084e06840edc53507d23a52094c7d3128a11e400787d516221da40ed8adf007607b427581b9080616f43e88b091bd20eb4464812911060ccc806811d15e60b6440585630419076e3e981ed128a11e427581b9066a0ee4094c00f0faa1da4588841311023ef46f491d71d522c245818d11161500be017800f12ba2b440948a19065607b4097c00f1faa0c040f78af282531ee409487d90b6613ac045c1b9001e25743dc8fd315e6082c87389171106415c56f83c50116079c0f68fbb0509022e0dc83bf0b0a079c0458195025e49ec0104129801e1f5c588821d117a3e2c7ea8bc315e500be3dc800f15a208d43ec802f023a3b140078ad1046a2c441198af308f23f6c10e402f801e2b4411a8b11046611e410e88c9110600bc57983ed1e4d00be0078235162208cc23c821d1192220c2d981b90f36076c01781ed04021614094402f866600ba10ec00f1d52489c8eb8b0b160e483458141db846611e4199800f046a2c4421b821d03da0ee4209888105ea3ef40ed8ea909dd08760078bb716163aa41f8821c87433c441ee42f999920f5417c8e0f1d36152c751439f9d3a394417b8e7a871b38bc70a82f71c41065e37082c68177065c05d4389832e3fda093c197024d02460cb80908213065c08440c5832e03121c3c19709350e160cb840886f7065c1fa4229832e08a2094c19702510dde0cb857a80cf065c0334121832e048207bc19701ed04560cb8114822f065c08b436d832e1f121b1c1970abd0d5e0cb878a86a3065c7f34349832e153a104c19704110d0e0cb919c867b065c7d5416f832e05ba198c197212d0cae0cb921682fb065c0be430d832e35920b6c19702d903ae0cb80ea8617065c1d04307832e122a179c1971f4d0bb60cb8fc285d3065c7e842df832e411a168c1971dbd0b260cb8eb2858f065c3304021832e00820c5c30f03150a9e16c811c8547421c629429b8ed24412145ceb523c109d60cb85910812089476a4257803a10b2129c5b30f0508de19f8f250d6508c62ce83bb239d07be0f79270843f16548a8420f860e0ba408e41fba57a24420f6cbe9001e2bba0e9c5cf232907360cb8251227d06fe2cc85e90c46232444188bd1f16407429d81b1076a1d8c1f88f8524523c4c20887c12036)))) (q (q (q (ReplayFast.packedGroup 6 0x10f496c815f1df601b43a58f890af207a403140478016004407a8179022a100c08f824d00e2002c07a84d7002201540af80750a5210540bc8315038e100c08f8eb5128a023c00e824d008e059c04c87d31a3a021c1a783a2810f1de414b809515b501561268483007a0902005c08700221c64201811f049a186c005868500aa061c09582e901fe181c11485450012032c353400b810e060400887170806047c047824d011a002c07680f300e30dec2e885e100e1002e0c080110806047c75a8945003a061406b800b0c5a03fc0d2868905f22c2a046c08703020044201811f1d6a1c5c4a2808f003a187412687a1250613943258091017605c42be804705f2246c5854087849a047c00884030e2e3ad40438055011a02444a2808f003a2c4c2248afd076a49643398af3078213940e784f1051618fc02d409181da03cc13081ff06f5023e008811f080612ec216408d830a46841ab40758022100c08f8eb50e3209340b6809b02160ba410a834f07461de43bb8075062a04541a182ca810f0044201811f1d6a09343038795010e03d4046808b02da026c0c2812b062a04543a3834306f60cc401080910bc23b8c038408780221e543038719049a021c3db8689061a04ac0b2820b0e4e03a40c284e502f5021e00886070806047c75a824d059215143da876d010e069c01184bd0d95021e00887950c0e100c08f8eb5049a186c1338229019601d602491a1004101c60088403023e093407484d309b605741834067823e093430d8fa306f615f42c1858f02da01a202ac6850239012607681fd2259008e021803d02c5007e334845f0aa50046011801f15fa0124008802315fa012462c808f003a1272024c023003e2fa457e808f005e00745a781f11d4e0fec4148f4f12764164626402f8046034400fc02315fa023c00f8b4f005e021c0f880b907f63e7429c8aa6805f008c57e801f169e023c01791a7122900be047802318b21e1c00f8f83169d007e049802315fa023c069801d085a006c00f85ab25ce129c2a087d70eaa1ecc0ba804903322a9c62c80a1182606c40178c3b2006204c40a8f8b1e9e439c37a83e703720854153806704120dcc2ef858d0b1e0cc413a80ef040500be57e80d30fae31640508c1303fe1d543d9841f25ce066402481750bfa16ac09090c91882036c03a802f121e226c85e8d8d0a06311c225812709fe0f5c1a48ee0805f07fc87383e7037208542a1837305a20d440384023811e034c007802308f2006c1f8802f00aa2bcc04b8a690b3a05fc2ce800f0bd217b45858b13179205d40fd8bc2812f003c1958ad11eba179c2f4928b161501560478763004611e41f8802f0036003c04b874f00aa29a41da859d0356030c58581251d5206fc56f8b0307821b0c1d24055801e2edc58585e900a9025e0118b99003500be0f6800f011e00bc9038b12805f023c011801b005e07b40078f93081a2c2c2908bc915a205d40978a69012e08c2097c02303da023c23c8233025d01560078595236a4bb4568402f875a07b2011c08f004618743ec800f0dba29a410e88bd216600ba011c00f011e10b43eb8b130f0e3dec007808f085a008c3eb8b130bfa003c90383b515de4a2c5344023885a003c02a8023098901d6173807484c30b9c337411d85ce3c8a05fc2e7017d015e173805680f301e408e425785ce4342120c3870239004e173801284770b9c5cb423985ce0a320c8c2e7032108d617390ba843f0ddc08e406780ce047210ac3cf0239005e00b811c84270e5408e421186da0472106c2e706bd082e173836880330b9c00c40cb85ce032a102c2e706f907ce173892a83df0b9c5d841e785ce4c420f1c2e71375073e173907883970b9c68641c985ce458a0e3d18b023906ee8ac811c837345fc08e41a785ce345a07ec2e701f903ae075811c83430b9c663419385ce0bba0c4c2e7220d061e173821483070b9c593418185ce3bca0bdc2e71ddd05c61738f0482db098c08e416784d604720b2c2e704f5052e17e811c82930bfc08e412985ba047208ac2db023903be077811c8217098408e40ff85ce09da078c2e704e50366173870481af0b9c17240cf861e0472064c3090239026e132811c813309bc08e407784da0472039c2e70e0100fe078811c8047023c01192650891008e0478787001e034c01783f30076008c579820121662d2c43d810b20ae3c9c5848adf023a00fc1c492a08047023c298802e803f10b402a805b00362bf40438011003e023c275878715fa12cc062401f811e13ac3c38afd0bea17fc3088449030601dc00f8c1303e60604831401f826617fc04784eb089201dc31e823b0b322bf44e489c5094a14ec30887630362007c85f8193188e1c2c38680231506412425f87350ade204c40c888f115e406c403842309c2139c06b807280471d8c3088afd00ee06c400f909507ce07fc2a18193188e42fc2d58599030617fc29d80d30c2a0eac1db8437013602641a6834b0616008a04dc8a5115a22bc80d87eb087e30ec25681c880471c3438581ff06b227244e2855103761cbc39a8731083e1e0c0b388b30b1e162c08a883b041212041348023019e097472b401f8b32060c29d890f12221ad47f485730376400c0e4843f083e007c61d4099876e10dc1d5859915fa060c2fa83db0132439c4878f4f0d6a1bd4391811c8133) (ReplayFast.packedGroup 6 0xfc71780471bc20ab418f8e9700ce101c74982b1086d019e74f80351cd638bc0238de1062a06140ae8e9d08c239fc156813302422e12023c15901f900fe01a80ab1cd500d67178047006a05740c58185007e0c6474b839d072e3a24749837100cd00fe01a815d1bee057c6f080251cfe0a4c0318e01016206140c5804700b204cc0378d5100f611540e18415057e042c01f8e93038a383c063833710a60dd40b481a280df1fbc3f987f910b213b41754035808e1a6401580631b3a368403781630316061401e81a1218e0ca433f86e106b2115404e808908de11fc23b807106a20bcc3908591006a0454198916680df3a7402380631c0239fc09981591bc20a4c03780f50762023472a814b0cfe39c446587ed10a602046a88337004e383c4c883b51d2502361498059005201f43f687ef1e2220d435d406f80de083c18c8e97008e0e5c096406f808e0234031827d00221c5c00482610f9e0c92023c0631c0239fc0998e9f04aa1a4414a88451e2222e44298047030a083c717815902ba378474e83cd08c2383c357833b03060472023ce2f1d3e01bc6f08e7f00c6380412a8f1110a60a54099815f02b23a746fb818b0962003c19d83051d361a2c0238e93018f101c18c8e9680df39fc0318e0104aa210c40287f3052a0164099806f1c5e031c6fb8163031602c491884710c16044422a8e9b0386085c77e852b01f1031e0318e0104aa211445c82950d2204cc0ae8e9d079a118470781010d5e39543338d551d45018e0a4806280a70a4c02984ce80c738bc0a98de1029e37dc01281851d3a39fc09980631d3611740b640639c5e054c6f0814f1bee00940c28e7f0266018c22a80c71d42059c07b40c79c5e053c0c6406380c638bc0a7818502ca38bc0a7818503160f946fb81531bc23a7473f8133085a03dc0128293090e021c007912a80c738bc0a78185018e054c6f08df7004a062c73f802b026618a40b781570d163bf425284d906261b8c735829306363a84095801100c6035a0abcdf71d3a3a6c26b845d095e055c580416f9c5e054c6f0814f1bee00940c28e7f026611540b6c313063639ac75081678526021a0b2c31b1d41055e0078c348293055c7174143855a0a7c74f81931ca904be0af8e2e825b1df4749412b91ce0cec0028ed710ad049e09a818a824b0adc735412388da3782090ce9f1cfe0a1c11b401f80de3a7c143827d0d22007c46382cb1d36211477e81cf117211541bf86af023b199c751411788da062a084ce6b059a436a00bc03d002e0acc32280fe81fb0c540c240f7862639aa079c7a906061bb40078b0681df085c06240ed94ae238428c40d980860622061c3c304a502d611f838c806b383c75180351d35028601c80bd0185024e15e8278812310b400e8afc80e7131c02280fc80d314b42958438808f0af411d400b8806047c00580092325002e00583c10b921f5420187d30e2e093c0de83631a7619240238211022a0c541a182c4808f01cc107818b0182011a005c3c10ed21f54134810b0fa6100c38e800b06c633e494c852f07be01a41818e9c811b010c33f816480d314bc1ef896c807f00fc0494067857e07ba020c0c7017a0282015c24d04a2083a00bc2b316f500261ff90330faa1da408387530c8e01a408487d500d21da4480920f07fe40cc08387530fa6005c3d086710c32023494189dd062a00ac170880b251e42c40048271035a160c2c6809100ce062c1ab804500821e9a033c1ff01b2078c03388ab0c0602d2048c76913ba42c42c68583035a1f544059283062a07fc32387d320661e8430c80f70946024417d81e300ce22ac05ac0b5122610da05ac2a3001e10b422484371616048c581408d8faa01a43b4920f07fe40cc0838753002e08fc11e83c31e7204b432c867d0d7a19e40ec82fb02ba023405a8e79073e0a8c22e8430816b0e7c1518077865e10da034c57d0b66192c11e401787fe40cc3d086710532186410a82a703720f841a685dd242204ac03b80b5002e06ec19280eb05021f543b4823d0b6601a205ac7a1042a02d206fca250145036e06f80da81d3010c12b40dd83821b7c25040db942e037457c40d18836284a067c239047636f2065d2910b1e094a045c23f01162e0a064ce9f13b63a6a061c05d004102e605c891c817707e430685ed197e1e3445e87e31b7620a497440b9801e2462017c61d0faa00ba059c771249902be2ce8feb195102ae18a820e8057094405d401f8056007a038c25100e1015e1e1805681430bc4064409b852a0d5204cc2c30155025e15b81d6812b010c01e8142802b3b0400a822c812705b4067408f8e060a9a046cde11b9e0bdc6e1408b803a2b62043c053107a436a03ac7d3002101c634c819680ab02bc02a816f022d01b602c8cca80cf13247b1406385da240202ac7430aa9012686784e8808f1b8406b402389e22c2a005c08f003a1874008824d0c36047c20189450e323fd438b8eb5001601d402a80470dce1a140458149043e0bb4192804925061514033822100c600f401192890a06105405988f50efe0abc570843515ad018e38c824d043e151404587170d0a0bb4010806100d21dfc3bd82af15b22984570925915ad011e008800b00aa1c6403a80f50806047c75a8717049a071c0bc8315022a011c025868b11be0dec010833102560ba417685d10bc2)) (q (ReplayFast.packedGroup 6 0x4c00680431b3a368404c402d9cfe0aac15482911d3e00cc6f0400d9cfe00346f0802d1d260aac1488e9f00670aec735402d802600346f0803d0032380473f8df7026e0a1c01a80330082024c6a4835906e2383c744828302d6092c0168137017202c479487fb101a1f7c03f804f0386028a020c0130032380473f8df7026e00346f08033006a19fc74f8c491cd6018401fcdd91c5d00ce4c18df71cfe0a1c01a823b040a0604197820d05f2295c27a80da801b00647008e7f1bee04dc0c282870026014415482ad052600947498e9f1cd619fc34f83111322003488b80fe801b383c14380191c0237dc0588013049a1c241538129058e00cc1b8800c80673a5c01a80b91d12092c0b587dd1002044410b80dd06ba1db200cc0190066378201bc40f109500ce73f8287055a0a4c74f867b1cd500661438013049a00d402e803d014e00640508e7f00663a7c23e8013050e006473f824d014200cc74f8067005100ce01a8287007a34840db805d014e16c46ce8da1052a35647354029802600d401e8d21049a02840db805d014e16c43848d9d1b4219fc360846f08ee1a6c0ca8591248a11340e9817309321ca41634019802600d401e8d9d1b4239fc0c283131cd60a541488e9f01323a4a009ce55007e014c00980191bc201740c582871b3a36841ad8e9f051e0a940258e6a80330a7c73f401380a600fc72a8035041e062c71780731cd60c5c74b80131bc200e40f98151237a3a6c252803708aa02941cb81dd1d25004e0398e6b1c5e00fc020818b041e39fc0298e55006a36746d0802921b6016441f8045046a20d474d8e0f006619dc751825d06b20d84744801300ee088c0f3801908a60f6477a4077831600d441680b50a3a079a039c03f0626083a02cc18b1cfe014c72a90db1e5e0162037c50319c10116263804504ad014e01f80531bc201bc0c58073024a00fc0298de100de062c03b8e551d3e00e401a83c9014a115405f838080ef0b0c039c3c9029901be01f8e93041e0c4c7358069872e0b8a029ce7f007e083c07b8053007e062c72a829f1d3a051c0148035010e117474d80450311014e1078e55053e3a740a3803f0626042201fce551c02062c73f803f1bc20a7c0298e9d09c6018c1a2885710a620dc45b863123d9018e73f8e9d1c02138c09d8709006a29548f392c480a7380473f803f1bc204ec72a829f005201440c5820f018200d403181c300a601ec73587ef106a016403980691d363a4c33b825d06ce08d470740699cfe380401f8de1031600d410780731d360dbc74f813b1caa0a7c15c8a2e80c7140c01a8e2f19c2090a02cc1e5048a3a7c0d98e9a80970d94749403f8316083c0608e7f1c021c2401a803f1d3a04fc2718a5523ce461201fc18b0072083c060802b0a0600fc0308021006a0c4475a8e2f19c208fa01fc03f050e062c01c8e011caa00d47358059143620fc41a80bf0a0600d41228e9b098e11cc6708536807f062c01c820f018239fc7008e55006a00fc73580590512286c41f88350096091412c8e9a809700d405f403f831600e410780c1005600d46ce8da100c23404835802108f60e4200ac015145500d601f818b041e00d47508e7f00c6380402581171bc201a40938e9d09c601dc0378c471ac2479c1d88c3a80ef00fc02581271d3a0a1c0c5820f006a3a8473f80631c0204cc735832d0d2a224406686c704c201c61ff801080df0c4415c824680d300fc72a804b022e37840148287031600d47508e7f00c6380474f866b06d6118409a8e9c809700fc0c58e55006a3a8473f80631c02012c74f82a1024e3a742718b951ac213fc27e91e7171615e42e68b9108c214446f0842d02b218ba025c03f031600d4025846d1bc204d475080631c023a742718b951ac2479c1d88b8a809700fc0c58e551cfe0a7c091403f9cfe00fc735804b05220a5403840678326052a025c0631c0200d47508b1f1e22214c421880500b21a5473f813311220cfc02580671bee02c408984e31d3a01a4037812f1bc101be73f80631c0200d47508b1f1e22214c099833f001e1a5444880e3094a007a034c0631c0200d47508059163e210c40281331bee02c408984e31d3a137c00787f3034237840b0923101c6337c0814067908a21e40318e01006a3a84717815d1d3a004427187b90e25012e73f80631c0200d47508b1f1e22214c099833f0d2a01dc448403f80de10dc01f806f030a0c4474b80631c0239fc01a8ea10266366c6cf82b1056a0acc7498e9f1bc2058c1b7850307360e640338e9b08c61164025868b00d222bc8ad842c80df0a1c73f8d9d1b4201bc16b8e9f055a0aac6f08e93012e02a2037c0351cfe018c6b0806f025e378415682a900e304b474f406f806a3a840318e011d3a138c023cc47001e2c2201fce7f007e3a7c02382ad0245011e01a803f1d3e018c7008e7f1d4204cc023806f00e237841b78e9b1dfa060426382b11d3a3a4c040c46100cd01c60ad82b31d3a2e2c0c0845b1d3501be01a803f008e3a7c7508e7f00c638046b0806f03022e5474d84e306de3a740ad8de080df115474f8e7f0266027c1588de11d26019e0f586b3076a1a1a023c0351d4239fc0318e010266052c4858e70807f36746d082b50cfe1a7c36285af016500d601a8e6b007e011c15a84150b5e36746d080b2808f3a7c73f80351cd6) (ReplayFast.packedGroup 6 0x434274810f0b7612442b987650ebe0e6c3e984eb0056003408384490cc605dc4a7402b83da00ec46e844880532bf421680150b36004400c8028804b10b400a859b00220064384802515fa00a65a79213117a3ba457e81f10022435483a8c1307ce0a6a012c709004a10b400a859b002200640078ad10c4e22f477490d524222bca012c0111fea001200fcb07001e310200cc0190121006e3b489dd003d006600d8019002e1f544a28023801e10b4224925915e5006e00d8019002e003c00fc7a1042a1004858857d23263ad482d84e50f421ea4004835323c2064400080f30046180c041401b823e006600c800f143100663ea842d0faa1da400780150a2e0064201860103b62bca00cc7d51169005e3e984ea802b10c461d4013836a16741da8ca0801b0f0c2d987a107fe00340048671033602140be400d8ed204c2002c2a3001e2c0c584850b0859000e95880c48003001430e80010faa006a000ce2f000601bc0028e7f1d3a05146fb813f1c02051c6f08e2f005646f405e80011d4200d4008800d0e3a47d2006c4a500023a841918039017a00d46ce8da10446089411580a5029a11542d482870f960e1406a846f1d360c8474f866904fe39aa002ce2f000700d412180ef047d00060028e7f002e3a74000800d002600d451782b305620ad46f08e9301023a7a000c001002e3a740068013006a39ac73f8003000a00546f090db090e210c42288a31172006474b84071d260afc74f801f08c228dc1e68b8f094a1214214866701d9006600c8001002600d418b80d90309006600a8de11cd6001400b8e9d000200347008ccd0162018c6fb40159cd6000c73f8001002600f40d082bd1d3e3a4c1cb8e97002a00cc7004015802a0c5c0c240158002010400940059cfe000400b8e9d002600d40a2813f012a37dc0c48e00800739fc00b8e9d00020034009803503023a6c00c8145027e051c6fb8e011bc2033c0748cc10326198c252845504fe3a7a000c0171d3a000c6fb8001028a39fa000c001002a39aa000c0251bc2000c6fb800d002600d473f81850676215c42a87e10ff2286c01b8001000a0af420d80e0804b000c6fb80171d3a00340098025002a39ac73f80870256115422e84a51dfa3a6a00ac015000600c200ac0031bee005c74e800d00261c2401a8e010162138c09c806d1cd600546f08e7f068a18cc09e4015849a00f415980148007005c74e800d0026052c73f8e710006380409f890a8007004c73f814b1ce21b4400b8e9d001a000c6f080291d3e1a3c21b82b31cd60e84924885311aa21e419d8eb70a1a1aca014c013002e0b040144003802639fc0a58e71002e3a74006814723d20cec001800510ae214c3f883a100fa39ac23086811d3d005e0098e7f002e378401f8141027637dc700802d008639ac15882b5063a3a4c74f8e97080e0114085814b067239c442b88530da22364423825f05a63a8c1e3923319a90116009802d008639ac15a8e9f002e378473f803f027638040a08df7001a00d40748045094a3a6c90f866908be0ea2021c0171bc239fc01f81411bee04ec7008013008600d40c480171bc239fc01f813b1c0238bc025850319be0392025ce7f002e378413e8709002600fc0a080531bed00b600b8de11cfe00fc09d8e01028237dc0098709009639ac016804f00a7052c193404f80a6013a016c0350302064c01680e880a7005c6f08e7f007e04ec70083171ce238bc113804b1cd6436c41f8f01001a0ccc424829d078e1ee4202404b8096013e7178503001a00d466f808a8097005c6f08e7f007e04ec70080351c5e0c7474b80650a0636746d084071d26338412181d503be356201fc03508f100c618981848033003401a80d0802f004c0068035003239c40c28017017a00c47358695007e0b0474f82591d3619a402583a11e11012e0098019030a005c020c035007a062201fc0311cd6005c02e8e7f003239c43688185002600f4006803502aa0d6c22a84731d3e3a6c334827f0136129407440318026093400c8185002e028402e803d006a36746d082b3045e0e4c6804017803239c4009803d001a00d470080b7232e39ac1598d01091211542398e9f1d3619a45c788d5108e005c34940199cfe00340098031029637dc0258e6b0d2a010415e803f1c0228b409b80b1107e1fe400c403f806a017401f404b8026052c6fb803d1cfe003401a82b31a02122422a84731d3e3a6c3348b8f1172216c16a83131c0101060098031029637dc73f800d0d2a010470081371121010601880371e22214c73f8e93001a0c5c7878e96806f3a4c0068397163e3a5c18b8e008063004c01e8e7f03423a7c01882bd05663a4c735803300d23802019c01304aa211445c825f1d4607241bc91cc80631c2400981a11d3e00f473f803501fe03c432386630062380401985491cd500ce00b8012806301740e68d2106260c5c10081ca803300340098035144e003c00c402d894a032200cc0e101ce00c425291eb1d35003600c8e01050e004c01a8e7f001a00b474980331bc2014409d82ad028602e474f814b042619fc4c88e7106e2383c12480b71e6e3a2401380368067004c00680431cfe0a1c3848035006608bc73582951d3e019c06f4033805a3a4c0f08287006a004c006804300be39fc6ce8da100663a7c14a841d1cd500ce0168e93006a))) (q (q (ReplayFast.packedGroup 5 0x22f445f91c7197e3d3c255915280070f0c00887690c3215040358755084e027400180c3086e49346ed88b105523a2a009c0110faa10b40008449000e0f0c3b4800b09d6003c009805b00d6015c3aa842700f210dc57983b30235004e00780110faa10b400380010892034c483800d15e5002e00380010892001400f84eb0bee00441f387cd0f9e1f54005842d001e256c4af801300b614ec7548595117a22fc4608ee91136224c8878105002e011c6b080150a22426c2f584210e5e1cd439880c30d561194234844523aa110c01385c303ea07dc84086e9096d005e0078011091e02ec1ff8af2802700441e180050c32034c035819f25e2015c1c58755085e027422781b70196349c01080eb0232058a005cafd03e200443e787cd07ce1124002801f0faa0f0c216800b00b601ac945819f25e20e2c3aa842f013a17342c680cb1a4e41d427c8ee91a162532005cafd00221f5421681f12429001e000803b08910006002801f09d617dc0998001001e257c4ad81af0c2613ac00887d5085a466c2ce88bd1dd23ec4005835907de086c8f981f503ee02bc1da81a90026009c02880ad000d002e00887d5085a16748a881ec800313ac0088afd03e200040f687d5009a10b2000c01900b6001457e8017005207c40e18613042e007c27585f700221f543aa8025085a08f4000919b1a3238c43d5800a805301c400b40258b4a1d543b48cf9215a1a0c33c902d01f63be200ccafd03e200443ea8f510859005e57e84eb000a007c0088c130faa1e340f881c30c26085c2fb842d047a33cc2ce91c71a32002e45e88bf112e3d3c6d9400580221f540024009840e2d3a002c4a501a60044216800915fa02445a781f1001600141c18f511636112400681ec800b002c00280110c32034c02a400b8012304c0048afd01222d3c002842d094a034c005818f22460e0a005cafd01222d3c0f8842d0892167481a8f51221607b4951805a80130044004800b0fa613ac0628022801710b4007800915a2004482d84490b3a1e842009283000a186406987d300aa005c3a884eb161622fc46486b51106096c0f6800b011e10da004c00f000a004430c80d300322bcc004805500b50026007801915e610b475488bd1dd200441f78eab0b8a0ffc3e984eb11f607b40048e2c8033003c2168019120e2c2a00cc00501a6063c22491c3126e07b200bc42d002236ec00b4005805200440128ff5085a004400c800f15a200542cd8b09000a189c45e8ee903a20122014c025085a00542cd8011003218340698afd138a27245a781f1242622f445f88c11dd207447a78fe9005206d486a90752146304c38e8c470882) (ReplayFast.packedGroup 3 0x10b403a800318b217b400880090f42483c10c8c46800b00bc0024003805e10b4004800f00ea13ac0018af303f20fac7f980050891000e0088075005e10b400484eb00021da42f68002800f04cc12140058076001406280110fa610b462c85ed000204cc3b48217047e067402d80032246304a002c0c5042e0044216800f0ed21f4c01d8001026608fc275819d0bda016c001890715e5000e3d08219241e011a000c47900221f4c00887d500020314004809109d610b400e80110036008a000c007000211240698011001a004c57e80110faa10b400084490b66002c0038005003e13ac2fb8c130006016c29d8ea90b2a)) (q (ReplayFast.packedGroup 1 0x1c2338005005e000c10b80c5004601d427540058022000c3ea809080070004008876900ea000c62c802f085a00240058c13000a0f2c224400b805e) (ReplayFast.packedGroup 0 0x1005e000c10b8011018a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27092 : (runProg 6 (evenMask 217) (s27092,get4 s27092 0) p27092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),(R (R Z4714 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1614,(R (R Z5643 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2358 109),(R (R Z7141 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z166,Z3618,Z166,Z166⟩,⟨(R u87 Z968 87),Z4960,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1884,Z5842,Z1884,Z1884⟩,⟨(R u113 Z2553 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3874,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1131,(R Z5157 u78 78),Z1131,Z1131⟩,⟨Z2048,Z6184,Z2048,Z2048⟩,(R Z2782 u120 120)⟩,⟨⟨Z471,Z4296,Z471,Z471⟩,⟨Z1353,(R Z5376 u96 96),Z1353,Z1353⟩,⟨(R u107 Z2233 107),Z6552,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3454,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z751,(R Z4774 u96 96),Z751,Z751⟩,⟨Z1742,(R (R Z5734 u56 56) u120 120),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z187,Z3684,Z187,Z187⟩,⟨Z1002,Z5011,Z1002,Z1002⟩,⟨(R u109 Z1936 109),Z5960,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2613 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,(R (R Z4036 u56 56) u120 120),Z335,Z335⟩,⟨(R u87 Z1193 87),Z5203,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,(R Z6276 u16 16),Z2080,Z2080⟩,Z2893⟩,⟨⟨Z505,Z4468,Z505,Z505⟩,⟨(R u27 Z1382 27),(R (R Z5408 u56 56) u120 120),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2269 107),(R (R Z6588 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z828 u96 96),(R (R Z4855 u56 56) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u43 Z1789 43),(R (R (R Z5764 u56 56) u96 96) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2502 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,Z5050,Z1031,Z1031⟩,⟨Z1975,Z6012,Z1975,Z1975⟩,Z2670⟩,⟨⟨Z365,(R (R Z4107 u56 56) u120 120),Z365,Z365⟩,⟨Z1254,Z5262,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6352,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u124 Z2973 124)⟩,⟨⟨(R Z559 u91 91),(R Z4568 u96 96),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 Z1454 124),Z5482,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2309 45),Z6782,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z920,(R Z4905 u78 78),Z920,Z920⟩,⟨Z1856,Z5797,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R (R Z7513 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z268,Z3811,Z268,Z268⟩,⟨(R u87 Z1082 87),(R Z5086 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2002,Z6096,Z2002,Z2002⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1315,(R (R Z5303 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z6428,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u43 Z3016 43)⟩,⟨⟨Z611,Z4674,Z611,Z611⟩,⟨(R Z1516 u94 94),Z5607,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6852 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3399,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z689,(R (R Z4719 u56 56) u120 120),Z689,Z689⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5649 u56 56) u120 120),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2381 u78 78),(R (R Z7239 u30 30) u94 94),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z174,Z3633,Z174,Z174⟩,⟨Z990,Z4980,Z990,Z990⟩,⟨Z1888,(R (R Z5853 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z305,Z3879,Z305,Z305⟩,⟨(R Z1144 u88 88),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,Z6202,Z2053,Z2053⟩,Z2787⟩,⟨⟨Z476,Z4350,Z476,Z476⟩,⟨Z1357,Z5382,Z1357,Z1357⟩,⟨(R u107 Z2237 107),(R (R Z6570 u30 30) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z772,Z4791,Z772,Z772⟩,⟨Z1768,Z5742,Z1768,Z1768⟩,⟨(R u128 Z2477 128),(R Z7356 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z191,Z3710,Z191,Z191⟩,⟨Z1006,(R Z5020 u96 96),Z1006,Z1006⟩,⟨Z1949,Z5972,Z1949,Z1949⟩,Z2626⟩,⟨⟨(R u87 Z343 87),Z4062,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5209,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2088,(R Z6304 u88 88),Z2088,Z2088⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z510 u78 78),Z4530,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1386 27),(R (R Z5414 u56 56) u120 120),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2273 107),(R (R Z6596 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4861 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1802 43),(R Z5773 u96 96),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2508 113),(R Z7429 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),(R Z5057 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1983,Z6032,Z1983,Z1983⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z375 u16 16),(R Z4128 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R Z5269 u96 96),Z1279,Z1279⟩,⟨Z2155,Z6364,Z2155,Z2155⟩,Z2979⟩,⟨⟨(R Z587 u16 16),(R (R (R Z4575 u56 56) u96 96) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z5493,Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z6796,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,(R (R (R Z4917 u56 56) u78 78) u120 120),Z924,Z924⟩,⟨Z1863,(R (R Z5807 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z7526,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z273,Z3818,Z273,Z273⟩,⟨Z1096,(R Z5116 u78 78),Z1096,Z1096⟩,⟨Z2017,Z6114,Z2017,Z2017⟩,Z2742⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1322,(R (R Z5323 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u43 Z2218 43),(R Z6456 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z615,(R (R Z4678 u56 56) u120 120),Z615,Z615⟩,⟨(R u27 Z1573 27),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 Z2330 45),(R (R Z6937 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3420,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4747 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5712 u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z178,Z3641,Z178,Z178⟩,⟨Z994,(R (R Z4987 u56 56) u120 120),Z994,Z994⟩,⟨(R u45 Z1904 45),(R (R Z5859 u56 56) u120 120),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3883,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1185 87),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2060,(R Z6240 u16 16),Z2060,Z2060⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z483,Z4368,Z483,Z483⟩,⟨(R u27 Z1362 27),(R (R Z5393 u56 56) u120 120),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2241 107),(R (R Z6576 u30 30) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3119 45)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z776,Z4798,Z776,Z776⟩,⟨Z1774,(R (R Z5748 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1017,Z5036,Z1017,Z1017⟩,⟨Z1957,(R Z5984 u88 88),Z1957,Z1957⟩,(R Z2652 u60 60)⟩,⟨⟨Z348,Z4078,Z348,Z348⟩,⟨Z1213,Z5220,Z1213,Z1213⟩,⟨Z2097,(R (R Z6314 u30 30) u94 94),Z2097,Z2097⟩,Z2952⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4538 u56 56) u120 120),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1416 27),Z5459,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2277 107),Z6640,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4872 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5778 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨(R Z1063 u23 23),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1988,Z6048,Z1988,Z1988⟩,(R u49 Z2694 49)⟩,⟨⟨Z383,(R Z4165 u78 78),Z383,Z383⟩,⟨(R Z1302 u91 91),(R Z5276 u96 96),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2178,Z6372,Z2178,Z2178⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z591 u16 16),Z4600,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5499 u56 56) u120 120),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2317 109),(R Z6824 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3263⟩⟩,⟨⟨⟨Z149,Z3589,Z149,Z149⟩,⟨Z929,(R (R Z4933 u56 56) u120 120),Z929,Z929⟩,⟨Z1875,(R (R Z5824 u56 56) u120 120),Z1875,Z1875⟩,⟨(R u49 Z2529 49),(R (R Z7601 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z285,Z3842,Z285,Z285⟩,⟨Z1102,(R (R Z5138 u78 78) u96 96),Z1102,Z1102⟩,⟨Z2022,(R (R Z6134 u30 30) u94 94),Z2022,Z2022⟩,Z2768⟩,⟨⟨(R u65 Z440 65),(R (R Z4238 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z5363 u96 96),Z1335,Z1335⟩,⟨(R u43 Z2224 43),(R Z6476 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨(R u45 Z622 45),Z4688,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 Z1579 27),(R (R Z5628 u56 56) u120 120),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2334 45),(R (R Z6992 u30 30) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3436,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5721 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7310 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z182,Z3671,Z182,Z182⟩,⟨Z998,Z5006,Z998,Z998⟩,⟨(R u109 Z1924 109),(R (R Z5871 u56 56) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2602 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z3979 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1189 87),(R Z5198 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2075 u56 56),(R (R (R Z6257 u16 16) u30 30) u94 94),(R Z2075 u56 56),(R Z2075 u56 56)⟩,(R u87 Z2831 87)⟩,⟨⟨Z495,Z4450,Z495,Z495⟩,⟨(R u27 Z1366 27),Z5402,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2246 43),(R (R Z6584 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z821,Z4812,Z821,Z821⟩,⟨Z1780,(R Z5755 u96 96),Z1780,Z1780⟩,⟨(R u49 Z2495 49),Z7400,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3741,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1024,Z5045,Z1024,Z1024⟩,⟨Z1965,(R (R Z5994 u30 30) u94 94),Z1965,Z1965⟩,(R u124 Z2663 124)⟩,⟨⟨Z357,Z4092,Z357,Z357⟩,⟨(R (R Z1223 u23 23) u56 56),Z5242,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2102,Z6330,Z2102,Z2102⟩,Z2965⟩,⟨⟨(R u107 Z545 107),Z4552,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1424,(R (R (R Z5469 u56 56) u96 96) u120 120),Z1424,Z1424⟩,⟨(R u45 Z2301 45),Z6690,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z905,(R (R Z4894 u56 56) u120 120),Z905,Z905⟩,⟨Z1847,(R (R (R Z5784 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2516 113),(R Z7502 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z261,Z3795,Z261,Z261⟩,⟨(R u87 Z1070 87),(R (R Z5078 u78 78) u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,Z6076,Z1993,Z1993⟩,(R u113 Z2713 113)⟩,⟨⟨Z390,(R Z4172 u78 78),Z390,Z390⟩,⟨Z1307,Z5290,Z1307,Z1307⟩,⟨Z2204,(R Z6404 u88 88),Z2204,Z2204⟩,Z2991⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨Z1510,Z5602,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z6843,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨Z933,Z4947,Z933,Z933⟩,⟨Z1880,(R (R Z5833 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2549 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1111,(R (R Z5149 u78 78) u96 96),Z1111,Z1111⟩,⟨Z2043,Z6152,Z2043,Z2043⟩,Z2778⟩,⟨⟨Z463,Z4270,Z463,Z463⟩,⟨Z1342,Z5371,Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6522,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u45 Z634 45),(R (R Z4696 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z5638,Z1588,Z1588⟩,⟨(R u45 Z2338 45),(R (R Z7007 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3385,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R (R Z4716 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1618 87),Z5645,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z167,Z3619,Z167,Z167⟩,⟨(R u87 Z969 87),Z4961,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1885,(R (R Z5843 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R Z7673 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3875,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1140,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1140,Z1140⟩,⟨Z2049,Z6194,Z2049,Z2049⟩,(R Z2783 u120 120)⟩,⟨⟨Z472,(R (R Z4300 u56 56) u120 120),Z472,Z472⟩,⟨(R Z1354 u94 94),(R Z5377 u96 96),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2234 107),Z6554,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u124 Z3102 124)⟩⟩,⟨⟨⟨Z35,Z3456,Z35,Z35⟩,⟨Z752,(R (R Z4780 u56 56) u120 120),Z752,Z752⟩,⟨Z1754,Z5738,Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7335 u16 16) u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z188,Z3694,Z188,Z188⟩,⟨Z1003,(R Z5015 u96 96),Z1003,Z1003⟩,⟨Z1939,Z5962,Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4048,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1194 87),(R (R Z5204 u56 56) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2082,Z6294,Z2082,Z2082⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z506 u78 78),(R Z4514 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1383 27),Z5410,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2270 107),(R (R Z6590 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4858,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u43 Z1792 43),(R Z5766 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2505 49),(R Z7424 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,(R (R Z5052 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1976,Z6014,Z1976,Z1976⟩,(R u124 Z2674 124)⟩,⟨⟨Z366,(R (R Z4108 u56 56) u120 120),Z366,Z366⟩,⟨(R u27 Z1255 27),(R (R Z5264 u56 56) u120 120),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6356 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u124 Z2975 124)⟩,⟨⟨Z565,(R Z4572 u96 96),Z565,Z565⟩,⟨(R u124 Z1455 124),Z5483,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2310 45),(R (R Z6784 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z921,(R Z4906 u78 78),Z921,Z921⟩,⟨Z1857,(R (R Z5798 u56 56) u120 120),Z1857,Z1857⟩,⟨Z2522,Z7517,Z2522,Z2522⟩⟩,⟨⟨Z269,Z3813,Z269,Z269⟩,⟨(R u87 Z1083 87),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,(R Z6108 u16 16),Z2006,Z2006⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z402 u88 88),(R Z4184 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1316,Z5306,Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z6432,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z612,Z4675,Z612,Z612⟩,⟨(R Z1517 u94 94),(R Z5609 u96 96),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6908 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3412,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4720 u56 56) u120 120),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5652,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2382,(R (R Z7248 u30 30) u94 94),Z2382,Z2382⟩⟩,⟨⟨Z175,Z3635,Z175,Z175⟩,⟨Z991,(R Z4981 u96 96),Z991,Z991⟩,⟨Z1889,Z5855,Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R (R Z7733 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z309,Z3880,Z309,Z309⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R (R Z5179 u56 56) u78 78) u120 120),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2054,Z6216,Z2054,Z2054⟩,Z2801⟩,⟨⟨Z477,(R (R Z4354 u56 56) u120 120),Z477,Z477⟩,⟨(R Z1358 u94 94),(R (R Z5386 u56 56) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2238 107),(R (R Z6571 u30 30) u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z773,Z4792,Z773,Z773⟩,⟨Z1770,(R (R Z5743 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u128 Z2480 128),(R Z7357 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z192,Z3713,Z192,Z192⟩,⟨Z1007,Z5023,Z1007,Z1007⟩,⟨Z1953,Z5974,Z1953,Z1953⟩,Z2628⟩,⟨⟨Z344,Z4064,Z344,Z344⟩,⟨(R (R u87 Z1198 87) u88 88),Z5216,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2090,Z6306,Z2090,Z2090⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z511 u78 78),Z4532,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6605,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3163⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4864 u56 56) u96 96) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5774 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z7439,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3765,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1040 u88 88),(R Z5058 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1984,Z6036,Z1984,Z1984⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z377 u16 16),(R Z4132 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1286,(R Z5270 u96 96),Z1286,Z1286⟩,⟨Z2175,(R (R Z6366 u30 30) u94 94),Z2175,Z2175⟩,Z2982⟩,⟨⟨(R Z588 u16 16),(R (R (R Z4576 u56 56) u96 96) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1483,Z5494,Z1483,Z1483⟩,⟨(R u109 Z2314 109),Z6801,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z926,Z4922,Z926,Z926⟩,⟨Z1867,Z5810,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R (R Z7535 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z276,Z3823,Z276,Z276⟩,⟨Z1098,(R Z5121 u78 78),Z1098,Z1098⟩,⟨Z2018,Z6116,Z2018,Z2018⟩,Z2751⟩,⟨⟨(R u1 Z414 1),Z4212,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,Z5346,Z1323,Z1323⟩,⟨(R u43 Z2221 43),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z616,(R (R Z4679 u56 56) u120 120),Z616,Z616⟩,⟨Z1575,(R Z5616 u96 96),Z1575,Z1575⟩,⟨(R u45 Z2331 45),(R (R Z6962 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z696 u30 30),(R Z4752 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z5713 u56 56) u96 96) u120 120),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7297 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z179,Z3654,Z179,Z179⟩,⟨Z995,Z4989,Z995,Z995⟩,⟨(R u45 Z1905 45),Z5862,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2587 49),(R (R Z7737 u30 30) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3884,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1186 87),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2062,(R Z6244 u16 16),Z2062,Z2062⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z484,Z4426,Z484,Z484⟩,⟨(R u27 Z1363 27),Z5396,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2242,(R (R Z6578 u30 30) u94 94),Z2242,Z2242⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z808,Z4802,Z808,Z808⟩,⟨Z1775,(R (R Z5749 u56 56) u120 120),Z1775,Z1775⟩,⟨(R u49 Z2491 49),(R Z7371 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1018,(R (R Z5038 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,(R (R Z2653 u56 56) u60 60)⟩,⟨⟨Z353,(R Z4082 u96 96),Z353,Z353⟩,⟨Z1215,Z5221,Z1215,Z1215⟩,⟨(R Z2099 u120 120),(R (R Z6316 u30 30) u94 94),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2953⟩,⟨⟨(R u43 Z525 43),(R (R Z4539 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u27 Z1418 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6676,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3545,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4879 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z249,Z3774,Z249,Z249⟩,⟨(R Z1064 u23 23),(R Z5071 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1990,Z6052,Z1990,Z1990⟩,(R u49 Z2700 49)⟩,⟨⟨Z384,(R Z4166 u78 78),Z384,Z384⟩,⟨(R Z1304 u91 91),(R (R Z5281 u56 56) u120 120),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2201,Z6380,Z2201,Z2201⟩,(R u124 Z2987 124)⟩,⟨⟨Z592,(R (R Z4608 u56 56) u120 120),Z592,Z592⟩,⟨(R Z1491 u30 30),Z5502,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2319 109),Z6834,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨Z152,Z3591,Z152,Z152⟩,⟨Z930,Z4935,Z930,Z930⟩,⟨Z1876,(R (R Z5828 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u49 Z2530 49),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z286,Z3845,Z286,Z286⟩,⟨Z1105,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1105,Z1105⟩,⟨Z2032,(R (R Z6136 u30 30) u94 94),Z2032,Z2032⟩,Z2769⟩,⟨⟨Z455,(R (R Z4240 u56 56) u120 120),Z455,Z455⟩,⟨Z1336,Z5366,Z1336,Z1336⟩,⟨(R u43 Z2225 43),(R Z6484 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u45 Z628 45),Z4690,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1582,Z5631,Z1582,Z1582⟩,⟨(R u45 Z2335 45),(R (R Z7002 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z747 u16 16),Z4768,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5724,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z184,Z3672,Z184,Z184⟩,⟨Z999,Z5007,Z999,Z999⟩,⟨(R u109 Z1925 109),Z5882,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2603 113),(R (R Z7778 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z3984,Z331,Z331⟩,⟨(R u87 Z1190 87),Z5200,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,(R (R (R Z6258 u16 16) u30 30) u94 94),Z2076,Z2076⟩,(R u87 Z2832 87)⟩,⟨⟨Z499,Z4452,Z499,Z499⟩,⟨(R u27 Z1367 27),(R (R Z5404 u56 56) u120 120),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2247 43),(R (R Z6585 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z4834 u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1781,(R (R (R Z5757 u56 56) u96 96) u120 120),Z1781,Z1781⟩,⟨(R u49 Z2496 49),Z7401,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1025,Z5046,Z1025,Z1025⟩,⟨Z1967,(R (R Z5996 u30 30) u94 94),Z1967,Z1967⟩,Z2664⟩,⟨⟨Z359,Z4100,Z359,Z359⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5243 u56 56) u120 120),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6332,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u107 Z547 107),(R Z4556 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1425,(R Z5472 u96 96),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6696,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3551,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z906,Z4897,Z906,Z906⟩,⟨Z1849,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R u87 Z1071 87),(R Z5082 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,Z6078,Z1994,Z1994⟩,(R u113 Z2714 113)⟩,⟨⟨Z392,(R (R (R Z4173 u56 56) u78 78) u120 120),Z392,Z392⟩,⟨Z1309,(R (R Z5294 u56 56) u120 120),Z1309,Z1309⟩,⟨Z2205,(R (R Z6414 u30 30) u94 94),Z2205,Z2205⟩,Z2992⟩,⟨⟨Z603,(R (R Z4636 u56 56) u120 120),Z603,Z603⟩,⟨(R Z1513 u94 94),Z5603,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2323 109),(R (R Z6848 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3317⟩⟩,⟨⟨⟨Z162,Z3614,Z162,Z162⟩,⟨Z934,(R (R Z4948 u56 56) u120 120),Z934,Z934⟩,⟨Z1881,(R (R Z5834 u56 56) u120 120),Z1881,Z1881⟩,⟨(R u113 Z2550 113),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3866,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1114,(R (R Z5151 u78 78) u96 96),Z1114,Z1114⟩,⟨Z2044,Z6156,Z2044,Z2044⟩,Z2779⟩,⟨⟨Z465,(R Z4276 u96 96),Z465,Z465⟩,⟨Z1343,Z5372,Z1343,Z1343⟩,⟨(R u107 Z2229 107),(R (R Z6534 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u109 Z657 109),Z4704,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1591 27),(R (R Z5639 u56 56) u120 120),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2339 45),Z7010,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3388,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),(R (R Z4717 u56 56) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1621 u91 91) u96 96),Z5646,(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2361 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z172,Z3620,Z172,Z172⟩,⟨(R Z986 u91 91),(R (R Z4962 u56 56) u120 120),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1886,(R (R Z5848 u56 56) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3876,Z300,Z300⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5166 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2050,(R (R Z6198 u30 30) u94 94),Z2050,Z2050⟩,(R Z2784 u120 120)⟩,⟨⟨Z474,Z4312,Z474,Z474⟩,⟨(R Z1355 u94 94),(R (R (R Z5378 u56 56) u96 96) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2235 107),Z6558,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3458,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z755,Z4783,Z755,Z755⟩,⟨Z1755,(R (R Z5739 u56 56) u120 120),Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z189,Z3707,Z189,Z189⟩,⟨Z1004,(R Z5016 u96 96),Z1004,Z1004⟩,⟨Z1943,Z5964,Z1943,Z1943⟩,(R u113 Z2616 113)⟩,⟨⟨(R u87 Z340 87),(R Z4052 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5206,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2084,Z6296,Z2084,Z2084⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z507 u78 78),(R Z4516 u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1384 27),Z5411,(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6592 u30 30) u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4859 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1793 43),(R Z5767 u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2506 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3762,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1036 u88 88),(R (R Z5053 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1981,Z6016,Z1981,Z1981⟩,(R Z2677 u120 120)⟩,⟨⟨Z369,Z4116,Z369,Z369⟩,⟨(R u27 Z1257 27),Z5266,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6358,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u124 Z2976 124)⟩,⟨⟨Z579,(R (R (R Z4573 u56 56) u96 96) u120 120),Z579,Z579⟩,⟨(R u124 Z1459 124),(R (R Z5484 u56 56) u120 120),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2311 45),(R Z6794 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3560,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z922,(R Z4908 u78 78),Z922,Z922⟩,⟨Z1858,(R (R Z5803 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2523 49),(R (R Z7522 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z270,Z3816,Z270,Z270⟩,⟨Z1093,(R Z5100 u78 78),Z1093,Z1093⟩,⟨Z2012,Z6110,Z2012,Z2012⟩,Z2731⟩,⟨⟨(R Z403 u88 88),(R Z4188 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1317,(R (R Z5308 u56 56) u120 120),Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z6440,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z613,Z4676,Z613,Z613⟩,⟨Z1518,(R Z5611 u96 96),Z1518,Z1518⟩,⟨(R u109 Z2328 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z693 u16 16),Z4732,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5708 u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7257 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z176,Z3637,Z176,Z176⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨Z1890,Z5856,Z1890,Z1890⟩,⟨Z2575,(R (R Z7734 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z315,Z3881,Z315,Z315⟩,⟨(R Z1146 u94 94),(R Z5181 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2056,Z6220,Z2056,Z2056⟩,Z2804⟩,⟨⟨Z478,(R (R Z4356 u56 56) u120 120),Z478,Z478⟩,⟨(R Z1359 u94 94),Z5391,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2239 107),(R (R Z6572 u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z774,Z4794,Z774,Z774⟩,⟨Z1771,Z5745,Z1771,Z1771⟩,⟨(R u128 Z2481 128),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z193,Z3715,Z193,Z193⟩,⟨Z1008,(R (R Z5025 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1955,Z5976,Z1955,Z1955⟩,(R (R Z2650 u56 56) u60 60)⟩,⟨⟨(R u87 Z345 87),Z4070,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5217,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2093,Z6310,Z2093,Z2093⟩,Z2942⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨(R u27 Z1414 27),(R (R Z5439 u56 56) u120 120),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2275 107),Z6614,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨Z87,Z3522,Z87,Z87⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4866 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),(R (R (R Z5775 u56 56) u96 96) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1041 u88 88),(R Z5062 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1985,(R Z6040 u16 16),Z1985,Z1985⟩,(R u49 Z2688 49)⟩,⟨⟨Z380,(R Z4140 u78 78),Z380,Z380⟩,⟨Z1287,(R Z5272 u96 96),Z1287,Z1287⟩,⟨Z2176,(R (R Z6368 u30 30) u94 94),Z2176,Z2176⟩,(R u124 Z2984 124)⟩,⟨⟨Z589,(R Z4586 u96 96),Z589,Z589⟩,⟨Z1484,(R (R Z5495 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u109 Z2315 109),(R Z6819 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 Z3244 128)⟩⟩,⟨⟨⟨Z139,Z3575,Z139,Z139⟩,⟨Z927,(R Z4927 u96 96),Z927,Z927⟩,⟨Z1869,(R (R Z5813 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2527 49),Z7552,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z277,Z3825,Z277,Z277⟩,⟨Z1099,(R Z5122 u78 78),Z1099,Z1099⟩,⟨Z2020,(R Z6124 u88 88),Z2020,Z2020⟩,Z2754⟩,⟨⟨(R u65 Z434 65),(R Z4216 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5347,Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z617,(R (R Z4680 u56 56) u120 120),Z617,Z617⟩,⟨Z1576,(R (R Z5621 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4753 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5716 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z180,Z3660,Z180,Z180⟩,⟨Z996,Z4990,Z996,Z996⟩,⟨Z1913,(R (R Z5864 u56 56) u120 120),Z1913,Z1913⟩,⟨(R u49 Z2588 49),(R (R Z7770 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3885,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1187 87),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2064,(R (R Z6248 u16 16) u88 88),Z2064,Z2064⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z488,(R Z4430 u96 96),Z488,Z488⟩,⟨(R u27 Z1364 27),(R (R Z5399 u56 56) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2243 43),(R (R Z6580 u30 30) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z810,Z4805,Z810,Z810⟩,⟨Z1778,(R Z5753 u96 96),Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z7384 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1019,Z5042,Z1019,Z1019⟩,⟨Z1962,Z5990,Z1962,Z1962⟩,(R (R Z2654 u56 56) u60 60)⟩,⟨⟨Z354,(R Z4084 u96 96),Z354,Z354⟩,⟨Z1218,Z5236,Z1218,Z1218⟩,⟨(R Z2100 u120 120),Z6318,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2963⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4540 u56 56) u120 120),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u27 Z1419 27),(R Z5467 u96 96),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2299 45),Z6678,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R (R Z4885 u56 56) u120 120),Z883,Z883⟩,⟨Z1837,(R Z5781 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,Z3793,Z256,Z256⟩,⟨(R Z1065 u23 23),(R Z5075 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1991,(R Z6056 u88 88),Z1991,Z1991⟩,(R u113 Z2708 113)⟩,⟨⟨Z386,(R Z4167 u78 78),Z386,Z386⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨Z2202,Z6384,Z2202,Z2202⟩,(R u124 Z2988 124)⟩,⟨⟨Z597,Z4616,Z597,Z597⟩,⟨Z1492,(R (R Z5504 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u109 Z2320 109),(R (R Z6839 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨⟨Z158,Z3595,Z158,Z158⟩,⟨Z931,(R Z4942 u96 96),Z931,Z931⟩,⟨Z1878,Z5830,Z1878,Z1878⟩,⟨(R u49 Z2531 49),(R Z7647 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z3847,Z289,Z289⟩,⟨Z1107,(R Z5146 u78 78),Z1107,Z1107⟩,⟨Z2038,Z6144,Z2038,Z2038⟩,Z2770⟩,⟨⟨Z459,Z4246,Z459,Z459⟩,⟨Z1337,Z5368,Z1337,Z1337⟩,⟨(R u107 Z2226 107),(R (R Z6498 u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u124 Z3087 124)⟩,⟨⟨(R u45 Z631 45),Z4692,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1584 27),Z5632,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2336 45),(R (R Z7003 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z748 u16 16),Z4769,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5727,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z185,Z3680,Z185,Z185⟩,⟨Z1000,(R (R Z5008 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u109 Z1930 109),Z5895,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2604 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4011 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1191 87),Z5201,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2077,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2077,Z2077⟩,(R u87 Z2833 87)⟩,⟨⟨Z500,(R (R Z4454 u56 56) u120 120),Z500,Z500⟩,⟨(R u27 Z1371 27),Z5406,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2249 43),(R (R Z6586 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4837,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1782,(R Z5759 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2497 49),Z7405,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1029,(R (R Z5047 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1972,Z6000,Z1972,Z1972⟩,(R u124 Z2668 124)⟩,⟨⟨Z360,(R (R Z4105 u56 56) u120 120),Z360,Z360⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5258 u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6338,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u107 Z551 107),(R Z4557 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1430,Z5476,Z1430,Z1430⟩,⟨(R u45 Z2307 45),(R (R Z6722 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z907,(R (R Z4899 u56 56) u120 120),Z907,Z907⟩,⟨Z1850,(R Z5788 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z7506 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,Z3800,Z263,Z263⟩,⟨(R u87 Z1072 87),(R Z5083 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1995,Z6084,Z1995,Z1995⟩,(R u113 Z2718 113)⟩,⟨⟨Z394,(R (R (R Z4174 u56 56) u78 78) u120 120),Z394,Z394⟩,⟨Z1310,Z5296,Z1310,Z1310⟩,⟨Z2206,(R (R Z6416 u30 30) u94 94),Z2206,Z2206⟩,Z2999⟩,⟨⟨Z608,(R (R Z4660 u56 56) u120 120),Z608,Z608⟩,⟨(R Z1514 u94 94),(R (R Z5604 u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2324 109),(R (R Z6850 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3319⟩⟩,⟨⟨⟨Z164,Z3615,Z164,Z164⟩,⟨Z936,Z4951,Z936,Z936⟩,⟨Z1882,(R (R Z5839 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2551 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z296,Z3868,Z296,Z296⟩,⟨Z1127,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1127,Z1127⟩,⟨Z2046,Z6174,Z2046,Z2046⟩,Z2780⟩,⟨⟨Z466,Z4280,Z466,Z466⟩,⟨Z1347,(R Z5373 u96 96),Z1347,Z1347⟩,⟨(R u107 Z2230 107),(R (R Z6536 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u109 Z659 109),Z4706,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1612 87),Z5641,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2356 109),(R Z7062 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z676,(R (R Z4718 u56 56) u120 120),Z676,Z676⟩,⟨Z1630,(R (R Z5648 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u109 Z2363 109),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z173,Z3632,Z173,Z173⟩,⟨Z989,Z4965,Z989,Z989⟩,⟨Z1887,(R (R Z5849 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5168 u56 56) u78 78) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2051,(R (R Z6200 u30 30) u94 94),Z2051,Z2051⟩,(R Z2786 u120 120)⟩,⟨⟨Z475,Z4318,Z475,Z475⟩,⟨(R Z1356 u94 94),(R Z5381 u96 96),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2236 107),(R (R Z6569 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R Z4789 u96 96),Z758,Z758⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z190,Z3708,Z190,Z190⟩,⟨Z1005,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1005,Z1005⟩,⟨Z1946,(R Z5968 u16 16),Z1946,Z1946⟩,(R u113 Z2617 113)⟩,⟨⟨Z341,Z4060,Z341,Z341⟩,⟨(R (R u87 Z1196 87) u88 88),Z5207,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2086,Z6300,Z2086,Z2086⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u78 78),Z4522,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1385 27),(R (R Z5413 u56 56) u120 120),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2272 107),(R (R Z6594 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3153⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4860 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1801 43),(R (R (R Z5770 u56 56) u96 96) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),(R Z7428 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),Z5056,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1982,Z6024,Z1982,Z1982⟩,Z2681⟩,⟨⟨Z372,Z4120,Z372,Z372⟩,⟨(R u27 Z1267 27),Z5267,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6362,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2978⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4574 u56 56) u96 96) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1466,(R (R Z5490 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u45 Z2312 45),Z6795,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z923,(R Z4912 u78 78),Z923,Z923⟩,⟨Z1859,Z5806,Z1859,Z1859⟩,⟨(R u49 Z2524 49),Z7523,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z271,Z3817,Z271,Z271⟩,⟨Z1095,(R Z5101 u78 78),Z1095,Z1095⟩,⟨Z2015,Z6112,Z2015,Z2015⟩,Z2734⟩,⟨⟨(R Z404 u88 88),Z4192,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1321,(R (R Z5309 u56 56) u120 120),Z1321,Z1321⟩,⟨(R u43 Z2216 43),Z6444,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z614,(R (R Z4677 u56 56) u120 120),Z614,Z614⟩,⟨Z1572,(R Z5612 u96 96),Z1572,Z1572⟩,⟨Z2329,(R Z6926 u16 16),Z2329,Z2329⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4738,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5711 u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7261 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z177,Z3639,Z177,Z177⟩,⟨Z993,Z4986,Z993,Z993⟩,⟨(R u45 Z1892 45),(R (R Z5858 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),(R (R Z7735 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z318,Z3882,Z318,Z318⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5182 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2058,(R Z6236 u16 16),Z2058,Z2058⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z480,Z4367,Z480,Z480⟩,⟨(R u27 Z1361 27),Z5392,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2240 107),(R (R Z6574 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z775,(R (R Z4795 u56 56) u120 120),Z775,Z775⟩,⟨Z1772,Z5746,Z1772,Z1772⟩,⟨Z2483,(R (R (R Z7366 u16 16) u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨Z194,Z3716,Z194,Z194⟩,⟨Z1009,(R (R Z5032 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1956,Z5980,Z1956,Z1956⟩,(R Z2651 u56 56)⟩,⟨⟨(R u87 Z346 87),Z4072,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1212,(R (R Z5218 u56 56) u120 120),Z1212,Z1212⟩,⟨(R Z2096 u120 120),Z6312,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2946⟩,⟨⟨(R u43 Z519 43),(R (R Z4537 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1415 27),Z5442,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6618,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z88,Z3524,Z88,Z88⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4867 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5777 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),Z7448,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨Z1986,Z6044,Z1986,Z1986⟩,(R u49 Z2693 49)⟩,⟨⟨Z381,(R (R Z4152 u78 78) u96 96),Z381,Z381⟩,⟨(R Z1301 u91 91),(R (R (R Z5273 u56 56) u96 96) u120 120),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2177,Z6370,Z2177,Z2177⟩,(R u124 Z2985 124)⟩,⟨⟨(R Z590 u16 16),(R Z4588 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1489 u30 30),Z5498,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2316 109),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨Z141,Z3578,Z141,Z141⟩,⟨Z928,Z4932,Z928,Z928⟩,⟨Z1873,(R (R Z5819 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z283,Z3830,Z283,Z283⟩,⟨Z1101,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1101,Z1101⟩,⟨Z2021,(R (R Z6133 u30 30) u94 94),Z2021,Z2021⟩,(R Z2757 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4220,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1330 u30 30),(R (R Z5348 u56 56) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2223 43),(R Z6464 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z618,Z4686,Z618,Z618⟩,⟨(R u27 Z1578 27),Z5624,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2333 45),(R (R Z6983 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3434,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z724,(R (R Z4758 u78 78) u96 96),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5719,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z181,Z3665,Z181,Z181⟩,⟨Z997,(R Z5002 u96 96),Z997,Z997⟩,⟨(R u109 Z1918 109),(R (R Z5865 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2591 49),(R (R Z7772 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,Z3886,Z328,Z328⟩,⟨(R u87 Z1188 87),Z5197,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2067,(R Z6256 u16 16),Z2067,Z2067⟩,(R u87 Z2828 87)⟩,⟨⟨Z489,(R Z4432 u96 96),Z489,Z489⟩,⟨(R u27 Z1365 27),Z5401,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2244 43),(R (R Z6582 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3491,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z812,(R (R Z4809 u56 56) u120 120),Z812,Z812⟩,⟨Z1779,(R Z5754 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2493 49),(R Z7399 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1023,(R (R Z5043 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1964,Z5992,Z1964,Z1964⟩,(R u124 Z2662 124)⟩,⟨⟨Z356,Z4088,Z356,Z356⟩,⟨(R Z1222 u23 23),(R Z5237 u96 96),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2101 u120 120),Z6320,(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z2964⟩,⟨⟨(R u107 Z542 107),Z4550,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1421 27),(R Z5468 u96 96),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2300 45),Z6684,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3547,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z904,(R (R Z4890 u56 56) u120 120),Z904,Z904⟩,⟨Z1841,(R Z5782 u96 96),Z1841,Z1841⟩,⟨(R u113 Z2515 113),Z7474,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z258,Z3794,Z258,Z258⟩,⟨Z1067,(R Z5077 u78 78),Z1067,Z1067⟩,⟨Z1992,(R (R Z6068 u30 30) u94 94),Z1992,Z1992⟩,(R u113 Z2712 113)⟩,⟨⟨Z388,(R Z4168 u78 78),Z388,Z388⟩,⟨(R Z1306 u91 91),(R (R Z5288 u56 56) u120 120),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2203,Z6390,Z2203,Z2203⟩,Z2990⟩,⟨⟨Z599,Z4618,Z599,Z599⟩,⟨Z1503,(R (R Z5505 u56 56) u120 120),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z6840,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨⟨Z159,Z3596,Z159,Z159⟩,⟨Z932,Z4946,Z932,Z932⟩,⟨Z1879,Z5831,Z1879,Z1879⟩,⟨(R u49 Z2532 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨Z1108,(R Z5147 u78 78),Z1108,Z1108⟩,⟨Z2041,Z6148,Z2041,Z2041⟩,Z2777⟩,⟨⟨Z460,Z4252,Z460,Z460⟩,⟨Z1341,(R (R Z5369 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u107 Z2227 107),(R (R Z6500 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u45 Z633 45),(R (R Z4694 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u27 Z1585 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2337 45),(R (R Z7005 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3452,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z749 u16 16),Z4773,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R (R Z5728 u56 56) u120 120),Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R (R Z7323 u16 16) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z186,Z3682,Z186,Z186⟩,⟨Z1001,Z5010,Z1001,Z1001⟩,⟨(R u109 Z1931 109),Z5956,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2605 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4034 u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),Z5202,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2079,(R Z6264 u16 16),Z2079,Z2079⟩,(R Z2834 u120 120)⟩,⟨⟨Z501,Z4464,Z501,Z501⟩,⟨(R u27 Z1381 27),Z5407,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u43 Z2251 43),(R (R Z6587 u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4849 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1784,(R Z5760 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2499 49),Z7406,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1030,Z5049,Z1030,Z1030⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,(R u124 Z2669 124)⟩,⟨⟨Z363,(R (R Z4106 u56 56) u120 120),Z363,Z363⟩,⟨(R (R Z1226 u23 23) u56 56),Z5260,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6340,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u107 Z556 107),(R Z4558 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1453,(R (R Z5477 u56 56) u120 120),Z1453,Z1453⟩,⟨(R u45 Z2308 45),(R Z6769 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3555,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z908,(R (R Z4900 u56 56) u120 120),Z908,Z908⟩,⟨Z1853,(R (R Z5792 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z7507 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3810,Z267,Z267⟩,⟨Z1076,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1076,Z1076⟩,⟨Z1996,Z6092,Z1996,Z1996⟩,(R u113 Z2719 113)⟩,⟨⟨Z397,(R (R (R Z4175 u56 56) u78 78) u120 120),Z397,Z397⟩,⟨Z1311,(R (R Z5299 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u43 Z2210 43),Z6424,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨Z610,Z4673,Z610,Z610⟩,⟨(R Z1515 u94 94),Z5606,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z6851 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3321⟩⟩,⟨⟨⟨Z165,Z3616,Z165,Z165⟩,⟨(R Z959 u23 23),(R Z4956 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1883,Z5841,Z1883,Z1883⟩,⟨(R u113 Z2552 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3873,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1128,(R (R Z5156 u78 78) u96 96),Z1128,Z1128⟩,⟨Z2047,Z6178,Z2047,Z2047⟩,(R Z2781 u120 120)⟩,⟨⟨Z470,Z4290,Z470,Z470⟩,⟨Z1348,(R Z5374 u96 96),Z1348,Z1348⟩,⟨(R u107 Z2232 107),Z6540,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u109 Z660 109),Z4708,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1613 87),Z5642,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2357 109),(R (R Z7128 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27092 ok27092)
