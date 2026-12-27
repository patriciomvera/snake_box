import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 57349) (lf 57349)) (node (lf 96218878664843) (lf 105565330604086) (lf 96218878664843) (lf 96218878664843)) (node (lf 13758980235) (lf 950349690858405902) (lf 13758980235) (lf 13758980235)) (node (lf 1639370194860933196) (lf 936826793187737614) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 900799099506311300) (lf 3375481) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1369129474381430824) (lf 6442778654) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1080978823360118984) (lf 1044957720237375526) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9224480056519836713138) (lf 1071954575231434800) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 26939175837705) (lf 7084234350616960499728) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 131955086950476) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 15973736558) (lf 1007709) (lf 1007709)) (node (lf 8523833451) (lf 8560226102284798001212) (lf 8523833451) (lf 8523833451))) (node (node (lf 118757524668552) (lf 12885426206) (lf 118757524668552) (lf 118757524668552)) (node (lf 17181450430) (lf 954876377143345230) (lf 17181450430) (lf 17181450430)) (node (lf 7047258149) (lf 140753864646772) (lf 7047258149) (lf 7047258149)) (lf 1157564758855909568))) (node (node (node (lf 873778601320824964) (lf 3457353) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 130303739076749) (lf 16643981370) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1062972117136277518) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167116) (lf 103364025614356) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 3408255) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177462849682) (lf 112155286781982) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 102762974726248130400632852) (lf 1062972119015325738) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 936853181466918960) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114358941237384) (lf 139647641436176) (lf 114358941237384) (lf 114358941237384)) (node (lf 139101174472877) (lf 9298276001523035996206) (lf 139101174472877) (lf 139101174472877)) (node (lf 1728715) (lf 1071979319478042684) (lf 1728715) (lf 1728715)) (lf 141304224768245)) (node (node (lf 6510092305) (lf 13422362664) (lf 6510092305) (lf 6510092305)) (node (lf 117111747289221) (lf 1004384089891045384) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 93467615510536) (lf 15369543845) (lf 15369543845)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3391835) (lf 13221601413) (lf 13221601413)) (node (lf 61027123601455) (lf 136352864600136) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465414) (lf 1004410478975811604) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485231) (lf 104464611000356) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112711552835717) (lf 12885450816) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996995749) (lf 1135043453861691422) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038938879508502) (lf 129757338239024) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121147447) (lf 17181327410) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516071190675) (lf 9371810759746200797200) (lf 99516071190675) (lf 99516071190675)) (node (lf 69823350956063) (lf 1135007169977778230) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980353229) (lf 950373883738456132) (lf 16980353229) (lf 16980353229)) (lf 9445872510601273245884)) (node (node (lf 1026919682631049348) (lf 14228488276) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 1062972116733624328) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 7231970428395444469768) (lf 66527500509225) (lf 66527500509225)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 131404458746027) (lf 136353669906516) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523123217) (lf 1071979317867429924) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419347153) (lf 127554489745446) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 783705509597364358) (lf 13087637600) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1499191) (lf 136347495383080) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1071979318806954034) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 17181474884) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10268893331) (lf 136349643374616) (lf 10268893331) (lf 10268893331)) (node (lf 1144019871287656622) (lf 9298077853035035983936) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 876611) (lf 140752455336016) (lf 876611) (lf 876611)) (lf 9445881518900173848766)) (node (node (lf 1035927981531652230) (lf 136351119769646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 950362884863918092) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 140746883989516) (lf 7449976939) (lf 7449976939)) (lf 3227955)))) (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 128654538801323) (lf 116560447045686) (lf 128654538801323) (lf 128654538801323)) (node (lf 1679437) (lf 122605076348942) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 8781496933888400261134) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1138699) (lf 3473785) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 819750793317302302) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 1098994318696153126) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 66528306044981) (lf 13959299120) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 44533509398541) (lf 11543904272) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550600218) (lf 819750793585803310) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679963) (lf 2097375) (lf 679963) (lf 679963)) (node (lf 16980599019) (lf 1153052359107919932) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080563215) (lf 14227767326) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 1117024663211278420) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 76974940848136) (lf 7852564549) (lf 7852564549)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 112163071557696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960629957) (lf 140751649488910) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503584176538450182190) (lf 17181081620) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 139646432919582) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 116010422517808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 1044942872669356080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3422773267) (lf 1143993478645268496) (lf 3422773267) (lf 3422773267)) (node (lf 138551351550124) (lf 1080980470881746996) (lf 138551351550124) (lf 138551351550124)) (node (lf 1663131) (lf 950367286265937982) (lf 1663131) (lf 1663131)) (lf 139105067245757)) (node (node (lf 417827) (lf 786472) (lf 417827) (lf 417827)) (node (lf 8412670170696942895236) (lf 122604673695752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 140746615554056) (lf 7449927751) (lf 7449927751)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3375457) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61026049810471) (lf 13690994764) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 1071979316793688084) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855513644349823500462) (lf 7231970443788607258660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 25840603766799) (lf 13826023502) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573477) (lf 864786790262095912) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 17181597744) (lf 2023641) (lf 2023641)) (node (lf 16712130791) (lf 8781505960878864318514) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108257235077) (lf 11543969816) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576082975) (lf 105559559241786) (lf 34638576082975) (lf 34638576082975)) (node (lf 778319) (lf 1062972120760156228) (lf 778319) (lf 778319)) (lf 14093884496544365527102)) (node (node (lf 88859811120685952419553314) (lf 16912842876) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 1099000913752653832) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1153024867827154952) (lf 132506789404873) (lf 132506789404873)) (lf 3162411))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 131403384938639) (lf 16643981408) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 1004396186532397094) (lf 53331750395921) (lf 53331750395921)) (node (lf 1085498367919587536) (lf 1153024869840420902) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 927837190347636870) (lf 107214598307894) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11437512784544503578646) (lf 1144019866924613672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385241) (lf 14966816828) (lf 5973385241) (lf 5973385241)) (node (lf 141303956283625) (lf 17181769832) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 864774695634059288) (lf 12282159239) (lf 12282159239)) (node (lf 139650796011694) (lf 1080980471687053376) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990885) (lf 1099005866588143720) (lf 1990885) (lf 1990885)) (lf 141304359002305)) (node (node (lf 26940786663433) (lf 12080070708) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668971721) (lf 950367282910494732) (lf 128107668971721) (lf 128107668971721)) (node (lf 7181262891) (lf 17181016076) (lf 7181262891) (lf 7181262891)) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 103915460059301) (lf 138550679928886) (lf 103915460059301) (lf 103915460059301)) (node (lf 59929625501773) (lf 950362884998135822) (lf 59929625501773) (lf 59929625501773)) (node (lf 132507057823949) (lf 90169885884436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2885902347) (lf 3375485) (lf 2885902347) (lf 2885902347)) (node (lf 92487031301390908245950482) (lf 1144009971319816222) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 122606955397162) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 2097200) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5436219409) (lf 9664151568) (lf 5436219409) (lf 5436219409)) (node (lf 68723839311931) (lf 95663954542638) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827037) (lf 1004410481660166204) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9002947964452679057476) (lf 2072701) (lf 2072701))) (node (node (lf 4362330137) (lf 16912449566) (lf 4362330137) (lf 4362330137)) (node (lf 97926681079912863791333380) (lf 1144052852273938528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 78074452492296) (lf 16443580645) (lf 16443580645)) (lf 3211529))) (node (node (node (lf 4630683653) (lf 3375445) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 16107700288) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 950350790772703252) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 91270471270436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1207006482449645572) (lf 1597470) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 64324987412517) (lf 131955220398110) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 116011093688368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 140751447654448) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013723795) (lf 131951059337232) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244527) (lf 864791188308705334) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321749) (lf 1044951124778221630) (lf 6510321749) (lf 6510321749)) (lf 141304224522429)) (node (node (lf 10773348921001831055364) (lf 17046683688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893181639) (lf 14966390792) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863)) (lf 3522847))) (node (node (node (lf 2617368583) (lf 3490145) (lf 2617368583) (lf 2617368583)) (node (lf 34637770711055) (lf 139651667968076) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1004396186398179364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 11140464678) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81604190059559036492267526) (lf 16644595832) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702859460757) (lf 98962489376808) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728663) (lf 950362887414054962) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 127555966140476) (lf 17114783975) (lf 17114783975))) (node (node (lf 954846693886673028) (lf 10201022488) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672815) (lf 136347495694394) (lf 69823216672815) (lf 69823216672815)) (node (lf 2089183) (lf 1099000917779185732) (lf 2089183) (lf 2089183)) (lf 141304358985919)) (node (node (lf 100617059360903) (lf 11677417518) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485877768) (lf 1004384090159480844) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 7674485122781442850828) (lf 136904835899593) (lf 136904835899593)) (lf 3309867))) (node (node (node (lf 79791760605869320014209028) (lf 3162479) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1071952929991475342) (lf 16913399932) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858316945) (lf 14966636582) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 104465013653546) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 131955624009812) (lf 26939175854093) (lf 26939175854093)) (node (lf 855784546461073558) (lf 131955220398120) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 14966882372) (lf 8120901705) (lf 8120901705)) (node (lf 1153058410315284696) (lf 7231979464182001549372) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573011789929414664) (lf 900803494800850968) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592305) (lf 927851480844189768) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 1071986468652433516) (lf 1892547) (lf 1892547)) (lf 141304224751857)) (node (node (lf 57727649128485) (lf 113261777895476) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 1062965519932293132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846282987) (lf 9002947933666353479692) (lf 16846282987) (lf 16846282987)) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 130304812884139) (lf 13825065018) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939109294114947140) (lf 950367283044712462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057627309) (lf 9932505108) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 133602810945683) (lf 131953609588766) (lf 133602810945683) (lf 133602810945683)) (node (lf 64327672045637) (lf 1004407181917274154) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664576213) (lf 1062952873400696880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114908697043081) (lf 9664462864) (lf 114908697043081) (lf 114908697043081)) (node (lf 1423205656064114740) (lf 864786792409727022) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1810587) (lf 1044957721713770556) (lf 1810587) (lf 1810587)) (lf 14020088513050675216444)) (node (node (lf 6510092319) (lf 12080021544) (lf 6510092319) (lf 6510092319)) (node (lf 112713432342661) (lf 1004379691844468744) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 738665108900970504) (lf 15906676933) (lf 15906676933)) (lf 3293453))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 34637904994343) (lf 112163608428616) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 14161182740) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 97867541135396) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835723) (lf 13087703092) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325524299797) (lf 136347495694366) (lf 64325524299797) (lf 64325524299797)) (node (lf 729111) (lf 116012436029488) (lf 729111) (lf 729111)) (node (lf 9150688575524852891828) (lf 104465550524466) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 46732801155093) (lf 9371765723749927010320) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356211743) (lf 864791190456238134) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369941) (lf 1071972722542493758) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345131196)) (node (node (lf 98967590576260) (lf 1409082) (lf 98967590576260) (lf 98967590576260)) (node (lf 13893165191) (lf 950367282642059272) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 130851011411976) (lf 16577781927) (lf 16577781927)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3195235) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 138552290541646) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523156041) (lf 950373881590972452) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074449) (lf 97867675353126) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113809185431687) (lf 13087014942) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675319574676) (lf 105557411708968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023623) (lf 1044951123972915250) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 107764890763326) (lf 2039929) (lf 2039929))) (node (node (lf 954862087250813060) (lf 113259898847256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 140200686117047) (lf 1144052852273938490) (lf 140200686117047) (lf 140200686117047)) (node (lf 942181) (lf 1044957723055947856) (lf 942181) (lf 942181)) (lf 140204310388927)) (node (node (lf 100067236438150) (lf 113261375242286) (lf 100067236438150) (lf 100067236438150)) (node (lf 110514274869385) (lf 122604942131212) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425608) (lf 846753699786522636) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3244337))) (node (node (node (lf 84122371432581) (lf 3482023) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189333009) (lf 139654889193596) (lf 26941189333009) (lf 26941189333009)) (node (lf 132505178579145) (lf 950367284655325222) (lf 132505178579145) (lf 132505178579145)) (node (lf 16846332147) (lf 9002866885365735079978) (lf 16846332147) (lf 16846332147))) (node (node (lf 44531361898505) (lf 139654084452478) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220062870) (lf 139654083887144) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 15571083368) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 7674728343549600366652) (lf 2056315) (lf 2056315))) (node (node (lf 972861642219094152) (lf 11677319198) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953567420) (lf 927853679867445324) (lf 12953567420) (lf 12953567420)) (node (lf 1089999768121016514) (lf 140753327874156) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 1157564759124410608)) (node (node (lf 10994520702000933650442) (lf 136351522422836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1663051) (lf 1099000914021089292) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 6936741461720796839950) (lf 15772246187) (lf 15772246187)) (lf 3440955))))) (node (node (node (node (node (lf 90117) (lf 3244349) (lf 90117) (lf 90117)) (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (node (lf 15772278987) (lf 1004392886386851854) (lf 15772278987) (lf 15772278987)) (node (lf 1639378441399517260) (lf 140747018207246) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 900803497552822404) (lf 3408249) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1369121227842846736) (lf 138546786926622) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 941365585509941392) (lf 1062965521677123622) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007157) (lf 12616958000) (lf 2007157) (lf 2007157))) (node (node (lf 44531361882121) (lf 684626314640162832) (lf 44531361882121) (lf 44531361882121)) (node (lf 94902964506261946789871642) (lf 7822230230848925761582) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 761883) (lf 16376291444) (lf 761883) (lf 761883)) (node (lf 8523833403) (lf 1153035866433257532) (lf 8523833403) (lf 8523833403))) (node (node (lf 3959676955) (lf 13422362654) (lf 3959676955) (lf 3959676955)) (node (lf 17181450428) (lf 131955220545614) (lf 17181450428) (lf 17181450428)) (node (lf 7852630117) (lf 140753864745076) (lf 7852630117) (lf 7852630117)) (lf 1157563659344281792))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 130304812884109) (lf 16912449594) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 1071972719321268238) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 104463537258516) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 11476885643) (lf 3441023) (lf 11476885643) (lf 11476885643)) (node (lf 133052988022930) (lf 116553870163998) (lf 133052988022930) (lf 133052988022930)) (node (lf 121510330671253) (lf 1071979318270083114) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 1062953972912341040) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 114358941221000) (lf 79167521800208) (lf 114358941221000) (lf 114358941221000)) (node (lf 139100905971885) (lf 9371765743541136310324) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056403) (lf 1098994320172548156) (lf 2056403) (lf 2056403)) (lf 141304224768237)) (node (node (lf 303139) (lf 13690830888) (lf 303139) (lf 303139)) (node (lf 8412670172896167502018) (lf 1004392885984198664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 9127198728) (lf 1892455) (lf 1892455)) (lf 3408153))) (node (node (node (lf 11074183301) (lf 3440987) (lf 11074183301) (lf 11074183301)) (node (lf 61026184060943) (lf 138551887888456) (lf 61026184060943) (lf 61026184060943)) (node (lf 100948774286038799349235726) (lf 1044957719029415956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452463) (lf 127554355527716) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918813498284261508) (lf 13087801408) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995733) (lf 1144052852273938462) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777875) (lf 130856849883184) (lf 1777875) (lf 1777875)) (node (lf 8523800631) (lf 7010609522600271380530) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108257235091) (lf 1135039057157390352) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576148527) (lf 1144014369366736950) (lf 34638576148527) (lf 34638576148527)) (node (lf 138553297895628) (lf 1004417079266902084) (lf 138553297895628) (lf 138553297895628)) (lf 2089087)) (node (node (lf 1368103) (lf 1409120) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1071972718918615048) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196222757368004648) (lf 7674692286165279014920) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 138552693194836) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412305) (lf 1098994318561935396) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419314385) (lf 134151559610406) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 927820697673220230) (lf 131954482987054) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680295) (lf 138546787074088) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 1099000916571226162) (lf 6510288981) (lf 6510288981)) (node (lf 1693419988264484952) (lf 127557308317776) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10268893319) (lf 138548666662936) (lf 10268893319) (lf 10268893319)) (node (lf 139650863194294) (lf 927847082797678656) (lf 139650863194294) (lf 139650863194294)) (node (lf 106994141370981130044981282) (lf 1062977069569114216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9408965512754617893054)) (node (node (lf 26940786663461) (lf 138550143057966) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 1004406080392364044) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 103363488743436) (lf 7315742763) (lf 7315742763)) (lf 3277107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 12214599734) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928551710789) (lf 1004400582968360974) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127639725) (lf 1153024868229808142) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 95661404307486) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 15570108464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3288473609) (lf 95667175669776) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124557991190806554) (lf 7084369475098456277038) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007691) (lf 950363987596787772) (lf 1007691) (lf 1007691)) (node (lf 17114816755) (lf 1153035866567475262) (lf 17114816755) (lf 17114816755))) (node (node (lf 4228112399) (lf 786462) (lf 4228112399) (lf 4228112399)) (node (lf 1663171) (lf 1135039061720793172) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 6936606350433440595976) (lf 7852564517) (lf 7852564517)) (lf 3285391))) (node (node (node (lf 2483134469) (lf 3440975) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 113262583201856) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 121509793800333) (lf 140752454795278) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503516619794991923246) (lf 9002857866071852417044) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1206973497100812292) (lf 13087408144) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538661834773) (lf 105559559241758) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 122607492284464) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 1098986069003108400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10134659219) (lf 918813493921382416) (lf 10134659219) (lf 10134659219)) (node (lf 138551150149804) (lf 1135006070466150452) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056347) (lf 1004410481794383934) (lf 2056347) (lf 2056347)) (lf 141304224719085)) (node (node (lf 1351717) (lf 1966120) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 1004400582565707784) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 97865662087176) (lf 7449927719) (lf 7449927719)) (lf 3440927))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 34637770743823) (lf 16107798604) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717255) (lf 140752454844436) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762365821102) (lf 9002857874867945439268) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 43432789811215) (lf 14228676692) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 927837185984806952) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 17181696048) (lf 1777815) (lf 1777815)) (node (lf 16712130743) (lf 104466221613116) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136316053) (lf 95667712540696) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705583) (lf 1116998268757737530) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040479) (lf 1071972722945146948) (lf 1040479) (lf 1040479)) (lf 14093884494345342271550)) (node (node (lf 88859811084653856798556166) (lf 17047060606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 140752454746120) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 639588116121894924) (lf 136904835915977) (lf 136904835915977)) (lf 3195179))) (node (node (node (lf 79791760605864921497911300) (lf 3260781) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131404458745999) (lf 16912449632) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750363153) (lf 122606686961702) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837136) (lf 846770192460939306) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1187857) (lf 13087014970) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 112156629106728) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288969) (lf 14161526846) (lf 6510288969) (lf 6510288969)) (node (lf 136905641238745) (lf 134156257230956) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 819738705199775878) (lf 83569326407704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581121) (lf 131954281021504) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1099005867393450088) (lf 1876163) (lf 1876163)) (lf 141304358969585)) (node (node (lf 57727649128487) (lf 105565196386356) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1004410478438940684) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 7674692288364302270476) (lf 16040960235) (lf 16040960235)) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 139650191573046) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 1004406080526581774) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057823917) (lf 6936714443421567451156) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5033517067) (lf 3391869) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319405306755432466) (lf 131953475354654) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1990867) (lf 14161362986) (lf 1990867) (lf 1990867)) (node (lf 139104933028083) (lf 882808885621522480) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 79724190736521) (lf 105562780467216) (lf 79724190736521) (lf 79724190736521)) (node (lf 68723570860085) (lf 1116988373153038382) (lf 68723570860085) (lf 68723570860085)) (node (lf 1810643) (lf 950373883201585212) (lf 1810643) (lf 1810643)) (node (lf 68727329366077) (lf 9003083072441500418116) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6509813785) (lf 17046683678) (lf 6509813785) (lf 6509813785)) (node (lf 97926681115941660810297348) (lf 1135043461646352504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 1152999579059339272) (lf 15638241477) (lf 15638241477)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994347) (lf 136352327729216) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 1004396185324437524) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192090799) (lf 6936723459416915230756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1207006482650996740) (lf 548904) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 64324987412501) (lf 1135020364117164062) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 122608297689136) (lf 729171) (lf 729171)) (node (lf 9298276040563618513108) (lf 1099008059235991600) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 900814493138354192) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244511) (lf 100062001053750) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 1044957721847988286) (lf 6510321741) (lf 6510321741)) (lf 139104664527037)) (node (node (lf 10773348927598900822020) (lf 11678351406) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 1004406080123928584) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (node (lf 61027123585063) (lf 13825212494) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125265038) (lf 122606552743972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363565) (lf 846767993437683750) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96216999387275) (lf 16913031292) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322458773) (lf 864791188308672552) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827015) (lf 855781791305809970) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 129754989428796) (lf 17114783927) (lf 17114783927))) (node (node (lf 954862087250813074) (lf 105563317338136) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 69823216672799) (lf 138546787385402) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 140751649931332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358953199)) (node (node (lf 127005875364007) (lf 105564793733166) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485861384) (lf 1004393985764278284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803273) (lf 1152999579327774732) (lf 136905372803273) (lf 136905372803273)) (lf 3326251))) (node (node (node (lf 84122371432583) (lf 3211631) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260750) (lf 17047617662) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132505178595529) (lf 950362886608748582) (lf 132505178595529) (lf 132505178595529)) (node (lf 7852679219) (lf 17181261866) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 16107724896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 131955623100456) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 14161674320) (lf 8120901657) (lf 8120901657)) (node (lf 1121531563521933528) (lf 7674701321951836094524) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84122774184073) (lf 9150539907251877609496) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575921) (lf 1080977173688991816) (lf 4362575921) (lf 4362575921)) (node (lf 1990891) (lf 1099008065611399276) (lf 1990891) (lf 1990891)) (lf 141304224751809)) (node (node (lf 57727112224777) (lf 116560312827956) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 1062972117002059788) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 9003056020057410568204) (lf 16040943819) (lf 16040943819)) (lf 3522871)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 130303739125901) (lf 14227767354) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344237589254090412032012) (lf 1004410478573158414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127590573) (lf 97866467393556) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 133602945163411) (lf 1135007169977434142) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 1004410480452206634) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1071960072789655600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724123619464) (lf 16107307024) (lf 79724123619464) (lf 79724123619464)) (node (lf 1423205656265465908) (lf 9371810776238875213870) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1827019) (lf 1062965523153518652) (lf 1827019) (lf 1827019)) (lf 14020088513050138345532)) (node (node (lf 4362280977) (lf 12214255656) (lf 4362280977) (lf 4362280977)) (node (lf 125908377215173) (lf 950337595827666952) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901)) (lf 3326221))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 26941189316623) (lf 116561655005256) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 14966489108) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 6936777502612443775012) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987297813) (lf 138546787385374) (lf 64324987297813) (lf 64324987297813)) (node (lf 974931) (lf 122609505796144) (lf 974931) (lf 974931)) (node (lf 9298262528114529304756) (lf 129754318340146) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 46732801122309) (lf 918813493921529872) (lf 46732801122309) (lf 46732801122309)) (node (lf 69823350956087) (lf 9371810780636921724982) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369933) (lf 1071979319612260414) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345000124)) (node (node (lf 125356406571173) (lf 12886310976) (lf 125356406571173) (lf 125356406571173)) (node (lf 15503777927) (lf 1004417075240370184) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3228003) (lf 10134610055) (lf 10134610055)) (node (lf 96218744414351) (lf 139651802185806) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 1044951123033391140) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363537) (lf 103365233573926) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113811198713999) (lf 13087014952) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098977826827436180) (lf 116553870164008) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1630359) (lf 1044957721042681906) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164312) (lf 129755123646526) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (node (lf 140200686117039) (lf 7600959383852160712768) (lf 140200686117039) (lf 140200686117039)) (node (lf 827459) (lf 1062965524495695952) (lf 827459) (lf 827459)) (lf 9445881521099734106334)) (node (node (lf 126456052433063) (lf 116559910174766) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107132035271) (lf 1004400582834143244) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117024664621465800) (lf 855760899175481356) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3309873))) (node (node (node (lf 110511187370117) (lf 3228021) (lf 110511187370117) (lf 110511187370117)) (node (lf 35737416622097) (lf 95660598951966) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724066449) (lf 1004410480183771174) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662515) (lf 9002893906963499352106) (lf 16443662515) (lf 16443662515))) (node (node (lf 3288473615) (lf 83572547584016) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399019) (lf 1116992774689718326) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885001) (lf 15839420524) (lf 16711885001) (lf 16711885001)) (node (lf 8523849851) (lf 8560172059089269456956) (lf 8523849851) (lf 8523849851))) (node (node (lf 118757524684948) (lf 12080021534) (lf 118757524684948) (lf 118757524684948)) (node (lf 140750441922748) (lf 1080977173957427276) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1099009165928333422) (lf 1876069) (lf 1876069)) (lf 9482770506747171700928)) (node (node (lf 10994736881380318601250) (lf 138550545711156) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5302231115) (lf 140751649472524) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 9529851918) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (node (lf 129204227498123) (lf 112162400469046) (lf 129204227498123) (lf 129204227498123)) (node (lf 13893197963) (lf 1004393985898496014) (lf 13893197963) (lf 13893197963)) (node (lf 1639378441399468108) (lf 114358739402766) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 900803498022609030) (lf 3424633) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369129474381430800) (lf 139646432772126) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1080978823360118928) (lf 1062972118746890278) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 68727597867093) (lf 12751192112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3288473613) (lf 9663922192) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665770) (lf 9150395804158429397038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 680011) (lf 16376389748) (lf 680011) (lf 680011)) (node (lf 17114833147) (lf 8781695117560772362300) (lf 17114833147) (lf 17114833147))) (node (node (lf 10403070090) (lf 13690830878) (lf 10403070090) (lf 10403070090)) (node (lf 565315) (lf 1117009263874277460) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 5239505895649074839560) (lf 7315693637) (lf 7315693637)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 17046683706) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 1071979316391034894) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3473791) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 6442926110) (lf 133053122240658) (lf 133053122240658)) (node (lf 134705007206549) (lf 1099000916034355242) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 1071961172301299760) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 94567663910928) (lf 3422724115) (lf 3422724115)) (node (lf 105565801316524) (lf 864790090944610356) (lf 105565801316524) (lf 105565801316524)) (node (lf 1728667) (lf 140751649865788) (lf 1728667) (lf 1728667)) (lf 141304224768189)) (node (node (lf 319523) (lf 13825065000) (lf 319523) (lf 319523)) (node (lf 7822338331541218279556) (lf 1004393985495842824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449944167) (lf 846751500763267080) (lf 7449944167) (lf 7449944167)) (lf 3424537))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 34637770743847) (lf 139651399532616) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929465358) (lf 1062965520469164052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 134151425392676) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 918828891447050372) (lf 13423370312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460787) (lf 819750793317302312) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 134154579509296) (lf 1827033) (lf 1827033)) (node (lf 16712130803) (lf 9002857882564526833714) (lf 16712130803) (lf 16712130803))) (node (node (lf 117110136283283) (lf 10200793112) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576148511) (lf 9372080996614564446262) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826911) (lf 1044957722250641476) (lf 1826911) (lf 1826911)) (lf 14093884496544902529118)) (node (node (lf 30239724216359) (lf 1966252) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 1071979315988381704) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 8560136001704948105224) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 139652204838996) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395977) (lf 1099000915631702052) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445818464107210014928) (lf 17181229094) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 927837190414786698) (lf 107214464090164) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 11437260579116744491030) (lf 105559559241768) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973385289) (lf 12617146428) (lf 5973385289) (lf 5973385289)) (node (lf 1693419988130267224) (lf 17181573200) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12282175639) (lf 139648178307096) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194286) (lf 1080977173152120896) (lf 139650863194286) (lf 139650863194286)) (node (lf 1892581) (lf 1062977070374420584) (lf 1892581) (lf 1892581)) (lf 141304359002361)) (node (node (lf 22542605918217) (lf 139649654702126) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 950363984375562252) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960491) (lf 104463000387596) (lf 7449960491) (lf 7449960491)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 128654404575370) (lf 16107618358) (lf 128654404575370) (lf 128654404575370)) (node (lf 59928820162629) (lf 14161133582) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 9003056021156922195982) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 92484965266054652776169490) (lf 864786790262095902) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 696403) (lf 140751649685542) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 15972810800) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957257) (lf 98965710602256) (lf 5435957257) (lf 5435957257)) (node (lf 1548349) (lf 9371765740242601426990) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 1004407183125233724) (lf 1007643) (lf 1007643)) (node (lf 17114816747) (lf 9003056047545201262654) (lf 17114816747) (lf 17114816747))) (node (node (lf 86441664369572064459407374) (lf 1966110) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 138554572243040) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 1152998479547695112) (lf 6778560549) (lf 6778560549)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 116561118134336) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 950349691261059092) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584176538449985582) (lf 1153024868632461332) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9887797105876965343236) (lf 13087473688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 64325524299827) (lf 1144019866924613662) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 1728560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 140750642249776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10403094675) (lf 927820693310341136) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1117024661063794740) (lf 1564735) (lf 1564735)) (node (lf 9224371956932425629850) (lf 950373883335802942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719037)) (node (node (lf 10773132748219717271556) (lf 16643981352) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1630279) (lf 9127485448) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 103363220307976) (lf 16040927463) (lf 16040927463)) (lf 3473695))) (node (node (node (lf 1006706695) (lf 3440993) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585067) (lf 136353133035596) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125297862) (lf 950350791846445092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762097385646) (lf 1153024869706203172) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 43433863553039) (lf 1597536) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915996881045) (lf 131953072652328) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 14161428530) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 107764756545596) (lf 17114783987) (lf 17114783987))) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 69823216705567) (lf 1135012667535654970) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 1071979320014913604) (lf 778271) (lf 778271)) (lf 115457101795695841518534718)) (node (node (lf 88859811120682653817520134) (lf 98967723868206) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 1004380791624548364) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136905372803301) (lf 78074720927756) (lf 136905372803301) (lf 136905372803301)) (lf 3244331))) (node (node (node (lf 79791760605869319544422404) (lf 3309933) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 855780147877691534) (lf 17046683744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858317001) (lf 950357389050527782) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153054011731804368) (lf 855777391849898026) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9346855575561) (lf 16107724858) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642841255) (lf 1135019264605519912) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120967257) (lf 14966833214) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812360920) (lf 17181802604) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253401) (lf 83569326637080) (lf 1253401) (lf 1253401)) (node (lf 35738356260913) (lf 1144019866924875840) (lf 35738356260913) (lf 35738356260913)) (node (lf 1925351) (lf 140753059340392) (lf 1925351) (lf 1925351)) (lf 141304358969537)) (node (node (lf 57727112241161) (lf 109963242962996) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 1004417075508805644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 1153024868095590412) (lf 16846266603) (lf 16846266603)) (lf 3408183)))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 12885426234) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 950363984509779982) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091597) (lf 9002749779680795328532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 100059450884126) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728659) (lf 14966669354) (lf 1728659) (lf 1728659)) (node (lf 136905641320661) (lf 936852081955274800) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697059469) (lf 109960827043856) (lf 114908697059469) (lf 114908697059469)) (node (lf 68723839311925) (lf 1144009971319914542) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810635) (lf 1004417078730031164) (lf 1810635) (lf 1810635)) (lf 14020088513050675347548)) (node (node (lf 4362330129) (lf 1409064) (lf 4362330129) (lf 4362330129)) (node (lf 97926681115943859833552900) (lf 9372081032898448162936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 81372987424776) (lf 15638241445) (lf 15638241445)) (lf 3178765))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (node (lf 26941189349391) (lf 138551351017536) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 116008409235476) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735783) (lf 11006246948) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95117487743115) (lf 1597480) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538661720085) (lf 1135023662652096542) (lf 33538661720085) (lf 33538661720085)) (node (lf 729159) (lf 116011630624816) (lf 729159) (lf 729159)) (node (lf 9298276040563618513076) (lf 1099009158747635760) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 918828891647868944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 1135007169977466934) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 1062965523287736382) (lf 8389402717) (lf 8389402717)) (lf 139104664395965)) (node (node (lf 99517413499013) (lf 12081004596) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 950363984107126792) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 127552476479496) (lf 16577847527) (lf 16577847527)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 16107814990) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092016033906830) (lf 14161313828) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 855775192826642470) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113809185431691) (lf 17047249022) (lf 113809185431691) (lf 113809185431691)) (node (lf 846776247694688404) (lf 100062001020968) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2023647) (lf 950367285460631602) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 134153036005436) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216607263) (lf 139646433230906) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 140752455237700) (lf 843877) (lf 843877)) (lf 141304358887615)) (node (node (lf 127005338427527) (lf 109962840309806) (lf 127005338427527) (lf 127005338427527)) (node (lf 114912455614661) (lf 1004396184787566604) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621465828) (lf 9002776796880513089548) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178801))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 138555109113976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858284177) (lf 1004406082137194534) (lf 114912858284177) (lf 114912858284177)) (node (lf 7986896947) (lf 8781496949281563050026) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973577) (lf 136352529055840) (lf 1140973577) (lf 1140973577)) (node (lf 1107989974220161174) (lf 138546787385384) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 14966980688) (lf 14564368585) (lf 14564368585)) (node (lf 1153058410315186392) (lf 8560145037491505184828) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 119307280490633) (lf 327710) (lf 119307280490633) (lf 119307280490633)) (node (lf 1441187619047702576) (lf 131954817892424) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 1099008066416705644) (lf 1925315) (lf 1925315)) (lf 141304224686273)) (node (node (lf 57727649128457) (lf 12080382004) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 1071979316256817164) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943787) (lf 6936714440123032567822) (lf 16040943787) (lf 16040943787)) (lf 3359035)))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 786490) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1004417075643023374) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307497500845) (lf 6936777493816350752788) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 100067639189650) (lf 105557411708958) (lf 100067639189650) (lf 100067639189650)) (node (lf 102762974726248130400632900) (lf 1004417077522071594) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 140750105313328) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936828446616682632) (lf 136349106503696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 106115557138605) (lf 9298113871936450363438) (lf 106115557138605) (lf 106115557138605)) (node (lf 2056415) (lf 1062972120223285308) (lf 2056415) (lf 2056415)) (lf 114852565098911132447113276)) (node (node (lf 6509764625) (lf 475176) (lf 6509764625) (lf 6509764625)) (node (lf 117111478853765) (lf 1004380791356112904) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547845) (lf 747672308155727880) (lf 16443547845) (lf 16443547845)) (lf 3162383))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (node (lf 61026184060967) (lf 13422559304) (lf 61026184060967) (lf 61026184060967)) (node (lf 43435743043599) (lf 950362885400789012) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203907735727) (lf 9002812838871671652388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 112709673787525) (lf 1597498) (lf 112709673787525) (lf 112709673787525)) (node (lf 11363716799950764785684) (lf 139646433230878) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974919) (lf 127558314950704) (lf 974919) (lf 974919)) (node (lf 9298276040562678857908) (lf 130853829984306) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10182836929063844724740) (lf 79171280125968) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738356146207) (lf 131953609932854) (lf 35738356146207) (lf 35738356146207)) (node (lf 14832804045) (lf 1098994320306765886) (lf 14832804045) (lf 14832804045)) (lf 9445872513899808129212)) (node (node (lf 125355869642884) (lf 13423181896) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 1044957718224109576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 17180983304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 131403384971431) (lf 14227865684) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523155985) (lf 1044957720103157796) (lf 44535523155985) (lf 44535523155985)) (node (lf 141303419347177) (lf 104464745218086) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 113811198697611) (lf 16107724840) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857884217955877012) (lf 6442926120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023575) (lf 1062965522482430002) (lf 2023575) (lf 2023575)) (node (lf 1693419988264583272) (lf 134153170223166) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3691192343) (lf 10201333784) (lf 3691192343) (lf 3691192343)) (node (lf 140200551833775) (lf 900825485033406528) (lf 140200551833775) (lf 140200551833775)) (node (lf 876647) (lf 1071979320820219984) (lf 876647) (lf 876647)) (lf 9445881521099733975230)) (node (node (lf 126455515504774) (lf 11677728814) (lf 126455515504774) (lf 126455515504774)) (node (lf 128106595147913) (lf 14161117196) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621449416) (lf 936825693676109836) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162419))) (node (node (node (lf 110511187435657) (lf 3277173) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416572945) (lf 100059182333982) (lf 35737416572945) (lf 35737416572945)) (node (lf 132505178579089) (lf 1004417077253636134) (lf 132505178579089) (lf 132505178579089)) (node (lf 16846348531) (lf 9003083058147849257002) (lf 16846348531) (lf 16846348531))) (node (node (lf 44533509398543) (lf 684626310210977808) (lf 44533509398543) (lf 44533509398543)) (node (lf 33539064487979) (lf 918844286689706056) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 15839518828) (lf 14564270233) (lf 14564270233)) (node (lf 8389615675) (lf 8781532987974186729532) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 12214255646) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140750441922748) (lf 9298113888429124780108) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315726437) (lf 140753461993582) (lf 7315726437) (lf 7315726437)) (lf 1157564759124410560)) (node (node (lf 10994736874783047434250) (lf 139650057355316) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13893214411) (lf 140752454778892) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 846754799298150414) (lf 1941613) (lf 1941613)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3309885) (lf 90119) (lf 90119)) (node (lf 95669055742090) (lf 113261912113206) (lf 95669055742090) (lf 95669055742090)) (node (lf 8634004080183119200394) (lf 1004396184921784334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104396091627) (lf 7674692289463813898254) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900803498022609028) (lf 3449251) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1369129474381381648) (lf 100067101294622) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1080978823360086160) (lf 1071979318001647654) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 68727597867061) (lf 13153894448) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5435957261) (lf 9664004112) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 9297969756748374245422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007699) (lf 2097363) (lf 1007699) (lf 1007699)) (node (lf 16980599027) (lf 1153049060572987452) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080595983) (lf 13825064990) (lf 2080595983) (lf 2080595983)) (node (lf 1614019) (lf 1135023662652194900) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 630578717843881992) (lf 7315693605) (lf 7315693605)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3359055) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763674276) (lf 109964048269376) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323533) (lf 1099000914155307022) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 134150351650836) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 138546787074078) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 140752455024682) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 1098982770468175920) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3422740499) (lf 79168729759760) (lf 3422740499) (lf 3422740499)) (node (lf 138551351550132) (lf 954862083492184116) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056395) (lf 140752455172156) (lf 2056395) (lf 2056395)) (lf 139105067245805)) (node (node (lf 352291) (lf 14227767336) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 1004396184519131144) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 936823494652854280) (lf 7047274535) (lf 7047274535)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 25841409253391) (lf 116561923440716) (lf 25841409253391) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 1062972117538930708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 17181212708) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 95661404307496) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 134155384815664) (lf 1777863) (lf 1777863)) (node (lf 17114800375) (lf 1153024870645727282) (lf 17114800375) (lf 17114800375))) (node (node (lf 99516071190661) (lf 10200875032) (lf 99516071190661) (lf 99516071190661)) (node (lf 69823216705591) (lf 954868679756480570) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 1062965523690389572) (lf 794719) (lf 794719)) (lf 14093884496544902398014)) (node (node (lf 88858040197222780681601030) (lf 16644407416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1098994316682887176) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 8781496930589865377800) (lf 136905372803303) (lf 136905372803303)) (lf 3326247))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (node (lf 131404458746023) (lf 1966176) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388905489) (lf 140752454975524) (lf 44535388905489) (lf 44535388905489)) (node (lf 1153054011731837160) (lf 8781496947082539794470) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 927837190414786694) (lf 131954483036212) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11437512784544503578662) (lf 131954280759336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901717) (lf 14161510460) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 134155988795496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 83566776270872) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656622) (lf 954868680561950784) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925349) (lf 1071984269629177960) (lf 1925349) (lf 1925349)) (lf 141304359002353)) (node (node (lf 57727112241189) (lf 100067638165556) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1004407179904008204) (lf 128106595131529) (lf 128106595131529)) (node (lf 8255266859) (lf 114358605185036) (lf 8255266859) (lf 8255266859)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 128654538793098) (lf 136351656640566) (lf 128654538793098) (lf 128654538793098)) (node (lf 44535388872717) (lf 14966439950) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091621) (lf 6567779561946705330196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 92487031319406406334308386) (lf 95663954444318) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 140752454991910) (lf 1745107) (lf 1745107)) (node (lf 112434676557187077582389300) (lf 16375513136) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44533509398537) (lf 100065222246416) (lf 44533509398537) (lf 44533509398537)) (node (lf 35738222026805) (lf 864786790262194222) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608356753915930) (lf 950367286131720252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144052860663513322) (lf 9003083069142965534782) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 2080579601) (lf 16643981342) (lf 2080579601) (lf 2080579601)) (node (lf 46734412161093) (lf 1135043453861691488) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 639585917098639368) (lf 15906709733) (lf 15906709733)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3539279) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 12885688384) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1004392886789505044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 747687701318516772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1207006482650996746) (lf 107212584501272) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 29140480991253) (lf 131954817695774) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 1826864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 1098992666072973360) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013707411) (lf 79171279978512) (lf 12013707411) (lf 12013707411)) (node (lf 35738356244535) (lf 1135039059573309492) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810525) (lf 1004417078864248894) (lf 1810525) (lf 1810525)) (lf 141304224653501)) (node (node (lf 10773348927599102173218) (lf 16912449576) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302198343) (lf 14161084424) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 104462731952136) (lf 16577798375) (lf 16577798375)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3473761) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810447) (lf 138552156323916) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 6936741474914936373286) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 43433863667727) (lf 1966275) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702859460773) (lf 1144009971319816232) (lf 134702859460773) (lf 134702859460773)) (node (lf 2023635) (lf 14966734898) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 114361826410556) (lf 16577880247) (lf 16577880247))) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307647519) (lf 1144019866924613690) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 1098994320709419076) (lf 1827023) (lf 1827023)) (lf 141304358985967)) (node (node (lf 88859811120685952352403462) (lf 100067235512366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99135164195684672269221896) (lf 950340894631034892) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 6936615359831718608908) (lf 132506789388489) (lf 132506789388489)) (lf 3260715))) (node (node (node (lf 79791760605869320014209030) (lf 3342701) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1071961176664260774) (lf 16644964472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595533) (lf 14161330214) (lf 132505178595533) (lf 132505178595533)) (node (lf 1153054011597586640) (lf 1098971775351783466) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1140973581) (lf 954875284275494988) (lf 1140973581) (lf 1140973581)) (node (lf 105015642742935) (lf 113256140750888) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 14161576004) (lf 6510288921) (lf 6510288921)) (node (lf 1153058410315284712) (lf 17181868148) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1677893641) (lf 864774697781821464) (lf 1677893641) (lf 1677893641)) (node (lf 4362592317) (lf 1080976074177347656) (lf 4362592317) (lf 4362592317)) (node (lf 1990887) (lf 140753059438696) (lf 1990887) (lf 1990887)) (lf 141304358904001)) (node (node (lf 26940786647049) (lf 112162266251316) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 1044957718492545036) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 9002893890470824935436) (lf 15906726059) (lf 15906726059)) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 13422362682) (lf 103915460059277) (lf 103915460059277)) (node (lf 59929625468941) (lf 1004407180038225934) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091565) (lf 91269397528596) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 864791188308672542) (lf 133602945179827) (lf 133602945179827)) (node (lf 1744981) (lf 1004406082405629994) (lf 1744981) (lf 1744981)) (node (lf 136905641320629) (lf 1044938474622779440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 1423172670715281460) (lf 7379562416274619760686) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 2056413) (lf 1044951124644003900) (lf 2056413) (lf 2056413)) (lf 14020088513050675347516)) (node (node (lf 6509813777) (lf 11677319208) (lf 6509813777) (lf 6509813777)) (node (lf 117111747322053) (lf 1728607) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 6125057697579801018376) (lf 16443613413) (lf 16443613413)) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 61026184060971) (lf 139650862661696) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 122605479002132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192058063) (lf 846766893926055972) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112709673787531) (lf 13087653934) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524299813) (lf 16106913822) (lf 64325524299813) (lf 64325524299813)) (node (lf 974937) (lf 122608700391472) (lf 974937) (lf 974937)) (node (lf 9298276040563618382004) (lf 103366038880306) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1220629) (lf 819734300911386640) (lf 1220629) (lf 1220629)) (node (lf 35738356211759) (lf 1144014369366425654) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 1062972120357503038) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131228)) (node (node (lf 125906229502117) (lf 12215222326) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 1004407179635572744) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3162467) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585039) (lf 136353267253326) (lf 61027123585039) (lf 61027123585039)) (node (lf 1712209) (lf 14966620196) (lf 1712209) (lf 1712209)) (node (lf 141303419363561) (lf 140748628820006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 96216999387271) (lf 109964249595934) (lf 96216999387271) (lf 96216999387271)) (node (lf 1098981675319574692) (lf 1144014369366392872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826967) (lf 1004410480989077554) (lf 1826967) (lf 1826967)) (node (lf 9372063017957968363702) (lf 17181409340) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 954862087049461892) (lf 112160387203096) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115691372719) (lf 138554572243002) (lf 106115691372719) (lf 106115691372719)) (node (lf 876645) (lf 1044951125986181200) (lf 876645) (lf 876645)) (lf 140204578824383)) (node (node (lf 127005875298439) (lf 112161863598126) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147973) (lf 116007872364556) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 9395634188) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3211569))) (node (node (node (lf 110511187370119) (lf 3342703) (lf 110511187370119) (lf 110511187370119)) (node (lf 35737416622121) (lf 139654620758136) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595473) (lf 1004407181648838694) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577896691) (lf 1153024870108856362) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175854089) (lf 138551552344160) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107986125593821334) (lf 138554572242984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 15570985064) (lf 16711885013) (lf 16711885013)) (node (lf 1153058410180968664) (lf 8707718990081450033212) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 84122707067016) (lf 1409054) (lf 84122707067016) (lf 84122707067016)) (node (lf 141300197744829) (lf 1117024662405972040) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990851) (lf 140753327775852) (lf 1990851) (lf 1990851)) (lf 141303956250817)) (node (node (lf 1400875) (lf 16107601972) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 1098994316951322636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846250155) (lf 6936723447322287325198) (lf 16846250155) (lf 16846250155)) (lf 3391803)))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 1966138) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1044957718626762766) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 9002812830075578630164) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 133053122248883) (lf 109955995090974) (lf 133053122248883) (lf 133053122248883)) (node (lf 102762089264516544363790356) (lf 1044957720505810986) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028069) (lf 882809985133166640) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114358941237388) (lf 138548129792016) (lf 114358941237388) (lf 114358941237388)) (node (lf 139101174472885) (lf 1144009971320225838) (lf 139101174472885) (lf 139101174472885)) (node (lf 1826971) (lf 1071972722408276028) (lf 1826971) (lf 1826971)) (lf 14020088509751603462204)) (node (node (lf 6510092313) (lf 12885426216) (lf 6510092313) (lf 6510092313)) (node (lf 125908377247941) (lf 950340894362599432) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 34637904994319) (lf 16107765832) (lf 34637904994319) (lf 34637904994319)) (node (lf 61028197556239) (lf 950363984912433172) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507191861423) (lf 103365099356196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 112711552868493) (lf 12885426211) (lf 112711552868493) (lf 112711552868493)) (node (lf 11363716799950764670996) (lf 138554572242974) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 974871) (lf 129756532932656) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 134152364916786) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981059645284720644) (lf 1143993478645497872) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 69823350956079) (lf 1116992771199860790) (lf 69823350956079) (lf 69823350956079)) (node (lf 16980353237) (lf 140752455188542) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 125356406513796) (lf 13691617356) (lf 125356406513796) (lf 125356406513796)) (node (lf 1646665) (lf 1062965519663857672) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7010609499510527197192) (lf 1908841) (lf 1908841)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 105015105904783) (lf 16107864148) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412361) (lf 1062965521542905892) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856721) (lf 114360350015526) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113811198697607) (lf 139651063988264) (lf 113811198697607) (lf 113811198697607)) (node (lf 1098981675319459988) (lf 16106602536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002143725928598) (lf 1062972119552196658) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1693419988264583256) (lf 17181425726) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3691241495) (lf 16107372568) (lf 3691241495) (lf 3691241495)) (node (lf 105565935550638) (lf 1080973874617188416) (lf 105565935550638) (lf 105565935550638)) (node (lf 942187) (lf 140751650029648) (lf 942187) (lf 942187)) (lf 9445881521099197104318)) (node (node (lf 126456052375686) (lf 16107552814) (lf 126456052375686) (lf 126456052375686)) (node (lf 128107132035269) (lf 14966423564) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 1098955282677366796) (lf 1925227) (lf 1925227)) (lf 3195187))) (node (node (node (lf 684626317392527492) (lf 3252619) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11215908654132681310224) (lf 113254932480030) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 132505178546321) (lf 1044951123167608870) (lf 132505178546321) (lf 132505178546321)) (node (lf 16846315699) (lf 11945787440) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 684626312090026000) (lf 1140957193) (lf 1140957193)) (node (lf 67624059232299) (lf 954875282731991116) (lf 67624059232299) (lf 67624059232299)) (node (lf 16711884953) (lf 15973638254) (lf 16711884953) (lf 16711884953)) (node (lf 8523833459) (lf 1153029269363392572) (lf 8523833459) (lf 8523833459))) (node (node (lf 118757524684936) (lf 475166) (lf 118757524684936) (lf 118757524684936)) (node (lf 140750441922748) (lf 131955086327884) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258181) (lf 140753462091886) (lf 7047258181) (lf 7047258181)) (lf 1157564759124345024)) (node (node (lf 10994736881380117200906) (lf 12214288438) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772262603) (lf 950340894765252622) (lf 15772262603) (lf 15772262603)) (node (lf 1639378441399517284) (lf 855761998687109134) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178813))))))
set_option maxRecDepth 524288 in
private def p26697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10401e908b87de422626d8178906f214c41b4827913e209a843c35120e942162a89084a04b123c81244a9891e12a27ebc48f1fad42163b3863d0ebd420e2a086150e6d420636485c70dd941fe2a08736a0fb15443b286c70eb940963509024a0f71dc433550798ae2008283bc277038a395281ac48f0a7e40d283ac1c505d541ce23983e2a0e318542a0873ea0df123c81a48938dbe0bce1798892a0db0c54741506ba0aa1b7a0a6c14d028a0082834c1430041419e34c857885e7225444142f185e2137417950658dfa1a1c831c3130e310df63b7837ca0c340b436d503b8da640ea82fc16520bb13e40bd503b8aa21da481d505b891a1a14250505989f2405282bc07d1e6541567978882a0a701e40398020a0a31dd41c1504f8d161b7a826c6bf1fe1412e1749049860e1fb4823c8950fed411637d8ff88fd7227c3f54f939f261faa821cfff110120e644f88390981410636686d10af112b627c84ac9023204c4084879914a20b643c882ca07f185481ec47d086940ee382875ca0731b0478e5037863e0e0a81ac14b095940ce04b8020a0631c1c39d502f88ee114a816c4bd07a140ae36586f0a05317342bc86070e121cda813c5950375409629f84aca047050401047b190261ec2810c2e90fdf221c3f747a5910e1e9280fc6c90d8a15e27f0cfe1113921ee43f887aa03b18ec226501b8e1a1c2c2bc501989261c2c3404f55891e3d5280bc24f1d354056247853d0959404e24784ac89530e5c2545011891e12a2428c85310a1021e097829c810b021400680869fd717347f5500f8c82190c2bc500d8d2e1a9c2bc500b8dfa0c4438c50098c5e18d42bc500789fe05ea802c4ff1fd11fce40987f2a00713ec2e986f490673fbc419500190923ffe44f889c9ffb150430a873c9ff7152c361833b0e8d3fe62a586c306a61d1a7fbc6c306763fc27fac895112520d641a8719110e225a15ec28b05793fce44388349fe3152c37d8fdd0e8e224c7f7c89511411e8e41988950f453fb62d6875a9e5b3cb44494feb8d8e15442e385790e1a18bc3ad4fe982ca05ea7f3c48f0d4a17cc2bc4fe58d261a7c2bc47af90a61eba7f1c85110a6222a7f0c89f10153f7e0b286d305e93f7637d87189fb71b1c3548fd989ee1bc20d8c03303613f5e29e8397095516ee2dd85b909bd3f562b68fd380ae07727e8c4db07dd3f3e2c785d487af164c1eb85d89f9b1ed444787d705053f2e2db81da9f9301740ec4fc78bde026410d820c8c471ccc2cb86229f8b13fc0be4fc389ba05f23e5c5e5049e023c0fe47bf80a2091c0d187bf039615542ae81af1f7a3efa3dfc1a30f7e1f04446888f0f661f2c0d785571f7d201643a88049f8304bc1658f469f7f023c12381fc9f7b1f7c3d94819908e20627ddcf710f653ee61d983f49f6f25ec4a68fb5832627d27d9c42b0a593ec62d785789f5f0ed40104fad870a126c1c947b78346023c0fc87cd10fe1edc0d94fa1846a023c7d04fab8ada15cc0f0801705493c6e2f28f1a9f53005400d81e10ade0a927d3c1a30b160adc0d74fa58bc217fa7d1c08b01e202aa7d0c1a303f13e7e27a84de9f3b16442eb4f9b808a129c0ab4f37808a3cda7ccc67b053d1bde3aa877c8ddf1bbc26486f69f2f069c17d836d1eb921be2c2886e9f2b15cc1514f93913e22027c8c7cd0f121e9a7c7c10504fd3e362fa82089eeb160c3898f7487570e1c21683aa9f170e142c4849b07291f7644687dc9f13149c21a48578fc221fc3e647418bc216942ff856310ca223442b47398e72145c3a047c980523e1a3c2c7c90f0a1e547c3c10501553e161c383aa9f07018c26f4f818b5a175a43ec87510f91e2e435878b100a0c6a7bfc40901853dd62ff82811eea219a7bec5ef1ef706f4007820c9ef300fc10e81b890df178c0d3808d082a21ba7bbc05d03b93dd644787d69ee7027c3264f4583b2076c00a856d041d21be7a281fc8f1f1e3c4374f71911a1efa7b7c0470b4206fa3e1c5ad0dd217523c4c7890f8521762b1878f10b93db62cf81c09ed7178c0fd4f6986e60a027b3c2811ecb1efc44687d49ec71cb437486b49ec31f047afc88f0f951f8e3c587e29ebb023418b81f90fbe1ffa7adc7df0f293d661c380470b420e9a7abc387008e16841d44f5589ee12ba3efc88d0f9110e63e0888f0fbd10ce21c851508653d4e4368799908e1e627a8c797102f21fc40b4f4f808e16840de4f4d90d23d2e43f87b69e93161c01781b29e8f19ec151485b8f12216c2b14f458c021f2444688649e8716942e147a7834e014412381ca81cf227c3d340e581ca00540734f418cf60b2435c4f3f809e169c0e54f3d814a14b279dc09f1e7317bc1074f278b6e17ac3274821910a221c40745dd90f220822edc5dd0aca176a1f1c54f1e4d0f5e1f183d709bd32de2fa864897cb32dc65a84de87ef2f945f384de87e30fdc26383f09e6f0e1c253859d075517ce2f985f10a593cd627e817c9e6713f40bf4f3190963cbe44a88329e5b22544254f2b87f6106a794c14b02f911b62a783b107fa11b42274f278762114a792c3fd085d19362fa820e8c9719342b6864a9e471b4c1b2418189fe05fa0bbc181099605da790c5e30bfd3c7e305861b0af13c7614582e8813713cc36f4097812e026c2964f1b834e093417d81fa9e3304bc1504f17834606c278ac03d0185) (q (ReplayFast.packedGroup 6 0x45f634390d38df6434c3a3517b8dbe45e67f185529153023c11a81f88fe71fcc454483789ce1a1429c91088fd320dc3f45177868e40e215ec313057945d68218fee9127224c83250218d86408445151739ebe1f5a8b8c3b108e60fd28b7c63d0ec145b630a8f24a2d718f43af51698d96457a44ec89d109105662a08615085d054e0ac801102a5459e34286dea20b163c39c4447a20a111a8b2c70306961d1a8b1c67b0d712bf6234846b15f945861c5852ca2bf1ddc801515d8c7611328adc68d20c545661c78ef88d4f1b2c3b6909706b21bd43ae87610d4e16b480d51578b5a16442bc5155a0361d6a8a9c6bf0dbd45462cb914f8bd615e284bc76d212d418e37e9062a29b0d6480d875ca297205c1c8514983de3a4240dc81b0f79451e80990110e6e05248a2c599074d450e1de84dea283224438a513f893a415436d513d8dfa20f289dc787111544e60af90450d86130445151378ade1ad289ac59d07451ff618387fd113544ce33c86b4a263058c040512f80ca05fa896c3b1089944ae0b2817ea25301f40bb50cd8c1e4332893c3fb10793f0e2648fc2a24b01041d251238a5210d2890c3af1f4943ae29884e308ca0e3c875511f81b2008288ec3a90b3210d2814c7712051446e2e0909e9e4b11bc79250618b82418288cc76b222f1b1c37a51158eca1c14889c6c70eb542262639088a1cb1b0c87251118b423e12887c4dd02fd213e416884ea21b1b1414f510b871a127a320c6430c823f9220dc38d0835442683584a0a1e711cc87951078a7204e434684a0a20b20b43d65103a15a14b2880c03b006a10ca87fc6cf052e1a0287ec57921f7100c318844c87870f0c36d50c982ce432287cd0410eb543de38190f58d7e1d1a879c3b1089d43c61d78442a1df00ec1d24f4982d23d22798cf31093943b643c8440a05f14c4345902ea1d7127c79790e99096154a873c6bf21cb1bec3a350e380ca0f3a870c4c111461d32864c295026943162ce83a68e3b1a0c2fe871c8d7b415424e46b78d7a15a435b50b987f6110a85ac5811e2d421e2988685205f154c79884a0a03b1b4c3ae4feb8b260e9a7f3c68501353efe02385a103811a6634c875a9f4b0fec220400b80161e5a7cbc6cb0de53dae01b803b09553d760b4805980b2137a1cfc39f20213d260b380209e7f1a547f3489f89f2431234bc4ff0d2d225629a90b48f6f08d43db488f834e3d72446c4fd2171221e3619086910b1dac7f5487f84663e5a43bc2b9219121d6239901c90e3153c81741b18b1a06c2433c57d1f49218e0d28fbe90b307b479f4853834e3daa409c1a31e91071e0d281c6852306a4148428f83520a3a149c1a905250a360d4828c839706940e541cf834a073a0e4c1a5039107f60d381fc83f3069c0fc41ff834e07fa0fdc1a703f50e461c2839087270e141c94395870a0e520d7c1a3035d06ce0d181b28887152422144a1891a128224ec48d0939154e2a385528e8f152c3a3418d8a9a06323a4c54b0e911d162a587448e9b152c3a644478a92111a220c549088111162a48444835b068c0d647fd90261ff241fc853107d1e1e4298786801721fc005479f90fe1e7a2b1c88f0ac5200644788008f6b223c3da4847911e219a260c8870981211644388848fcf221c3f3483b912a20ea412c895104920f644f883c8feb227c3fa4809901221da421c80910c5206e404881a8f27211c3c947a190ea1e82420c88d10e11e76446879c8ac721642b1450f9086143a41fc8450a1d20f641f850e9077210428744c1907613023c3c83d0981002e3c3800a839b06940e64f638b223d8a254c4f50a7a12a23a5c54b0e95026e360809a9fdb15447f650a389fe428a842c70521093e2e0188f8a8f97069c3e54f418b3e3d021d1c38707450ea61c383a88d03124c3404135892a04d2258c48f096112ae24784aa895f123c25744078716101a1d2c38707490e9e1c383a6889f153c22743bd87120ef2228c54f08a111362a7844c88a7153c22944558a9e11523b1c5510ec51d6e2a8875a8ebf15443af50df82ca06023aec5510eb91d862a88760a0fb1c1483e503b86b240ea80cc6cd203142060b08178a0531bc437790810d8a40a286ec4fb0ba61bca86dc3b309bd43661c783cea1af0ec423a83f4a1ab0ff421a50d3a0861b7a868c5350df61afc85a50cf82ba0baa7f6c6d11fd91a663558699201143363039040a19713740bd50c9857638fa863d0470f5143160bd817f0286414a861c49b198943062ca85d6a17f05940be46978d8e1bc437a86971fd542f61f883ef0b2216c42ea50bb80fa0fba85cc47f00fa05e426d83f4a16b13b485a50b78d821b7a85ac8930e3142ce44186daa163052c82f50af88be4272410c82106e93f867f08374a15b1c243838578903f221c40f50ab8c1e181c2bc50a98d361ab480450a78dc6220444ec89f0a9622743a347e190fe1f82852c6a30de13fbe381854b068e1b0c3a347f79fde1fda851c6cb0de942862a8863b0eb61d7c26c86d306be036c817509f8d821b8a81ac4f920692076413881c817b02f4010449f891a127a84ec3af07a1409627b9024a1371bd42d884dea1331d9484bc6c70de142563f782ea8f1b002c423878ca06b1abc81a50938b1e15e2256c48f0a7e12b2848c07d211f11fc090501d87624072846c4fd00fa048c0908095018a) (ReplayFast.packedGroup 6 0x129c8704d499a9235925f1ccaf15d625c41538be3044a488c7b487d91e962fae0d68beb035d488e117823d04862f4c7538bcc97d7162c5fc858117de16345f58027005e2e649118bd0a46b014412a921aa46715441b25231a462330c133826b18d61efc6045231845e17943e581fd1812001c132922fa43631aa916c057004148ae0c989dca4532f4c5e68051038d489e1a28b14a44b08bc0e481c70b560144661826318112b1e2a88ac7159e0d3453d4d499782311c6ba8d492447129c8fe52219e9606ba90ec5ad0a9e15442f586510c8d486e2d581caa30b15448c251ef8c1a15e27bac6170f0136663bc87110635338e2a785510bea16dc3274aef8a9e15442fa85ad0c9d2bae4b88c569263153c577845d15d524ae495861912612b2e35491ee8197153c53d80cb15952fce16482f4925f210c3e3492d80a6038a495c54f125e24b422d892a92e331244b8851d09ae14442628f75061a05ec1698ce317aa2fe410a8bf30e7e36627bac4d7098a3dd40bd497189ae13144b88d7b1eeb0b345f18ce389ae13144d48975116a064c0cb8947120e05fc0a080b520a525c64ce82fd12e217946578373046e3e2c16982c719c63dd490d4f8b89ae13146bdc17b189326a4613c9750326251a4b8ccaf12e226a4605c19712e925c61b98287243a4884110899f061a0e0c1bc87d9102e06dc0da8907016a02fc4ce84d70a22131417e8c0b058e0b240bd90131f0a309c08a89711aba35c46248d7b1a9a10347c54c278a3a1444186873f1842309c6ccc713135d25c62a784d30aa2131408a811304d60fbc325877712e226844d489a5134e36644d14c0b8a9e135426b8c0b19c209ac8bf80e900ba0bda910c373133e0c340fb822b17ea2f3490fc54f0aa20de41c1826b0ca6192a90ec7d50fbe1f643c48373133e0c342a78551046a023c0fe81f90aba178c17e87a724360de490e822117ea2f4c1338f26a43b35c4642826705da45fa903d20704fd486e5ed822119bd48662db8f769e1f00ac0d64ea78a9e3a9a75ac22f0a9e08cc11f8ca3184a3a9e04f805d01d139f667c8caf03e2315a73cc4ff0de939be73c8ea71cde093475a4e799cfa3c3c11b8e789cfb08cc1208e7c85cf25dc4a4819313850b9617384bf05c9485e0f881f31b45485604f825b0415484e0138f169e9b161c9068f4d0c0148462d2920f8b0246bc906c02b1e2d482e1f08f58a413179411b8283240f45cc0fe4f6580a2169c11d82831eca072a2aac5550aba1802902c08d046207f270dd2051c360ad471c520585560aa470850a58ee642925bdc6270e912dde1d7845f088523be477802096e713b42758b7696df2dcc5b7845f16f52dce22d846516e5480e2f58620a40313dc29f86a1202147fe31b83b70899440e2a09102a3fb0f9c2c9803b075147be27f814b202a47bc25751fb80fa22340bc85cf09b63e141f746ed8b1e165c37651f989d6117c2a9409d825a027401051f789d647d629a85528e8315f43a051f388ee19a2370c6c10b821b82220c8a5114e20b44288441096a154a8f8c4f900f205240bc42098412083c04c822ca3df1b2c0b286f302fa47b601d859307ce0e9a062c213007e03128f5c1c506a239728f4ca6923b7476c4c750e9838a3982717ce431b6a07947304d9d8a7e15047c24d9988ca43a26cbcd9903e207ac0fa8d969b3336640f981e71b3936667178d98a3cf00dc0414e3783ce07ac71b51e58ca23f3a8f1c039127b166c0de4927832e25da47fc93d11fe06740c989268377167c0dd51e184ba3e328bcd1790dc5477e0e28e64a3bb24440cb897e9c5f07b471751db832625828ecca0f14420a2c4fc51d78036055a8eac7690701474e8088156a3a33afc70d82bb1c71473e2cd81baa39b00f40ab46ab8a7e183c3558736a3971d7c3b086d1203547262998552a38f14cc23285528a0b141426051c58132030a8e1c043008e12aa866c73d219a1cea8e0cf1f0e7946fe8099011025e01140a751bd817e08aa8ddd0ad226546e620280209faf13d47eb50ed807a0104255474d8c4e0ebc1fd90ed0e99433638290cd0d3146de8208760a36b034c06b8020a3671bf438c51b188e618ec33651af8b8a46b642187bca1d30e3c2988f2b104a43a28d5c703113946a626584db07e5259e0c9897a91ff259c0cb88fea34f065c47d51a58ae61ae28d1c6bf1b0546860af91779fde1fcc8bb519f88fe048a8cec18306261bf4824519b868a057c81c81830fe21ebc0c651998a82187c39e4449889212128cbc035018511161fd8444a0930a2c1a29049207146560ae815b12f9464e36086bf142544ee89d86e2a32308b479d8224a073057c81c4ec385160d141898ec2888f033c223818ca0730d1481c48938a6a224a103c263040d1fa67a58796857b1fa415e518f8d821afc5a248938d0e224a8c6c68723170c4c8684b278d0e1a1459351878ade1ae28c2d185230e46261aa834b1529461e544834d161146168c1834706a62a2a8c1c34f06860d4455451818c2e089a882c0c7031943860228f84970b036c09043e9875e43821edc3e907b6137a2d7c5b10b5e137a4b9c531094125c65c2897309da13cc2788970970b138c27484e512e125ce4b984ef170925b62c89104913b22742a9493d954a25b40c7893ca2ff15441b44d838a6244226bccd790e26360a24fc38f093d))) (q (q (ReplayFast.packedGroup 6 0x488c165436784fe24b45f7828315de03dc1318bcc84ff15441178ce306ca2f4c11c8be680d72bac4b882a70a9e1544657806b06ce009c0d687b30f761ef43da8f710fbe1e4c42187d704fe109c1168bf50bde48745f78581125a08bc325864f0caa168c2168bec884f25c45758caf00d60d9c1538027035a1ecc7b887df0f761e4c3da87d704fe153c04c82cb045e109c07580f701ca19346124427995e01ac1b382a715d6009c0d687b31ee21ed43eb89710fbe1eec3c9827f0596206421341cd809e0732216c3cb0b89109e657806b06ce0a9c5758027035a1ed43eb8d2106e60a1a13fc0270346089c112842d125609fc2ae921d084e0a0c07b8c1f10b23012213c2830a9e03ac08780e504d6109c32a82811a5e0db468a44278a9e0254071804b0bd6154432385a3039631f421384488abb15446908c87009e071c0e582e10aba07ec17d89311a7509fe2a78b71012a017407180e901d609a4132827f1a420db469d4b718aa22dc46908c2501ee3e8413f82fd05f60dac6708d3b05da0d8a5b8c54f0aa217ac2db86470caa0a0c07b810f183924ae2a78551192e328c90e8c9f10b231a4793826704d23264603836d01ee09fa216c54f045e24ac04a80e901ca012c075806902da31221b3c06b195e2bac4b882a70a9e0d9c1138225085a08bc49580950a8a03a45d3805d04622e92495c22f0a9e15443168f271256301c1188c04925708d411d8c688c5b328c11a8c24885b10b46518d21178a1514612808f0c5a03ac1b9827f240e1f642ab92208c5b151461287bf190e00d42a8862d1ace16040d787b30f6a1f7c3eb8fa105fa0bec6708d3b05da24c2316c05701020fac6ae80fd125515162a78544885b153c90e842d193e2ef43168545183d18b690e8d190a9e15443df8c811e4e099c3168d330faa0bec3ef8fa0885b153c2a88581035e1ecc3da87df0fae10b45d38bb316e22e743df8fa1174a0bec7938267176d2dc62a7828105060db40758bb704d60392216c54f16e210b42a2c0950a8910b62c081af0f6a1f5c216828096e3153c213865502321212216c581035e1ed43eb842c8c5b17ac2a785511e4e09a42db86470caa0a04216c62d05050d9e0358caf15d60a9c1b3821b17ea2e6490e8bef0b0206bc3d98f71085a24b64968bd304ba338a496c54f0b4e072c0258051179a027c13180e8885b153c2a8822f1e4e2f4c11d8bcd013e11821b3c06b195e2bac4b882a7045a10b43da87d706ce340440cc099045e1932233c54f08c3014c074442d835e24b42c38d1c86cf0a04153854f0aa20dac1b8842d06e634746908d0d0b0e17d4671864f06ce06bc63a85a305c21ecc7b881c8885b0dc41b98d2104c23432035ccaf15d60a9c2a78be3247201ac10d8099085a119c621828108c20394071825f00a62edc1b68bb288c30a9c5758caf17c648e4035821b085a119c140846110320dc45b88c7504b234325b8cb7906e603ec13f481990322dc47dd892c96f3301412c828106da305a5b8c6250aa2070c2d581c904ea0b84498c36306d60a02230caeb195e2f8c153923900d6086c216846708c20a041b98818925b068c0d881ad035e3e9c01785811047161c6a448199a3a304c2c392351f7606ba316c373182603f468a446195d632bc5f182a7247201ac10d842d08ce0a041418caf00d603ec230457b86da33a2233c099054e08bc11e824308c2119c5ce8c21006a161c2f08287035e03ac3de878f1efe1802233c54f01ca3a9c0898ba4885b086c15392390a9e10b4117823d0486118423380e501d60a1a233c027035a1ef43c7854f1842161c2f082870c0230ac07584670812120c24283bf0cc646bc60f446188c23a9c1b98c7488cf153c075810f01ca3072216c2a724720b2e08582828123153c621848280d70a9c5758caf17c648e44b88227246e0b2c3d987bb1ee21f7c42088190f2610b42bd8033012201ac91b854f08ce0a0c07580f7021e307404a80e30096017490d8c7c8b5317940fe4467988618b2035c0650a9e134c26283bf07de0fcc213865f090a03ac08a827f00d60134230c373182502462bd80330b1a17f491c809108ce0e4423392370a9e0a0c075862d0b5211842358b830c322de2316c54f084e120a2d4c54f0b51119e91b854f08120a0c075848308ce16a664e8bbb0bca1f2c0fe8c1d011224b2233c54f08d211742338b708a8b044c49640918af60efc1c98391091a14dc2049237192a17943e581fb03fa024c0488545050624c420e8823104e20f4381862d0c5216a4221493188d224c22bdcba10bca326a216c2cb054e01042168599074e0efc8d7857a85970a9c0d682cb035d15ee91b8599008210b41d3857b0bca1ecc3ef81fd0112030c621c0eb050515ee64f8c430af546be2c085a5235e06ba91bc54f045e08dc11e82431ad731a46038d1180ba02540744c4387be32740878282979303ac0614ba18a9e326c68882370f9607f478d8c1b0112001c695921b18f6017413280e88af72e9c1f38c9e8597162c2c0858d0ab2155c2bd82a70046000c0028027005e48dc11b81fd0f9a1f845d08d11188235441658cd705fa0a4a5d0c42d074e2e8479b8d6b23da2f225d0cba107ce310a91cc1a30fb21f547a587df036206b40d78003004e00bc2bd85570b02162c2c38d49043648dc11b81fca46f326c6198ca5085a) (ReplayFast.packedGroup 6 0x2ec2542c9d3033225e2165c029059518b60178a7d195e18b46388a85159a090c11a8d0119c63252542cce90a9e154416382d3199e34143898cfd042a3c9c64a8a851a0118b66578ce9005e29f40f581e904762b3416382d30c5a2b5e682871319f92b3626b84c502f62b349158978959b252c2a78959019e2512563cc850e26322a316c0c70a9e13542a884d7042a08848bf82f71e4e18b45638bab019a336a563c243018e03ec4e8890b05fa047c64f865f13bd18b66708ca30c5a29fa542c24f14ff0bf44e84a7d9cfa315c65781e303de31c40668bb092e3015c0ec493185fa223a42cd1730509033602b80cb8b660772044cd791a4d01ae0358089189e07c4640408983d6078c62e406b98a632f40f38c6a805f21640178c0f0a9e25d44cb80cf134900be4d5806b005e02a406688590196135c2628c4902fe119c044809f0456194c6578c9524123402066c27f00d60e0a065c54f01d6032c07281051811032e06680ca925b153c2a88af9159a189c578492b92562a141a78ad692570d541a88a7c819b153c06680c914fd21660178859195e02a428f851b09ae13146248f8b020a05fc0a089071046034c0534859840200bc26b84c518923e2c0bf8141195e0414411c8b520a6241a40cc511098a0b1c16490128fd31ba4359457b877e1202129c57b195d02463f480910482094a048c09119651fa66128d3b047e330a3cec98b03422412323c1950332246219dc34106760cd454a442d8fd202aa165c799015509fe4cf897504af06644d440e38aa20d9426a855109ae0d8c13282f681a315445878a8d069a2c6a035c06b09ae13141668d7a80d7315c03582a7005e3c3c3da87d703560c740548229195e038c13f406b80d60a9c0178f0f0f661e747b8831d0596095c2168cc30c8e32cc3278c6b01a230243dfc25b1d4d0346045804d01da062c068464f809e486a323c55106ca0d8c12c82e1244a31aa216c551085a32cc1308364885b095c2a88ac704c609746048c6b0116013407680d1244a0d4c19c8345169d095e2a78551045e0d94659918304a6330c2fa864f19c6168c0e68c6a84a708bc12b825318123a9c63542cb80d60a9c0178f0f0f6a1f5c18e855102023f341178365045e0a1c2ae80911a7619345778ce3013e34cc63b8f65182d02461178243047a305c7538c7680d70a9c0178f0f0f6a1f5c0d5831d01520b2c2fe842d0452191c0488089011601ac2a8822f06ca119c3268c1704823092323c7b50fae191c08287bf1f9a2edc11782410c9a2f123dfc55106ca08bc14146478aa2027c1008b9d020a0d943df8bb6812300bc05481ab059617f418e802b054e3c3c3dd8799045210b43da87d70aa2191c1008365016210242098415020a20643df8d2f1a560f8404847bf847e0a0a048c551063a08041b2854f0122120411f8d2b23da1efa40cc09f0a9e307460d91ed07c21efc2404647854e3c3c3dd8799005602c41538f0f0f6a1f5c28884c50812104c20a86471a860e1c8f6803b1ab220641df83a5074e159c2ce820f202608bc0a6828300a603c460e4819a422483c6ae85a70c9a097463e4647882a102432383bf07d60f846a29211241e35342d3864d04ba31ea323c54f0aa20244241822f01d6045c1b2864d050e157460b82431a7510b6017802b054e3c3c3dd8799059610b43d98f710a9e134c26a84d7098a2ea4648864701621024209841519762f941f0848301d602aa3dfc323063a153c26a8551098a003c1028201074e15942ce864f0cce1bcc3be46478112001c0458c0908ce08bc131825b245e330a216c5fd035602a40fb8228884f0d241a58aac87ef16dc0ee42cb859632ba1b3ccc104323242165c2a7005e3c3c3da87d703560c7405480e304fe08a408287b50fae0b2c6b882830aa208bc1b28ce31a6e08e464242cb8aa20a0c117824106ca34da13fc5510432041413f8ca3050608bc1208365193109fe141854f0aa208bc1b28f27193208e463440e3854e00bc78787b50fae038c13f823300d509fe05481ab03ee08a40468f0f0f6a1f5c08292090a9e154469d8283045e08c47938c7681c700bc1538f0f0f6a1f5c18e855106ca08bc035c105050500be153855115d601ac18e82cb04fe088c10b802f0f663dc43ef83f706ce038c5e08ca11a6e15141b28c210f7e1f2c64282671ae10d9e64883671965038e111802f0f6a1f5c3de878f0f661f7c10b842d084e178c0fe808f0112161c141860101d61024061800d006a038c5ce4427974e151414180fb180d0fde153802f0f6a1f5c1fb8647084d00be0d181b1035a06bc01785810b16208a213cba9198232442a285870bc630240d78fbd084d0fde2168ba9192215141258c0884ff2f645f587b30f6a3dc43eb83f717aa20645f38647244609fc5fa48198aa20d941b1822f04be0964170922887ef2f6426984d50aa2135c262881907ee0d941178281050606540d0898a903308cc323c3710501038e2a780890006038c0d680eb1f99109e125808f03f90b2e1658cae86cf1544918836485970a9c5758027035a1ed43eb87b31ee201ac18e8367084e0b2c216c54f0aa208bc1b2842d046608fc11c8d6a8abb1544224c33f067a0cc4554442d845e153c64c82350462305c6888c76884f134c26a855109ae13145ea810b050608bc119836507ed0d9e10b836717ea)) (q (ReplayFast.packedGroup 6 0x201c048851f0a3615440da8b0d03a209641328b4f05a608743be8a35011208840538aef0282230c0104b9d81c633b23bfc0b1100e038c586877f19d92c360588807005e135c2628b9d16191dfe0db80910a3a135426281d303a209641328267174a1bc487f88c30a3a146c2a885790bf6182478f877e974b06d428f851d0a360b4c86488c3201a00842fd8221014d2e8e05880e3012200bc1538e7d10ae2e64676825904ca0bb4112822705ae165c37486a918ce0b5401e83ab19e21ede2c6803319d232546078ccf05fa1eda5d0c191131523be10e88ee885b10b40d94b9d89aa135c42b82c705ed2e662a8836319d92de663881eb19f12d3e26b84c5161b05ec577c98115d728bc566c19312a507562b881d500412b1e01a805700fe077c05a907894ff48741298271143316cc0ef48ef8aa21df4665480799d20dcc657425380ae014c13840e38162094c071421d8a3a1544288873b1eea1cfa071c981043a154451b40b18aa20c7405880e313020d9e51b821d869a2852071c371195d02c62a8831d19da0d8c048802f054e02c4071821d18a62f641118217198232442c3836710ae0b84132826705da302466188ef19550d9e0718bd9042e32441118cc10162314c2a8831d06c602441538807198e099413382d11812330c61b8a190f95087667680e30aa20c741b18091054e0d9c10e880704ca09641338c951a0a2f7c6078d0105a2088c3e58c3b19fa28663e68f4b1025087601780b10aa20c741b18091054e08742c582e104ca096413382ed192a333c6078d0111df19cc3e587cd1e961f840d9800505210d9e67680b118ad038e0588551063a0d8c170809101c623bc403826504b2099c1768367143231946018c5118c20b443e58c2f0fa200a43cc8fa294330a9c0158ccf1a0a303c6808c9505a21f2c50c8c3a86cf0a9c6298cab198e0d9c6048cc300560b443e58c3714331f340928f4b0fc206cc2ac829091df02c4048802f054e215c132825904ce315c015858b036632546078d010f661f7c3e54857995e087663881e318ad038e05480b10aa20c741b18323012200bc28d84d509ae144426285fd0452080c12c806b100e1a0c07186f105ee1dfc16186630ba6173480984350746087420984151a85201e26a84d705ee0b14682421d80d6147426a8551098a1a0c87f80e30de21dfc2e385cd118e15e2071c5510efa319c66581e3191d02c62a8831d06c60b84048822f054e147c28d84d509ae06d4108821f05820b3c166821d05ee038c09a826703a2029c01083870a22131480980b117f232946ba886f1aa102c6288851b086e147c05384d7026a02c46198ca117aa326c24d841511dd02c642b80b117b62f445fa88071799215e66f8d71188e3084403c673024a1f2c42b8290816302342f181fd0f9a1f443f08799100e00b420a80b0900f335c6208673024a0a42400c5b30abb015c0ef424d8bc607f2048c55101220c741b2855d049a33b22aec55101220c741b289d30aba33b2126c55d049a0d541a58a9c849b15445568349169d02461268091195e2004676823918e209047e58eb4900302448bf47bf8326257a126c09122fe02445758cec81a3015c072409181a20934048838305f61dd4233c98d12be064c53342fb92c626440c98a6a849b093426a84d7098a0bec17b82c702f50bee0688caf19d209340da809109ae131417d87bf02fe05ec02b82d3028207742b885b70042340412184668c5b0a143eb88010635119e28f851d0a36144407d890b016a029c10a873f13c503462a8836501a233b2126ca7d005d03462a8855d0c5a109c068424b8f32201a048ccaf0a9e154467480910c96092c12687bf08ce31c411e8d0088cf33a404889de849b153c2a88ce90122192c388877f16f248cc6bf8d3f194e09341b680d08123092c6078caf005e092c04887bf14320394017806b036e134c26a855109ae1514233801d013e08ac3048379243e16f42bc8a7f0a3a154487f83689433024450c8caf005e092c04887bf1a1219745668d05158e1c4c0f48bc0959b00bc57784d509ae0b2417b917f06f129fe16482f706d128662a28467013e08ac32e83828f7f153c2a88a7f18121efc02e8f77192207642db8cc306f20bb465582fd143227443138a2494ff303c17dc7bf00ba3ddc0ec85b706f20bb464a8d01199e08dc53f40e5973a2b345de4091805e03940489233195e2de417d8b0d17323ddc2d985b70cda045c5d0836d01a2090475a4ba1976e07d46994b0d9a7e0db411c80d085f702449198b79195e1c4401785510efa2e845cc81eb161a1514115865d1a660bec64f4ba189aa135c262805d1eee07642d98e7d17e61bca5cec1f519f12e6663482fb18ed2de66578091005e1efc04f846716e331c4586c1e917610bee17d862d961a15762ae862c961b15440688a9d15e30d545a74aef95de078c0f48ba295df2e940f78c4e8123092c04840e58496153c0728091a466302460b836d15de034411c809119c63012577cc17180e08cc0684a858bc21802316c5510c5a2c541a08a8a8c5b1544128c333066a2a42125c62d04a2092c542825306f20342575c551230a2a449138b0c950b18b4676424b849608fc11a8c98849732cc1258c9084a318b40638a850122338c1288c77047e31aa128c251047632ca542c62d13ba0de45424acd83ea) (ReplayFast.packedGroup 6 0x4792062c099018921d627491068363154443a41a3834606c25d8c703066a43d2229c45308a20ee48dc46cd8da21b3480d90090ebd2eae2478f9e97531a145d3d06b09392e967698de3082a3b325d1c6a30e712e763bb8382973315c42b585d9161a175241ac68d10692e4627185390d0a20d641a84a0971b22847fa871496f30c741c14b718d8e1db473c4b598eda2d4e1ad8380954f11ec5534b4f8e1e14b25a2c4ff212d2d060b984de966b1afc8d54b0d88fe2a9a56bc387071213f41f94ac7a3523cca455c8cd032e22aa561c8cd032622b2560c32107052aee23e8158956b08241134ab38aa212441c489398da624e20acc38707160562553c387071201f427e83ee929311dc4a44a9b88b2456253fc4fd23f525261c5838922b924fe30b83230e7124f627f849107121b2c49cc16509bd24c61ac8fde92030354202844e91ff1dac88945eda40618842f6875a8e3f138c2a943059b2e38ba181c3050a1a0c0a38bc5ad0be215e2280c7170a021c7a47dc4ed210d081e04f820691df13cc8ba909e90fb064c4a443ab808216641d5451b804a146c4dd4819832e2402403c6390c6615e23dbc93f068a24e23c5c00d001e03a23bfc193234d1a462fd85788ce3015c03f462d807e24f228fc5670379146e012851192ee13160cc89c284a717940fd41d58b66076a0e3c6730525051616886f081cb3eec0e340d18c4a19a2058c595007206f2034c7bb0f2601a2048c197145d022645688b103262332042c5b703bd00be0148fa2804b02c40488089005e0a9c26a84c5010a03440da80250de60b241698caf09ae147c09a84d506d608bc5bc80e500ae051417a81df0b6e075410082730a8a33a43388bde828b015c28f851b09ae0d5c12c826503be401c0ea8ac7014d0096068808909aa131404290a506d602c4048822f054e147428d814506ae33a412985b304b2099c0ef8019004a144411085fb201a1bc43bb8ad70c5914460128253012202240a283570b66077c02b82650a222f7a338cccf12623252288c4d7098a05fc08d8105120a24640c988fa804b094c0488089028a0d5c2d981df00ae0064132826704b202c467480d1036e02145d48c911986302404787cb0f9a1f4443d87990a2208845ec80ed004a02aa288c6d9054e147428d8cc10bf640342bc8cc70ce21c4c2c1868e84a732bc0588089070600bc068877f04422f7c048921d0d2208541298089028a0d5c53f81b7036a021428d84d70a221ddc3c58cf50f6e0f9c6788431081e292a3dbc5d7010602042b8900701a6408a3c5c54f07d6045c243477f816233a4042877f15ae1ba4684477f816202440448ce909aa131404290a5045e0a9c1c1836b0eee18b655f862d17191a465b88cae828b02c41bc808881a30224058809101a200ba042c08901620244017808501a339f442b85b301a2015c10e81de81a332bc62b81ef17610216044836b01620244117802f054e1dfc6748085042a08846578c9517be02340688b7901ca015c0ef85b71a0217940fe87df0faa041414240d1992a0234117921d1a0217940fe87cf100a34241b585510cba3662042ccaf028a0b2426b851f05a604d401780b1036e06d404880850d221e2c11580d101c61edc2d981d50b6e039433480b924151ede1c382d3059202c43bf8ce9036e06d426b84c503be15e402b869d02fa3e1405f88ff199e0bf464a40d1870e0244017855101a202e47c286af0ef23422068c1d500421754068478b8d220e1c04281450592135c28f82d3026a06dc0da80890162024401785510406080412c825d03aa00841bd85790d3a1a6c40387788d2300bc04880b1011206dc3bf814505a60b2426b851f026a021426984d7098a0de41c1817b04b208ac56380e50b6617542ec866307dd02160a282d3005e02c40db80890122146c2888cfd010a33c4348878b17be10dc20a89571492064c4c2478b96e22de4109854504e216b42ea865707051a460a282d309ae13140bd408596e22de426b84c502f6146c28883e723da02142ed80bf2079051601780b10efe33a40db8091054e147426a8511098a1e2c24b88192022404c34083870296051465787b710fa1a4467e47b78a3a144439f87b719d121f628e851b04b2099c11585fb158e15e42d980e48d232de46828ad70b06333c638867303d21a445d8887d23da21ac20486048f17147428880b10e7e00bc3bf8ce9012202241b582a706f20e0c65785510ef20cb41178cfd11de2b5c3c548ef84ce195c5bc478b8f161544477862d17222e1c5a08b8f16a63fbc27388a31a022114433909e8c5b065c31648ef8a9e15445618ab315762a9c55a8ac115361c0c27685310d82341444e858308b61812403c51b09a61444262805700ba039413986630bb2084c1f784351f091ede6768ad70aa21edc59a8b5906a62a9a3dbc5510f6e2d141a28ac28f6f0d341a38a9a8eff02c40488089043b0d5c1bc40e38a3a146c31985fa811302c4048802f01c6201c0448cb3043a23bc3bf82d3169d1dfe477855106c639f442b859103a609642ea82270cba332a10ec55101c602246598363016200bc3bf8e7d10ae0bb416b86e9199502260718b9901121dfc5d14089973a00bc0718b990162024415380891cfa215c0e9825904ca0bb411382d505ae3f3c30c865d1e6e33c43db8c6681132e740718b990162)))) (q (q (ReplayFast.packedGroup 6 0x1fd40c682eb0612031c0e181f704e13e8623e81229f3f402c50e4f8b8c8e3a9c15f816520ae42c40cc89a9143a297451e85390d0a170459b900a9eff298c521838f149d3dd688e84308a3f051c0bb420b807e0264109851f04153dc60398c1d023d3d9609b8cab14b93cc6342900a96130cf45844f278d3a1a02786c47d023d3bde2c081b29de7136c0bf439d8b1a06ca024c39d1ed643b48e180489d6b11648904cab8a7232aa70dc5c10db90afe70d8199057e29aa751d19d1415140635b8eee857f0afc36c86b7062a1a1c1b583271da90afe7538ea9062a1a1c15f8ea30c8e11f40cc836b064e28744d481830666140436e85bf0b8228f41cb807d07e1140637e888111061fd47fa83090a0207dc2fe91bd13853aa60cc8a669d4f06440cc895c9d4706645244ea187fa0ba274fc0bf02453a6604a81229d1b149c28b84a9072e44cc2cb842e9c5f14d46a4c4ed22f530ce31e8d488fcf1a2c36e42bf9c36191c0cc8191143a29ac4ae833306221bf429d86871866225c44d87e7108a204412b86dd06ea17040f885bf14ce28f415f81371119386e0cc89f489bb137482b43e388fe18ec1f183b101aa03641f7839d004138364cb827d1215380e0cc8a6a9bc701f460e81229bc3307467e4da988b642e26ccc38f1b2f139c29b849c965733cc65680fd18192c9e6f08da901da380a356c6ad164e2caa6c0c6d521b535ee3c18d809af31b04188900b1122225c44d87eb108a204417586dd03d60dd26bac599074535c63b390a09ad71c143b38bed06be1d725c3d05302ed1ab61538b270d162e1a34dc6ad0d3615e26b3c4e7227d354631f845097173d646a883a6880f17e42034b2f8682439a581c6870d0a2c0a594cb8b16522cba6aec1b7044d35661c48fae9aa316641134d498da60d743b14d458da60d748b74c9b993608b26a1c6d30eb520ee41d87a89a7704e441a4d378d0a1c62699c6d10ec52d566998b4906822d52699c333069a2db2174c63b05d134be2b38613041e08a2695c03f163d34862b291369a3b3b5415a8e449a33386c71f8eb7055e3882651c7fd20c52e2e594868b17152d3e2b28ca28aeb15dc2ba838b169d34566a784151ae53446273910881c30254070440b8a9a060c37e840a81c3014c0704d0d86b645ba680c2f905e21b3c1514cfd80fa467a67cc047222133d6260850e99e31704674c6bf0e060d348534ce38ace15b42ea4ce1808606fa66fc25f1e75336e04a80e099af04bc1514cc7854a15a41d3406183b2076c03085ba998713cc0ad817099830294107418b9e1a062c7064cbd925a35fa5a1c70319792cce599834d068a2d0a599cb5506a62cca265c4c909960bda65ed04321e932ee0c186fd061532ce1c1837906b21de2657c3df1fd532ae273905a994b166c0df4c498a5a17cc6244ca38ada188249bc6790e1d1ede3db834d06a624da5c6c6fb171932861ac901c82cf0bc417c81670545327e0208f84993b1b4c3b04bdb8dfa2f6c8a04b8d971a439a628c67b18a1326e2b485730c4132661ac837897b715345ed4adda33a2b7264bc45b239106c63b781b0992b1dbc1c14c9181aa447a645c76f07012c7e2cf81be96232c7c1a6835516212c7e5aa8349163d321e35f917c85d311dc228409b8d8221143f7809b05d21a0c14482d8836318ec0d843b987721152642c63f01b61142640c54f07622eaa63ec5c10a6e0e3c35e40df81be00820d8c1b12362149c20185cf21f1313e27685330d163172439cc4f112118ae439862a98f70d2c44e4c778c1215e263ac68518b931c61a690f698d70d641be4c698df62272632c3b11201102e7fa8f2f0a76139c342849d08161b9262ec465071e3cc42a94c5386b60de2628c59f0d69313e7ff90e6989319142034b298d0a1a1c594440b88161c52623c4651139310e2b391a489431a2c2504c418b7e0fd261dc34d235530de7b58178966f0bcc36e496b86720ccc59b433b867625ac5544c33862a1a1c38c4c2f8c7a0d7413a4b3b8d821afc59d41c1841a159c0e04c258712124426f4c21947e17044d54c1f916206644664c1d816a02ec0104c1b89f2050c8404c1788b2119452946bd89ce1af23cec6470f39304e26184d102f110ee7448dfb08763a32607c5670ada176209ac1610269302675483731df5301e26184d102f5301626490ca970b11dc5c24c03899e124c15182f697f3047c32d827297eb2fd41b8836f1d263a542068e9897eb2fd41b98ea11d46103474f4bf59dee3bc42068ef297e73a441b98ed697332e6474283731d952e661b8836f1d052b5e03e8b9915ad2fbe1fa83ef0b263e125f6c7050c7a1d9c3ad4beb89ce413a5f3cc0f181a137a5f2cbb10e060c3c14589039142411c18346e5891a14dc41d418991960082038c8bb004101be35f88270312240a000c06f000201c236ec6dd096e1b925f1c88117bf3ffc5d846bd8d7a1b925edc18322792f660b1807702f12e9e2788537071e1a2c5d34bd5866a0c445ea41898312110a5eac6bf0a6e1a147f84bd38a760e3c5d4496b866a0cbc50949038a963ffc41c85078a0e43d224fc537093d23f60cf8918832b23f40ca8199120523f64b581a111f92f460f891ae979b07ac7b24bc589da468a5e0c18320912ef6276902e8d2f1dac34b47c38b221f0a5ddc31d06fd1c7e298871e976f1bec7fd4bb38b5a) (q (ReplayFast.packedGroup 6 0x2f125d9c25714522c5c584807d09fa095c51b8a150d7e14cc2768c3b18ea33a25adc257144d1b9612b8a2f04ae2c24372807d144d1b96372825714511b963728b1784ae28c2372c39b0ece13b43828b0904ae1b640bb8a7f17da1d6c312863b0dca13f423f905709b60fd41f785cf17663cdc0228d9d0e6d1b962998b1716b6033c22d8445109e154a1e9c257145e1b9412b8a2916120e6c620825709e214cc2328553109a207c0329035145a0e3c5d483d29ff71c0c41b4c4196120e6c81a8257188205da7f8cfaf133d310609b8a2921d628b2283c8870fd6141c44083ad1882427a6b5c161028205e2372c25714620e6c12b8b091fda139c6b58a370d7e1b9263ac5bf08b645c451546e59fda1534513807d09fa44ac5148a2f142a280429b81830e0630ec0af8fef08b622844538a2b0dca1ebc63a83f921e535ae1cd8257161240d46b584c909b2289c03e847f07ea0fbc7e185cf21c135ae6b5816520ae289a7f6d03514593e2e38287671ff93a8638287670db642a43ad4d718e0a35c26f1c68322a5359e80984b109ea3d62366c6cd0eb93566823830896cb117c5b24c7d8b323e125f2c13702e12c2612b8aea8f0f04bc021815686730ce458445078d7e1fc43f787871146141a53fc4c9221d296e22b845f14a2296c1fe8c8492d705941b1487189564314809443d826e301212bc43d04ad01be27883af00dd183e1998341144910f6307843d0b8213c40cc8a6d19d2287241bc6bf214d183e0cc8a6703320e6c21e85c1077e1b643b3883713ea21c43078ee890e314fc2a08a5d14921a2c63e460f8ece1c147f685d90c1e164439b483787361d9c0cc843d0b821b6477487670e0a0efc7f685d912da137619189c2817b01f423f908f09ba048c06980d7017a423226ec07d211e035c23f81230dbe378c05d814114fd03a608d812308ea03a2024c4fd0292012221ecea70736153441b807d09fa066450e81830666137453686bf0e062ec445088a3114e21143d78acd1416057c5f2818d13ea40d452e848d09ce130437183ad0b7e435c1fa8a5308f610f43728a4889bb3a9c41b8199159a0e6c53384dd1ad520e61a0896a906f066451e480f836a089236fc47b1d3d1b6e3b3870521050f8e06d863f10e10e6e4078a35101e28c41cd8ff107c6203c36f8a27175220da1e0c4e7091a1b6c6b38881111620e442883c10aa520de50a847d09ce1a1429c88370f52220c42586db23f228ac1fe84bf18ea1afc1748a3698eb060c06380db031a0d244e948378dfa14e47978ff5093a1c541c6900c8dbf1b7c7f8880f07c601f441b8acd140120de342883687c7203c36f8a2d20921b641cd847d1ab20f8c4078ff11402289c63a89eb233a285263aca010d8214d4276900f133e220444587eb1ffe21448218c7523f2274c51580db1d4135667eb814902963562746c61904590f8e0b291f121620e6c23e86d9101e3fc44f5899f0a6a1a1c6ac8a271c360f8c4414d5989f214f42478fd7072e01f4746814307de134c6ac809708023e2a63aca01208a28da1e7c3af08b20f3a1cdc39b1fe12d765ae8acd82ca415a1cdc39b101e1b7c63a8a29145a2b34500868500fa20de360883698eb1b7c1cd880f145205944079057159b14d42768a2d18ea289a36fcffb101e254a1cdc39b1fe1128e02e81de873740f44078acd145227ac1cd8a3087c73fd48318a1487371a1c27c88c30a6a13b41cd8a010d8242dc6a4888108ca116c7ff8a271456411403e83e3146d0e6e461853509da05948f8839b111621442a9845708ca116c5138a2b212201f41d8890101b2306c010439b89f2267c0b291f10d0e230c24786dd0dbe386c2df86bf144e28dc23f807d111a15441fa83f118360ecc6ac839b0946406c04b8cfca07b40f4824c80f1461410e0af834f20e940f67fd880f1fe2254c51488c309da14d427c90b1201e2804440888b1ffe21448228553146e119422d8a27145601f41f1cc1b07c540be2cc85972021408e34390b6a01f42c40a5899f1402427c7d785bf111a289a806c5fd0866402e05f89ba9ff7064c7f8c80f145d2c6e1a48b1a9fd7036c227441b87f6106a566c80f15992ea62e0899e906f13f429a84ed106e2ea46a48137071a115c8454fcd86b2322a7dec8a3108a1b6a7d3c5c1166d20ce873883319553e7e1ac83809a7714e469d4f8b88f60e5c2184f65a18e0c22597c0530041203e15f8e0289c3139c8b342bf8c8e203c59788a11e5e06440cc82bf183e2574270814b1ec9138659788a3108a1afc4d484e114163ebc51e84fd00fa2f640bc81611386378c23f8a6689c342c47f48a5d09c2459a5e9c07902ed203e7538f8b0332282c536880f14ba139c29c8685216e220c7fa8f9e901f06644078a4902be0ce43608c1f057e13e40a58fd71352405451e86b10d3a3ebc44087eb05d607144ee900f143a0c4437e8fa6901f2f4c19c8199101e0dd46bcc3111439203e0cc879d1352057c19c880b101e039c4228faf147a28740c1818d14ce031c8484bd38a761b043ce81991af229742738bd3106e2ea451e8137071a13f403e8a672112378623f83ee9af30dcc60f879d03320afc0a589a904ee270c53389dd0c7a287427c815f06721b040c186fd1af2412c34182892026146409a8fa711023ebc51e8bd91bc13ebe278911a9f4f060c0af80e70fd6) (ReplayFast.packedGroup 6 0x2d3a620cad720ae05840b18c1d19fa29bc276807d0dbe012456b905702c6058460e8c410246115c08d8cfd02ca154c424884d0fd6211452f898d09da26ac5068c4f0782277c4fb91b5028e44a2620c5310a66291a563c09f166123de189883491eb01f427e8f33158e136c6f085d480932b5c02448eb91d623a447a88f711ca467446c48bb917a22ec1a288b0809301f460d804918823072589c4ed22f12afe7b781bf0b2a0fca549c09f041d0126024807d0246115c08d80c719fa306c799817702ca052c0a491b520020c345498abf141a1b047fe8b13144627a4590c6871c5d2c4e8cd89f6957f283455f8b1316422a661a28a98957f0d3c53a8a2115331bf40c18ebf0f52411c8ec83069527263c54c8a93157e1b043438e2f1315400666f8378956f2adc7fec9f523362872024c07d0236306c190853f009246d47998379070605947f8c76906d13fb60fc8f6103913fae652822b03712c8e35f86c116453f8e44c88510e3d3f4601c8fab8b2a06fa7d4c495091e055a76acc0505e930de27c8149186d3afe0c1815f068a0632355c53f0d56419c39b4ce185a6338266fcebf045a337c1124ebf808632940df822b0ace027c12f820e91db13e483748e39d7e3b541548e4491bb237447188ed1f2b07147c5c28b1cb13a868008bb091831b2436285791fca2302710c63b0e0a23fa106c4ff0de107061608211041a0a8c00d81c09c2300a40554e0183e248326e8c0510476072a6c1c0570105356671a8e4303d638c2686ce1105663912660c5bb22850bae36182ea97470c8c5d14c758a7e1c1439b4c65891e124c35d4c4f8d82410a5ecc6d30ec5128631f84a08a1314240c6420d8022003c1088f9504192ece7108e27056e3842449c4ed112520e60cc89ba8ba317442e5901a8d4b1dc4801439f8d4a13dc1cf433b90720cea370c4f10dc12c1e1ad8b0692e7138c4b9439b89c60e6a24fc4e5093d2ea627e8bd88f87195c3e14b878bf233025b6c2ed04b23ea47d5820e8e9b11643a64b6789ce360a5b2c54b22712d8e369914c96bf1b1c3b68d0c96bb0ffc2fd4b5b8cf61aea5a4d1fd00760ea42ce86f29677186423c8434967318f447f4b318456329411248358a6a138c41a471b8df61c6a592cdd10202380258cc64509412c5e37d874887730ff41dc4b0996ca2d7a583c76f22d52b9627b90149183173437743a189da0e8245fc47518c91b6e2e786da8e030d2459846ff86aa439a372c53520c91b6e2e485788d331a2c583468989224582315c5351fb9128606d847107fa11421f1c61f0e7d0f0634590b6874314c4250439b8a6212721ccc4790cd1037e1d084aa81bb037406f42578da60d643b0415988ee457205ec3b107c501be315815916120f041cc80bd077e0e6c0378257146201e42a0847d0c2a1a242198527080247f47b783a90b3a1cfc192811f045219a41318d2e82b32c241e0839b00de150412b86990db605cc0ac8a308db7095c584806f073615041e0869909f205ec2558161070e28c4344840120a51a6636d81730d311b6e05b84f902f612ac0b0838720a5056623e868902b2100444f4699816e230c44f46898a8240fa315c06f04ae402a294c68b0e3e3f8c70d43c184ae18ac5184399817a13c4584806f04ae0e6c2a6903507320f0459c8b6715ca057c360848d0b82427c89d8881075a0ebc3f58b63208611c41fe8feb16310f065848399073601bc05e8257162e40d42a68a01145a2c944cf815f0d8214c444085c11ffe0f0450a86831fde1b6c51b439984ae28bc12b8a3104ae2c241cd903500de28b429888c3073201e405e84f1077e150423e8689098e13240ba8ea1146e1afc34c8f750a5210048648b868d33230c05b8113170e432450a85291876113c22f8a2a8c5701bc12b900b1f41141e6ac88a08733095c518825707362c240378a2f206a28b42988177026e02f427885410c2a141c51b86bf142a0d3461d870308be43d451588a11e4a3cbc88540bd962e18ac0378b0908fa2d6c05e84fd00fa05dc82b84db02c20fbc1cc81568a0f1b6c7c582d102ed02f65848b5b09fa01f46b5839b00de1a6423e81590c56095c2a68fed1402139c0af80bd13a60d3c3728a370a0e267a372ca7f1d411a66584816520ae2d6a344d12b1fd201e403981410042100405b8f748c572c2403786d909f218ac5ad807d08f612a41cb90bc8c572c2427c806f08fa2d6c03e83971fa2415a037c06f04ae28ba2b1c4d102c640ca286c20104550f4e1db84de80df095c51483d300de1b9412b8c4f1459142e2e086e280df095c51486990dca095c232853307a62d2459d84ed0aa6213442288491ffe1fac0738a371402230445f83531ff2057c85b874b05d6143428587010dfe1a242d5818d00de158c12a862a969313b429986e508ca154c584825707361a644268705108a13e429f83bf09da280485b868314621d9c8a343d384ae0f4c4f54b259fe2280234cc257145214cc12b8b090dca0e6c34c8a370d7e11942768553109a21145d486e28d3313e40b2848f0aa21b4c55984df075a1a6451484ed08ca14cc2a98b2510991a6638284f90a7e0efc2e08ae70ece1a648a34b25903e13e489783d08dcb095c5d986e516da0f4c5928b5d1672057c8bb8b489883058c82b4b5d9612095c5d98b5c97db16bc2ea4bb38dca2ecc5ad4bc58d16))) (q (q (ReplayFast.packedGroup 6 0x61419981e10eee15ac85081888ad7004c2b581bf11720b842b8801903be007c2bb82a5051615d449a88de8aeb007c2bb82e1054a13fc1ad88b5209a22da0f0c01f0aee0b841528571003223c447c876d06b63f6c0f088dd11cd0cce19688db1192429c4678b0d066613ac462418591b6138c19688c9183e230c85388e10e06061403e83338d861c0c47288c4830b1b0c3a184e3092e123485384ff1192004c248801f003a05fc0bb818509ae055c19985750a862a9c46b88c511a60ebc5b248d791ae239622f889c91c3307c46188e111aa125c009801f02ee055c3b68b4505a20e0a470c8c9183e230c46d807d118a125c47285bf11c12396009801f16e223e43bb8e790dde0e0c60282d102ad238622f8065211a207c426871e91b7307c4618577003e15c400c88f30eee0e0c84182a511d2077c46d831d11c1236e46d80130ad623940df8afca1071ddc27f86cb200a41e4841902aa14f429c46650a98026007c00e801900e1429e29a90a69fef1a347fb50a78a6242961c38013003e007400c81892402234a850c6a9095d423e27c84aa895f13e42574e27a3a2389c1578e44a11b13ac857505d8bde48527f1c53f202131de3098c76859b010c16681b896c7178c902424596c609141198e50903b14d47f1915a82e313940b8849e88870ebc1c783fb079e20742214be58296417238ec6ef0e3a199a42ec1ed17c906960d285ab10b9422e2e08836a07b18643354f1d868e1b0c78e8fee9f1722944168eb49e3b1fcc0ae8f1c895f052c2574b678d161b045b34f8382962b927b6d03d21de05da41dc18310763afa71cd1c31ed933067c18cc0993b48041c38c9c95fb0a2c49acf8b1c72078c73f493395fa24d42328932a10f15048b64e599c620abc72c508382ca42067e082f6a0f305940bf8e1d1fa541d636485c70de941be1ab8fd283770b3c0dd466d8cde4544336506b82ba221a833cda31b3e078c6cd50638ade1b54814c2a305e9327629f84f70d4240a2612c19712112d8e74282311cb921d61ac8c9d0c6a2d8a0b5c019003e05ac61242bd8d1a04e415e88748ba31b1c27d85d10de9416e73081f11ca1413617081c50516412472c504b88be397a709c6c71c2639e2321c6c70c85091e7298dfd048e39aa824c5511f9601842919112a07f099c7e5503d808a0e9255cc47f15711a2600e801f030a1a223d1c56f0bb105c63d18170a06714fc38290cc925f109465747a78b4e171449787a6a027055c807c4f920213eb60188faca01b15443c0500b80764512800c90d0d0e247a7fecf4f095d3fee3b291169fe316341c9881b9036068a7eac77707013e7636584ff21463e743784fcf8da60be2582c35b19151a6634c8b049a8b1a1435f90d290f321e47d24ae58d522b92699c53f0a59190e1ad84ff0c8519063209114888314cc22d84409a23390472e81e31d092fb62ca8bec99c3167c67043dd89be0f740bf41cb839624bc2e1474b8d7e1d2a5c9c1db1f9634ca5c4c53d072e10ba5adce130cc92cb629c868520992ca63b78d44857f1c4415f4a958d9613fc85186f10b222d6a544c1610282401a19bc68b1a210cce18f8773070503d619980f5152a0cc454440f5865e0cdc54540ef81ea03bc6c349398aa224e219cc16300b10cce1998338885b161c2164b1d9b1e03fc6e54b0396522e4c596868d17111a66581869916392c2e5878a8d068a2c2a68ec16506bd158e0b08562989315443a78c4897671afc7de8c7090ef2ecc43b8d1c9f770adc71c42ad855a238a75bce3f05623ada7c8c63122593dae73c85911689073601381cd1f763c5a792c6cb05e93b160b282f49c97401486f803702ad38f62b285b30d761bca71dc6c51e31111e1d784469c570c741bc46438eda1d8484b875d0dea190c2c8901a9c3f005c7a34e1d86ae0e025d1c703068e240e14589031fdd20be74883771d09110631383fb08822dea3d8c6170ee22e8a284c54d105620bc26087b10a11385611582cd0451018e03181dc9c27221438588fe9c1f1b0444947fd8dfa1ff438c4ca38dfa0a2c1898ca29bc3437c802816509fe1b1c382876520fa426488990a306ba1a4c34f8fc10b5a15e47ea82f699fb058c03b8f328c2311bc79290fb23fe18442bc4c9f9ed621c205cc0b901820082620c34b1ff5218e7c88862971f1b1c3b04b5184b616cc7bb46918922124c29085230d210e8e1ef83a290a71f7c4294b3f8b26327a55bc61908651e761f38ab681231e74323809112251e763ce8980967b0054007808085570aac59e8b3f056e0aa470f4b4f921a27d40cb897a85572d3c1558e4b056638ea155c2ab057238f25a7ce0f1c260ab470a4b3f967a38741588e2a967b0aec15a82af1d8901fe00a800f00fd2b5e3398290958f005400781dd040206f23e3c7c70fa6072c00381fc957331048464ab78b2617624b7c23d05c925a60bd913102ed206671482af1d8104f6092813c832b06544b4881912dd2a666e483c91dfd23d60078ac681d304b40c24049988201f436f8f3302ee05840b1816515ae307467e811b009246d40a38043008a46a4074825f19be08a41908b4f1f9d03a60638379061a0c840748ab7167903a655c8b8f167e2a645a8404980fa3ccc0b0816315ae307408d8cfd02ca05dc02486df01d2003c04f8157063a2de41bc8225045606dc63e88f51fe2) (ReplayFast.packedGroup 6 0x3034673808b01e208642168cfa8383012c64981c123c231ba0e0c1ab0096324c0e18ce703b606cc16d8d0d1a0d06ae0258c930bea0c5c1538493187233dc2ac8ceb0356339c10881c1059e081c8f08ccd1a063034637812505c607ac5bb843915ad06ae2ac8ceb0096324c186836d035617d418b8cf7092612440db85790b6e31bc0f582391356201c4cb45598096324c2fa831719ee30e42498491092a134426182610ab206dc0da85790b6e31bc0f589970476303404f802100a62ebc0be8c5c8ab309847c64317892612442d685950af10c0661f802f18290b062db825d03ba0054326429181e22f32141c04b1926076c16a424d892612448ab41db8926125426784d11f1a0a9412e826105f106ce469899483570de44dd404b8506012c14881f7035606cc0548c550602124c24881b7045617ac32a8b0d0af226ac67b85b7062d06ce1608c54835700ac025808d054e06ac16287c91a0506ae0d981ab05060a440fb80a9044a271432a865b1aed06ce015804b011a0a9c2c381b30f661f7c5b181db04990c064e2865b1a0d0a0e025829103ee02a4290851306020b041418435045215642ad8d070cae2c022acc55919ed194e0158029185915662ad8cfb18aa178c0f88f4c8507012c18082c1052202341538b0d187200a414185591aad0a0e5868cf7050607c462a42838212315477b87b50fae0a0c11881db8466076c6374301860230e22c5c40f156d0c06054851303ee0c041158521086a26fc2adccfb082633ca180c30119e5156662c877b1ded0c06148808d0052042405587990fb602a418089c50ca6341a180cb0d0bd607dc2498491044a06dc2bc85b719ee0c0418bc1eb18dd0c064d582830ca608c4646404b80963332165cd03093633ba148cc39005202343c28cfe8497162c0d941db8926125415282ed19d5012e02582fd18720234153899d03b609e413b8e1104960c5a0edc08d03f2223c3e8827d0595012e61c81db005602340d382a7024a0c042d487cd0fa23d2c3f081ad036607c40f185590ab60a443c682e1009631bc50c8cf68603076c180802b011a0a9c6ac81e318dd0c066c1830119d6076c015808d054e33fc3f28d598ef63c3a3f2c2670b6e07bc7e98bae8f93162c0d9877b9ab21eea2b0c493092245420edc08d0ef631540ed85a90fa21e643e48c3883b736646c18301011a069c1538c3919ce33ac67f8029024a0b3c2db82671a0607740ed804b05c22b5c3f287e30f1a1f3c2b081fc9b3308dc11a8cff11be3032404c5e50b5216943e988090c511dee62a8d8306021dea3c2c7850b511dee04684cf098630e46738c6f19d60b3c1188d99049a16a467d8cff161a1bcc68383770ca61d54397877a9b3300a404687849b0730e404680291b060494014808d054e0a4c2af878503fd360e3f28d598f323e1a686c493091e164439687e895ff02a4289838d0a4210dc2478aff19f516a611b85a898fb124c24a82a298f7102467c4c5d82de251a601c4d1098605fa5c4c48f099a130c1f983f5084a33e2310c6610c412dde2d38dd096cb00ec63e4b2f823208a2586c5ad16192bfe24d841515fd2c3624984910b1e453a585c03d1f512bf638989c895d700d42488495012a2cba55dc53d08692ade2098d468eb313643ac844c91c70d7c6a18364855b0ab475b88e28667059417b42ad855a0cca327cf2306bd09262f282490c9e3d840fe4aa78d9e3ec24a4c6851b3123d607a8b0a885b00ac21648c5812a23d2086c10d118924e60198ff0926b05947e748f986d601ba474c6c71ed50e1e29983868b1b125447443958b1a0e52070c11301c123ce15a881291e3100c7c8462d8b123eb2203c0391b050886110862c814b0294203439f8a7a0e7a0aec9490031026e0ae809a8a1713c428548e989a2300a473c0bf1d190f0627383c0872b00cc1ca48e58b6641bc40048e18d9216cc73c41bb83763ff2072c0070006039478b48df84d24862047c235011e093206fc53d01bd237646e8d9f1ca207d473048dd91ba07a40f58db491bb368c0f68e8a91a723744698d5891bb416c71848d383c6079c74548c98b0e484a463c4fd00f605e2462c10b01fe377245dc2631ee5067e0cf8ea715d5067e4c08945033e262a0fdc2370bca0bf40fd475f8e0a1d9c3af48b782ae00840b1889e8a1301bc04845058a720c547fb44b788b614cc25b84bd0aa6213c7d241e180fa3cd20c2c07d07e5022603285bf2139006645e818511a2233c00c8088803b1afc46e401983c223242b58b0d119a13b4462845f0032235435f801d187622c200ec5330a6a231c55d88d280332c3446284ed0026007c00e80191f9a01c43608013003e007400c8071116222ec28280cf160a22da282c15f075e152475f85090f5614145bb48dd89da1c0c63d48db8d0a12aa46cc47d017e2ada457c491071213e449c471988f218645c444ab8e323fd4859438789c631720b5c76d0026007c0b58fdb029d05ae363876d0aa20e1c27b84ab0a2e1d741ac816a8aeb389c8e882b11a1906162ba8185158622ba2bac1850ae9235e74d82fd1d0115d62ba8ac311b115d60c988b0830b06142b5c8ab11610dee1ad837a8667238c7dd8eb683c3307c4614185983e230c0c288cf0ae2420c85441898bae1bca0c2cc1f118606141c08777119d061660f88c3070e004c00f801d0032)) (q (ReplayFast.packedGroup 6 0x93450e8a691316467450583590d0e299c59489dd06923b722acc407049a2874534831309e61be469d8a5c892329545038b2913b110e620380ad145d10b609c8a2c880f05b40cf896709de09342038193085a25f4707897e885b09343438535116225fc3728899112e214442285530dba115c2df898d0e0a1dbc43a8c6b0cde184c19544078326263a18bc19312fd0c2e0c989888603064c4c842fba05e0c02126c70505f61c1451180ad146a093438586f913220c5c196875106b21d5c1ad829f1422278c1858a7509fe41344d7430b8516060c8cd903917821fb418690470616093c11a88d6862f02b43828a3507021c140568a350ede29c2180c6670b26164480842e38a56145c27b8fd90dea16b479f42cb8eae0e02126c70513f5072e0088080815b02b40d6c9f5033225ea028c0510b4e08ec0e540ad815a0c54382836b064e06b43a88ed6835b06b4056870506d60c9c1264281857e262a126c3151d9509061458ec6847f25fc0cc8a1c84330dac0cf41bd9ede40420d6c32d0e0a0dac1938b988357010c7d541a98e1613fc0b7c1651fbe335c0bd413f9ca6095474d40ad8e0a380c4c8404b8a4615440b284ff2146174470985af1f3900be1878a2280530c444f4400b801606a41268377180e067a005c219054e002c0568653037a06b43de88430f1e1ee43d081ab091e00a469a8c3f1a7200bc2c385e10bfe3d3420484131a5a0b8c6988bd10b4a170c1df913521de34f45da868502de04fa014c1a9005206ac153800b015a194c0de81ad0f6a1f5c0258c93063a0dc426785230ec6134411f824115d22b2456c825b068e0be45694241848233fa11fc281047e0904611402f9a6a34e46948587005d08660258c93001606a410c8994835302b40d5804b1926124c24884cd099e0b2c2f781a906020b545b685bd062d0c0616582a7001602b432981bd035a1ed43eb87bb0f32012c64984071a160c047b4822f1e75101e16581ab0096324c203822f047e090479d8c22880f0a9c00580ad0ca606f40d687b50fae2e647c743a3959e0d4c53d43178af2165c16f41a98596093405681a90b1e0b7c249848f0fd10b2e00580ad01520c5a126c00b015a02a412682cb062f08b44ca42cb849a0a9c00580ad0ca606f40258c93035a1ed43eb87bb0f3234947d18c2906e63cec1178f8e849b0a9c00580ad0ca606f40d687bd10861e3c0d5804b1926265410c831d05960932171c59307450b2e2478d7d1aee161c2f0802f0c02354c20484130b260e8c6af424d8a46133c3ad848f0cce35b46be8d770b02169443385e10c02170c5738af315be2f5457c41bd815a31520d4c72b05bd02b60d5800b015a06f40d4804b1926265410a824d135626b4333877706e6267a126c48f1a36347c68b85e10b4a15f42e18861108e00bc3008c7b1a1d06a6005804b1926265410a8cfb001626540db81a90db2123c24986b3134e26bc3428d02835306ac056804b1926002c4ca82150a2606f4291848f0e221cfc34182c919fe33dc66681a9134e26ac45986690e82115c4d48675047314c46a441db988a35cc24d8d46837b012c6498211005102b600589ab015202b414181bd0b16076c6a086631aa5076e05482830b1610546ad86631aed06f60548513015a148414184370016268a056c04b192608542ca8f7c80532654005c04b1926002c0f48029037a085405641bd8016078c62a40298016078c62a800b03d607a40d5804b192602a42908491092a144c61c8cff19f62ebc67b8029047a00e40588283086e33bc2c28415005e275c43682010f3200847d18053181902b68f18bae811717bc10a859b1ef5002e0058c6e805f178420a8600801706ac0258c93054e123c61c8029001606f45a885b303b631540f78baf23fa33ec409802f0f76308c6a58799011603c420a80ac805f123c8fe82a70b0e204c2f087bb0f7a1e643c78601082a00bc60c41db892612440ed41bd801631540f88cf6824b26dc4e5835312ed002e00581250096324c0de824d1872339c1088f4f1a062bfc6774125859e339a005c04b192606f461c81ab001604942cf8ac705962eba092c30d049a148c24984910a261cfc0928579158e0b2c5e18bbf178e08e438982031eee278c1218b9a8597124424a8039245904962898523061a1cfc0548521091e16840db8437138227244df8d1509361c4c6a3404d8e2635a2005c24d03ea013401480a90592333467b81a9024a2d441418c0d001633ba026c2cb1a05002e045804d1f460e1400542cb8a26148c186873f015214842478cf7050610dc6778cfb05961c4c20a8b7c85071484247851319f23d5c1ef8434849b124c24885ef0b3615e20dec5b3037a07d467b41bd837a2eba11cc48f1e9e270424d8bb8837b012c64980390922125402b8021013e3034078804b1926159401c81bd0922125402b8021040208542d981ab19fe090c48589df0cd211fc603840683b717bc84941c18b6e09747e941ab8096324c45d81c1061a076c11c81ab015209341168282849b2c3416f85610b6e31340f88c7e847306ac32982a7181a3e8c3cb8f4b1e1e31520edc1ab0ca6012c64985f503b6078c15381ad0f761e647d18c0c83b702a46008fa30f2e1e240ed8c5b040f07ac5bb41db861a148c2898b0d049a08b439f8c5f15fa318a0e0c1ab0096324c15381c118aa) (ReplayFast.packedGroup 6 0x1dd481b90270f660594802905f070205dc60288e505ee26d415d859122c51ece3ba903706421eca3d1c5690f451ee615d89b48f67409c3d6c78513291ea638082e68f43391c1588eee8f2f3f244b8811a8f1b39d41218df8894716cc25147859c8e1e144008e9103c639923c5ce470f0b45246de477b87120e2c22680188ea3116c4c3417180ce04e40b84741832625d238ec78b02351c5631f8019100d19363268b11151e0d2c55e470d823a22ec335470b8476393a380c77515811be62478d3285371b3c14d80208dc3256c4c4819314b90a6e14d86808ca7194c4c946b589fe41d47f288c1041919d60ba8fa9168119b600b800d02ad194e0c989648c9b2c44552403d807a00fc2ba463d89f218f2166c58b01d106e60dc82cd17a518f629f8fbf1c723f8a258c53f096117462b48cd68b4b2064723459f8b7616bc469458f9c6a38641578e7e8b17003c8eb42bb9dde38a415d8e468ab73b7471182bb1c8115661a5834d12f1143627f902a89d3043c07b8b2489931db45dd83c2888b16cc7e9844489230d6449a444582ca437c79985da87c7052c0bb43a38a820f8a1bfc37f0746248a21cc04319ae15a40df416782ce4072203c2d9135d0f0e363804b0eb90e8e6058a8086ff241c0cb89a886f724ac1d18ac4869f14f427b9010862f3a2c0f78e4285b325d44ce82d9135106ee27c81ba85b326ac4cd834f05b2269c4d6815f0a9a1b0434281930332251c4cf8c0b120e0c5c82b89a1070e268c23e837b1d7e031c08f80bf13290dee271848d0f521eac797884509820f0c1cd4317920e1c4418b88b50d0a138c29a816302c20dfc0bb8137028e32ac0108ff3112e0dea1bfc16102c6136c48388b50a6a208c03e837b13422264428837e85b314d41a28711135a06640c98c0b062e13b44cf8947120e13e40a5912902f605dc4d084db02c2208c1bf88491ffe439c4d8876f05b10dfe2a991f908ae24044d2437b8dfa46cc38a830d0bfa0e0c1bc89950ede0da460e850c869f0d3c4cd42db863a0dea16ccb79132906ee16c82db063a06ea1a7c34f133a26a44d58777070614d41a281830dfa0c340c98947132a0c744cc8ca312061a0c5a289b0869f26a40cc899e862f0c5c4cc899d1336383c4d7431795a22b5457a8add15010bee30c88d9017e11f4473822b1eae2e1c55d42458ede19ac33786350f39066e3428386832b3b647388edb1bca0914437418f832a0bec0cd819d031e2aaa0c2c091030a067a0cdc19503360bea0c2c4d90992061207ac0f511ea0c5c1a1834f15390c5e3808a96860f09dc1ba42fb832a23f448942e985922c7a171c585005a0e42165c5510a9e192a15ec6930d01095e2a08434849b14f486a41a984b6046a0b4c4e91a75059e38586d302ce095c2db81dd002e05a4814416b90ee335c15641598e161c3480491b6815b313c7c986e0809709340b5804b015a27a44a88a1d143e22f43858159144222145b8415982b23f344ff416f832e24420acc4ed0d0e1dbc29a86f90d8242dc71788951106115c1868ff50e2a17f41bf87570cd502b6025824d0e16149c056816f053e06a40ac82cb057a0b8c4be8a0f032e1a1c372890f112e21144db80491406386c4cd42e38a6a151c18985270df20a2c707898f14de060c1a28307032e1fec48e87af1d7e031c1748a57019e27841ad863d1d92334c21f883e82b30e2400c88cf1162056445542cb8eda13fc5b8870b0c8622144ef89ab209a283215eca691d46262a0d4c16b12be012c0b580ad12ba09340b7894f1c1e25843b6828b0a6a22b438583130df222145af894b068606a44a28183060e1fd4448871c835305bc0b5894f009602b44ae824d1c1e25843b682ca82df012c0b5835902de322c4af416f80960d64369816505ea0a240b784f909fa131c1c0876f0e9e06a4170824d015a0c4c3828527131a299c52f8b03147e060c29a881d0ffa115c22f8349089a1242056c04b13ee1dbc0568f9f13cd02b602580ad13f227dc4cc816b129a0b8c15e89cc85c7012c45c89f5049a1b043b7870d0df2145c1ad863d22de46dc1bf84c905f60c344f9868511290af64fc897b189e1fac5a789b5110201247d789ec82df1c2c1ac816e815b012c0b5894d11721c2c5b8888513ed012e056804b14660906284898080c716ec031404b815a05ac4a988c3057a0904363870b0e0a154414f8a9505c6012a120c2bd015a27ac1268a15062605ac4a98705064e0c5c3ab8fdf04810c5e15e80ad02d6254c4f5824d142a0c4c4618705064e012c120c24114010af6056816b12a627ac1268a150e0a0c9c3a882bd0e1606a414f42bd9fbe2804761898082d705ac0b6819e82d710e4126870b0df211140b58a1d0626156414f82bd0eae0cb44ee8a0b13160a2c0c18ebd060e1fe473f87ef12dd0af62ac8407087205ac50e876d0d8e09342a88b8f119a282c17182bd14b905ae18b816b0ab3101c1ac876d070105ae21c824d080e05ac15e830b832625f20b5c76d0d8e05b4385830b02d613dc0c9898d110a1bd2222cb59080d10e67da897a880f101c4fa8439080e0934385870514d2262c50e815b233a282c2ac855b1a421ad42c8844514cd15860c78918888b28740c188cd0e16149c3b78b2904ae2774312863b0692294c067818d0f5a20b44e1866d08ae111c2228a3d0e3229222adc439080e))))) (q (q (q (ReplayFast.packedGroup 6 0x33e228bc5171f112c0e0bb819e8a331464891441f883e3eca0f2ce5b1b5a079471f496d92da3b42580cb011df60f2c6e04b01878a0f1c6e2496d9c6e396a2e1ce3f1da207cc6d645a78b4e16042e191ad24191c5e383896d0e2d2bfe4d789e3038a2842411cb1f104622ca57ec5f5196e22fc1074907802a003c04146958d2a3f6213dcaff1c1a09ec13b890695eb2bf457a4aff93a6267c13c89128e172b1451a46f58b5a16d437a4235846a37e41188df6846b08d43854afd821e04046f54671807219c2059cf4905ed02be057800301652bee0cb898c95f3002c5f04af59b1604246d94ae99a46343c24d8c3c95cf3b440fa8dac8f1b1e3411b82351c112b761df83a695ab014c56a4ad387d62b4a56cc199131926964d1845b13492b5e1ef8f5895a7196456947c7881a28e22e2c2310b4e171442187c685c700b420a82e31ea202ca56ac11701012b4e2d690c095a33d6c0554483877e120a567c5fd0e350cee19d8449942a28dc1a38a00884f109c128c44904a2274254cca991e0d2b260378a3286930d244f24aa3930a260c1c789889197232c5514ac7871e285a307ca51071e29121b3c60f06cd109e4e9842714292b16519868513ad2af63428b368bef17dc38748db8d7e1bec46d4a879fde2bec6388a8695772d1c5a5868516992ade53e8062956723847ce4aa5825e4732139c20104e602141364aa19a02418c0ee4a9f88ee324408f4a9789720632285cf930a152a5605f8f0c910f228c3f78886951f1a343458b9495073d2464043998c320e62540d145045929ee29e88ec90cf219c4404821817e3e823bdcf710241158e41090b688a30fe422844538ed6158a0e6c1e5039900be3bd8452805300bc0144a618a723cc252ac4e71a8928260ba8d7088730b1c21c42e3882a0b8a15ec6c50579276e1648c5091d31db447449d98b0238024ebc0b71459037e27c80de925f010449748f188e623c231ac6350c5e18ec00c85789383445431786351c4200647f243dd89fa0f72308c56f1c790ff61fe86108ac71dec5ad433789ae158a09cc139066d1b3e36a84d90d9e43f24d3c0f11b25266e11682250c12083a2a4c99b0a910f4e2a786d507a525be1fd896e93431d9c819445587120e2c22a499b89761d1a4cbc04b1671256e76e8e4105623ae2354c4ff0d52052c7c190a102ee30144ad496f88b243c206fc14901bd23fe31d88fe92b747b437949478c4e3e2c5bd49358b961bca495c1430269113e22780188887139422c8442924700648da45498a92449a481c7f51ffe0c2411b87489203051c0da82d488a3031c22848fd8d963b1247ac06305ed2396100827091af058c039817e91972a7c1c78aa080c7018c26f45d78bae234a433c7eb0fea219a3b0c63b20e5187630e91ee8c871d843218762918337f480b8e6a827f04fc6fe47a1844e1e8411548b5802e05848a148b3844e34ac115456b8d2e05742b548ab846221ba1edc3db1981219e172823106051fb616c8a828fb7187c83f46438e0a1e0a05bc989016e297452f81750fb5091620185fa816f22ac50d8a5f016e1ddc37084ff20ea420c5048a630c8629943e487ec816f298450d8a630dc2297c52e80b7141246744f9886714ca1dbc12240b794c61bf43708a5f016e291c29d8fcd159a299451d834d0d7e13c46238a5c9157245c0cb8a5c912f4714113488f9d320482442c4771909147e03c851e8bdb1b1c37685ec8d9b012c650415982b21b3243ac3571e4902de20480b714b921b63bc8382908f1db41c140b7948e286c05b8a5e8fdb27045bc89f2816f02dc5168199131102de4c480b70fda3f3453247ed908e298c37080b7100e298463881971142245c7fa86e513e61fb44e048078eee201a05bc0b7131109165bc89c0816f2824370884714c602dc530886714ca1f6c3b78a61233a09144f94867868a43940cb88a3114e245c42287af1d7e031c8488a3b1f5e269a05bca09068a1b844238a631196190c53287c921ca065c4f988a71512245c3d7847d1d7e031c05b46439412232c3218b4516e21a5c4ed8f9903aa269c7ca89f2848b09144e0484782ea245c0cb8988819b13fc379817d019a0be2411c00f041d206e45d8668816f047c09080b720a51fb618e87ec903311f430c88d923fa19ba409c07d0bad1a9e27f8ab30d4d203e66b82f6900f13fc83a9082848b11f430c88d9017e0c7411582450e191ff63bb8e1c8ff7012c47f47858f0a234a353c35909fe1db435383c28ff323647b788e688ab115400c47ed809223647ab88e68fd315e430e8d5c81830304407474588f601f474f40d181a21d123f2c42504591f261a681830e061f223edc197122d1f2618989028f7309947bb439590360e523d9c02913d51ea646988dd007232923d0c03f1f5500be18a802e805300a44fd442d885a254a3bacfe50e711b5e23289548c47048401a811e8c2b396470b42af9c4639041578eb886431704176c6c1162506e633b86d682eb414417683210eea1ea481b81750eea1ea41909037037105d61c0832d132a1e2c03c817302ea3ea44178e470f16078c0f88d091cca3ba42cf90791001181e3d08ec085db0c843ba903705da18543038623239e1ee2176c2ed0eea1ecc33387a9064240dc0dc8381207e06ca176c7b30f520c843ba903703720e044da81b305da16923d9c7a90642) (q (ReplayFast.packedGroup 6 0xa6a0ddc14b03750b4611b880880a307ac02840b186f2004e00980b109b90b0e196908501e902c60098323095602c2140c5c1132907663b3870511c61d7a066c959192e255a058c013063e0c8c4dd4013802629ac058801316c502c600989c9063a28d4009c013060229b4058830105021302058c301143a004c18080b1091a033421f84ff02160c3419488cd03b20d8c505898b145e060c5db88a1114e024482387af1512235c1848ebf183a07dc0638bf91dbd0766058832906022334066843f0d9613fc0858a89200a437c0a382d105862ca42868f9721ba2cf43318b1e819b02c4048843f002602c41808365019a282c4ee84ff11ae07648f582d8819b05943658af9019902c621f80b1021512365aa8335155510fe0cf828186020a021f4c34d0df614e40af86c3091a152c21f83e8895706644bb4301860212ac0cc897e89cf25fc0c9895089570c0450a831d13720c0600984ab058a0c04255c0130956202c3be862b09ce042c406853503320cd437e830d12fa05144c786c3114213b444e8515106d20361868199066a263c59690b11311202e2558091002612ac405836309ce18ac0cc8335065225f47f788a710a220343548988901b22c438f845715121fb4742827712f2147c58f480b89ce2b2c31581990956042c194898915961b2c0b284ff200e05fc82b81371692260c87588d9130918ae27384ab0a6a042c4dd88c313020d340c18509012228cc3548a8913ae138c3158a010d863fbc0af8c3b114e115c3d791050ef518ae4eb84ff02ca1b2c80290df20ae04dc5a48a2721d6236451444e78956067a180c30109570c740858013168e272c18e86fd0a6a0c3425580b1138e13b45a7817709ce2a1c45088a71fea214431588db0aa61a0c53d80b712662f942578cfd07ce05847a7899503760a942b781df11a5139e37e8b4f21623fa405b84fd11b626f444888991ffe2144638871f08d62492255c31d0dfa14d4186851f0162271c35f84ed169e44a44ca89bd0b8212ac273868314f602dc0dd90b117ca12bc0b08cc681630c743bb8807016115763c2855d0f151efe4c98197124105167f790f7141d02c60a287bf016220043c282d88f7f39e437782d11809051627f8a7f028a05da3d6c16502820a5476a47ab92f2065c48546a784d619a234bc3351519145622b85bf1fea2b3c337410b8216299a260cb5314d110fe0af848d030613941d784c119ea1eac21f8ebe8617115c44e4301802628da085cad902150b160cc899284331efc4c6415d8616253a085c9c5063a28c2009c10b0432004c0ae88cd0d2e145210cc01314cd042e009810b14d103360b288fd058a0332009c3010d8e086427f801315b2057210cc21902b90c060ae810b16b50b3e4c88197123d0576405815d063a26cc5a282cf0eda1a9c3d68b7082bb28c4405830109fe1b1c009c76b041a400c168801312d2057434b401380261a5a405cb47033d0dd624784f700c50c060858a32833b25140ce890485030c744e142418602258a085c88510160904140810b061a277453589a9143a09dc1988375101a3fd453090b114b9202e14082410db226cc085830d13ba282c4d480f5060e202c3f58c4f1315221614082410a2b2e844ae42f3917608a2140c28116c60902140c10b0db226cc2a8830d0482067c284897912fe0cc4140897d21622624530889b10220c1c4ba428192f225fc198830d05c21b041af82f31312123c27c82d900c241da120c6d90481042e36c810b136614244c8410b96ea2d2c4d98241050214d4186897f0dfa0244085897d0d820bcc44a89890d06052c27c88ed202a145416c8985131a22144c3845b162616fc2e0888c82170c34369816506ba42c457c81e112ea26244c185c102152dd615f8241936609025b7c47d20792d8e0cc899096bf28cc5348b5b8332263a446c88d13052d4e1408a2e9697067c4d9c30d063a2d1c4e489c3138e26e437e8b4f138a1dbc7e68b5302ee26dc4ca8b4b13652d66612897694f71a0c3428a7a82df25fc0b78a1c969f04dc0a58b91016d2d2e4b891de94f729ec05b4b47863a0b9a5a0cc430c9215948c349a7934e363259cc6fb0e06288a59bd04706110f6e0b283db05ed13860c18a1485e71a1429c84e105e646ca594d22d01650c263818308826b050409a427384e6008258fd1b50ef52c763468edc9623060c5d14abd94ee28841a6898e82172af446d40ef821603bc58e410b821603ec0828d84951b0d341a58a8c81ff03fc082810b1b11141e381850681ff368c07f8dd6950722fc5414b018d82433a57cc2c305e92bd61a98c86821b04346d381071b0d2b9e07e81091b09040e0818dca95ab0d5464348db8a7234da273c4e711b5085610a8f4e95a7415c0cf478d96021e32464c21520b91bb677d81f11c91136626384d90dd923065b78b7516fe11645c1429d82620a723c6cf011b860f2477c444fa15a1a0478f438b91821e34464438987120e2c22748c19182373a464cdfd01e63a52460cdd901fa37aa3c6c10901e2381a3accaf91961181657a8da51bb2040c74a43b7889a1d641db91548c071e34460455795ce3a0a244c6030aae1812034c75b16ba410202cc3bf0911009e01380691191015602a8058848f08ec7b38206846b08d4123448780722c7a1dcc03915a60fac243808115aa0ee2357cf6f0d5e) (ReplayFast.packedGroup 6 0x59400e898b123229b44ee818321ce032445387af031a12e464389f5216202dc41986b1026e17040bd84fd147900761ab8359065a059429a8279032e25e44c9801d21ee11a4231846b114226344c2898713063fd430c875109fa23c423686e502f62a4c70a897a84f313b41ab8359065a05944908347216202dc41986b1026e17040bd84fd122903ee0b781b106860b3c13c821d1c5603ec4c58993231a25ea07dc18306a6246453689f5069a31c4453882f190e1ebc07d8a9686a7065c45a427986a6262c4828979132614d413c834b003a11a4231846b020e26144c389830ea2376a1a9c3531232277432682791d090d4e0588197068f1fa448542cf859e29aa1a1c1b11f3e1dbc0ddc71914cd06c60d887ed036225f40d8898f036206ec4c8897f0d821bf41a1832d06b624144c5899309da383c29a883714aa22744bd85c1016e11a44c1814b1fae26121a1c97f0d8238ac1bc8343131a2c1444d83468687240448641bb836226440d8897f120a06ec1b48979131a1dbc29c41bb8162221c70789cd068622120d8c4070ec206c435a8b0502de142c3f988cd141629ac5368b3302be3fbc52a83531146229c05b82890fde1ebc0a58be505aa06ec28a82eb1d7e058c0b081b70d3a00840e180c70e2a2392285c4ed032e247c48789210a1620747f786ff94aa0d4c45180b7051221146f181ba8d6b1ad43f98e2b16f20d6c3bc41b18ec206c41b480b10dfd06c60d8876f16f2203474841b1923606c40cb8a1c8363065c0d841bd85b206f23f5c66d02ed1d8648e819714d11d4667e8cdb08d91ac635f86851f7a439a0b4c6fd062605a20dac013001e06d405d899a8363262c50589dd0d621fc43f587af11023afc7d780c7019e299c51e876114a501a60c988b10a6a25e41a181c516021fc43f588511102154c7d78fe7131a260c05b876f00d206c43a8898486fb25144b0887506b60df44af4875929e22b44a588750fe21fac3d788811d7e3ebc067895f12aa06c44ac4897912e238c4b489f5124a282a4b4c8e3129b064c4be89931e3a25ea45bc241116e259c189868721a2194a1a3c9f5068e29b2499c7f30d4a13b48c9894d1266224c50846a594ea4764352494d8d8213b4499889314f246844c8493393fa25ec67889ec924b3c745364901923e246444989108f7f25144aa834d0f7d238e4b28945129a1f244a74875929e313c4a5480d90ea20321a3c34722ee12e464348b792ca46344a648b59242247448890012316243244dc5351136279c4fc89fd164613b41a391ab022220ba44dc89b141e464c449489b9c1e0a2c352489794f228444fd8f1d12c51a963528a76912b28845118a2513d2223634390d08fd324841a587e8910f246450589dd1016221613c81c51caa3d147e58fc91cda3a941278dfe90eb207413c89d113c627344bc919d13c1207648f8905123a24448ce890c901b243c13c89ce8fd3247c490891d0fd22432405ca0b13ba0d0c50e480994d6287418989f48fe7262c5358a0b143a27d48ce8a688fcb29d440e8a208f6f259c4a64577808a15da3d5c19714cd1a964c78353141d158621187e48a171edc482435382be0d4c810904486a3309c2858993128a25e41a889908a171eac329850b0326252a285c80d0326253a1a8c97d20d60d443f990e486f70dec285898f132625e44c8897b12fa13b4352437b86f62022285c80b10ea29d42b08a7100921fe4285487590ea27844e789cd09da2bd243ac355101a283c3f489e6901b057c44390449017284c4fe8a7913ca29dc34384ed189e3e4c85b4809936226b44d789990fd313b464347bf89e2422a285c50b131e25ec4c88983130a464c3df450b8fd2284453a918f13c6290c28590428fd31fa437d8809141e273c4f384ed15a920267fc86c3114621143f7904313c23ebc4ea47e9942627f453b8a4514a21b043dfc46516411eae0c989628dff15844c589dd14d61ac453687ef11461bfa2b0c56109da1efc3d582cf0fd2321a3bfc77f14d11fa61a891888eff24740cb898e8e33263435ac19712351ac6505898b189e27722b0c97b032e24320cec19d0efe15844ae419d833a262a352c351190d0a8615082ac81c3038408c83891839018e1ac804b00c62f622ebc0d3016a08045fc406389221b4c2a88165159a3304322806285e702fc30c88d916de2a547b782f28b3f1dbc366418989ee1b2c0b288fd20be04bc7e090630311072e53e8ab70b3e175a00bc01703951a561ad83c28ceb004c3f442d999c2121c0bb41dd86d202c200fc4ff11ae059472586cb200a006c008801f025e21d405982d903b918f623291f68c6f1b2c3524635912e08b2318c5c1188100360068017087d18ae6708f6f0086474a309c32b0705184631b86310ee90f0e3b683c28b4f0cac1bc40698c3212a438c869d0d62149c5c3863500d115de7ac8a808a97004c2b381b70c262ad20eacfcb03aa199a29cc2791d21079e0f385a6848f07ac123451580262402060c0130181137681a863c89831b1434a448d80263d8a16ec01305b90b7e00982de85af004c16b42d580260b52195c01306550c960098324864f004c19342bd8e0e0af2222c0131ef110fe45b814e8217042c659409b8026026a194c49511690c8e01b8674863f1dc435a431d888a0752180c6c92135059e1ac816685b31b24308429b8aee))) (q (q (ReplayFast.packedGroup 6 0x42c59c8189031743d44538851026627ec4f6863d13dd04ce59c8133135e0d4c4ce41898ff223444f08a41149a414c4a388c514ae11dc3bd413389da321c41b85c11485042e53c89fd14ee28945228a510a6a4194796863c81bf00741bc832d003232543fc804902ea01a603489fb13da27e40cd89ee80d301a406f87e51482119452640df89c6321c3458a43070e293a034ca4514a22a3c1c3401f803a006464a817506f500665338219003a006456087730092007c5378b73131a287c6108ce8803f0064560876914e500665338a7100d2004c4fb821901be01a4009801d159a0064802801f01f60ddc47e85d1031103ee36581651566420428640198032287c085877907020cb407d410b803229ca07dc35314dd037e00c806900260c3406f8a79132228445118b1113f5037e034801301be27da038c407068601c4470878481bf118c00cca7114ce006410c40ad8d061a3413c40859dc222ac73240638f0a25c43c5401980d2004c025801d00c61db434a911309fe23a45a28b7111ae1bd4409817702fe136c0b08f9b1f020d0c36f8afd07de17b423a822900323072038c347080d018e03480130096154400e807106b21b34498849117b231f403184f9010a02ec05f80b50a861a2405681d1189204cc01040ad802616dc1fb8fd30fd502160348013003a01c44988c7d00c613e435b80b700960d645ec849100920c340428269023e115c0568a690bb6004c35b86ad131630840c540ad8bb61c7c4258ff501f6308446d86850dfa062c4bf4085803a16dc46f8fd3023501c600e807101be01a40098049015a23ac1ad804b0bb6101c0428137021602dc27c81430292072a042c177180a01cc3b18645010a23042408ee31cbe07ac74440df803a012403485db01be0ddc2038e911dd207ac0fa84b881bf01a4009804b1726007402485db080e234c3d4844504223d64056880b032902b603480130d6a27da038c01d00e22c6400c835b009201a4009804b0bb6101c0568137021602dc27c80df0286072e46b91b504e5042e03480130fe601a4009830d13ee1a7441a86fd144102b605f801302ee30140398763010a234c3d482111ede09b408b843280e3007405f804900d2004c02584070f2e176c46987a911ba084416c8f6f00f210cc0df845708e215942b38649015a02dc03883770eb6301409b87f311f629ba038c0690026012c3b1843d00e102b629e900e80e302dc0388e6f0fe623ec4f040718d0a29ba034c46704c201a408584970296050c0a481cb003a087427f88d707061db418e80ad016a307403890a511aa22f445887c9117102b600e8379015a046a0e5c2610216050c0a5848f092e01a427f801d11ae0e0c3b6837906d21b2c0b2912b159a038466f811f059e102429e839f08e218ac32581cb0ac20d3c7e088f5125a35341ca8c60859f12042a788f519ae10e464d410b94ce0b3c034826107d22ce4185810b14e10c2e00e82cf0a3e01a45448379065a0e0c3b6821d061602da18ec0db1245042e00e851f1512009405b84ff11ae0de419683830eda0da43658165225624f4566806501c2008408584570ef64644648843911ea028446085131ee9042e012893d02ca1b2c27f84e30a62235c09b871f113a2124425884d097a1fd4797881f12e61a0c37985bf063a0f4417b8a1713060b1c08543e980d20e0c3b68a72859f02dc1308137003a01a41c1876d003e0fa41678a6a87d31db45398b3908da287c47b89f684c30984233437d929a139a130c37d00d21aa4130437d94ce0df410c438992b2064c4c3437d816e00741bc832d00d20e0c3b69129200a0df4533853109c629cc59c8a0d149628fc3618c4686fb01a400e83830eda0de4802836906fa147c8948a89016e0cb41858a6d14d6262c4668a0b143a28f458f84e507d211c4529430b803a14c42718a731672283446786c306162c7a1bec0b704c208641be416992ce05a4273437d94d6257450e816913e90986034801d07061db41bc84ff200a2f4c0bb817b06d20584056811902260e243bd40ad9662080412f826108aa414a034c86d015a01a48f4410b85b60b5c60e8289044a07dc65d406994ce02b412086e5021602b4629815d0dca101c27684e700d20df2056c6e518a629bc538898d003a042c0248025015a123c27c8061080e30842ed8a0d21d2277a056c01d0216012405b8685141a28fc4ef80ad080d1b961c18779193227dc3f986b594de1a765068a1f1c1e29c229ccf9920620a7a154cdab0552366a28ad0ad238106f627c81bc827314c409c450b92fa3e544bf401d8a160074380898c8a17142c00e87010f55142e00e87011235132637e88f6897339944b88dbc82032c9c4d380f70202374a236c77714e1118e5068a1f131a1f24539437f8ede2de21a9c8730dc90b6e16f812f05ad0b3e505898b14da28743e489f484f33f6405b41bb8dde237424388d283630b6c0258b0682df208c55a401d833a0dfc00e816f100e06ea0b7c2cf003a13fc0b781b1002609e43bb9075068f15741a1c4ff05b21bbc3788fd114fd09e65338343002609e48ee4343921e065c4be427995f6241449087c9121906c600e8b9d037505be00e84ff212e13243b6835b209205bc00982d90f0905be423801d86fe00743bf40fb8fca27e2064c895143900760d880fb059e0cb41ac816f06ae) (ReplayFast.packedGroup 6 0x5d40128991144628441a28a75003601241bf8a4314f243dc06488a2804b00640388fcd003a018c8ed84ed0a6a006c0098379043a0cb432986fb0d7e439c44e88a1114e2144056802505f6260c31e8984804b007400c8fcd0ca61bec29a84ed0d7e227487388a1114e214405688b108ae006c009821d036a152c01280b1130a325c4c388bf07621b3c7a48bab14aa02da056c457003a0064273801b002608740c98ac3017a0bec05640bd803a006400d8013043a06d42a584ed0162255c2058c97016e0e243678a828163006c0098019003a02fc7d088d90c322a5411583e71035018e00c80711f9a007429a801b0026012485880b1043a0bec05b832d09c602f453b898f144229040318a4d21d60e3c4268465026e207c61d8177097a438a05ec4e30a6a1a1405e86fb0d7e1ac48738b8d113a2284797849d078a1f1a05eca45070e2942038c01b00e2037c00e801902ea476c329801306f20cb41b4815d09ce101c87388a710a2228c3f787a5108a1bec276801b0032007484f90b714aa1a0c05b80bd232a026c42e8b00817b13b43df80bd0952033206fc01906fe006a038c01d003214d400d804906fe02c41b4832d01be01c4510898f141e29040a286c309d6229c61d885108be018c2508a5680e3037c37d801b003a02c4196801906fe0da40ba80490a6a13b435f90e7113a228c422840700e23ebc070898280e3280c038845f0942281a070c6ff21cd037e00d801d016200641bf836902ea012429a8a1314ee2914276810b0aa62134064c8451f5e101a056c6d712ad01c65078a03140a13b48c98c4680c7290431e8a4c803701c44fa801900c6006c3fe80190036018c038869502662e72041c4770c7e036c3358223023d018e03889f500e226a400c801d00e205d4535801900361ddc06f86cb015a01c450e86fd003a006400d877700c601c44ae80df22d228f4033898b02b628740c18fcd14da05d440489dd0c9a1b2c7ea80c90a9e11dc0708a4901060bbc1ba8171016d020e00e801b00322e743bb80df0d9645a403181bb003e1bac0419067088a048a041c58d03063f447ae91e7010600443118f47018e18542c7818d04623d92070c01d003211dc05f8fa10c32093440c40c9947a262c4ee8019003a294c0648a49017e3e8454a890708c1037e03889f500e226a4038801d003205d4535807101be0384099c30d143a282c4c58b1114d9038600d8b9d0031037e038801900361ddc3fd83c30d8e40fc05680df1f32007a06fc9dd135227d450e8f95141501c600e801902ea01c412080190036037c03886950ffa0382085c46514b503861be88e312a101c600e801902ea006c3bb80df0ffa01c206fc063003a00640ba824100c61edc29a801900361ddc07086cb01be018c056813302161d02099c94b12a225144b2835506261bf48d981831122039c3fa8fff061245943a484bf049e0632085c01900361ddc07086cb015a14d48b480df00c6042c458894512fe260c0b484ef062646cc0338d071a1202dc44c8dbd09ee13044288f5d20ea31dc31e91f50106261422b9100821700643bb8e910a6a2e747ea830d065a194c27381931fba1bec0c1894b12062242070c01d003205d4031835101bf007400c801b0eee05d43fd83c302ce1b1c31d903f080e457c0dd865901be2bfc521904b14b1037e03187b70032007400d87770ff605d40b38407078640fc3638063015a007c7cc80df0a1625e206fc01f1f32064c4a589511f2a253a031c01d0032006c3bb81750686201c0318406819311643a68627097e111a00dc0c90036007400c817514d627d4534808500d21a1c536915311023ffc50e8c711315032607091db01c2006c06f801d003205d4034821d061a22dc06440e18036037c1ab801d003205d4034804902ca0de41c0830d01c229d44fc8abd11a2175c44f801d003205d435b8b1d016d038607089af133225d44ce89b1069a0d4a070c0c901c227ec53c8991069a04ca070c4ed0a6a038435f889312f627b461d846508be27bc25089f081c327f452290650d0e3e9a06fc01d003205d400d8069080e1a9427680df112e012449940df944627a44ff8a2515ea25fa034c0190ede06c200dc01b003a00640ba8a6b13ea29a44ee80691f9a29b40428c8706962872042ca69003a13cc278895d009228f2034c01b003a00640ba87f2803f398c74781e303d207ac7228dbb1fa23b9a00dc01d003205d400f801b0482194c8ed84e70ab20d4c7db401f803a00640ba876f02ce101c00f80631d221114108821f1ede37a47398eed03aa021200fcc950031006e00e801902ea012400f80df0312059400d84f920be47c446b912b02862a84196837705e6042c59c818b11a2278452680e108822a7c52b401b81be00740c4801f061a012400c8175016e01a41798377003501a60ca80688037059400e8019017e3e8446c807900e63d5c1d48aa1003634ba0cac0c90ab20d244c9418981be007c186801d009200640ba84071266032206fc01f003a00640ba85511f9a1dbc6458407065a037c05b848f09f20184031882f1cca1114108821f1ede37a47398eed11563b8206fc01d00320bcc0248175092e1adc7b680631dde037c222869913ce1e5c8ef40df892e3bbc770868d1efd007e00f80df003a0de41968019192a1fe40248175016e13e482f912b0286)) (q (ReplayFast.packedGroup 6 0x1834034430b8c1601a2109c21300d1085e10b8068842308440344203840601a2100c20100d1081610280688613182403442fb8c3201a2114c22900d10bce30d8068836f06dc0344225844a01a205ac0b500d102ee05d806885df0e8c03442e78c3e01a2067c0cf00d10b3e7ff8548817f02fc03440fb82ca401482b80fa85970d7480e42b5817a299c4c6819914610ace11186f280d7060c03542818bea064a13cc6cb039a0be2067c0cf0a29037606780dc8173033c05c4273819e19d2136c0cf0c2109a60678b1e84c3033c227424f819e1c5a126c0cf076d091e06791ca8167033c059422d819e1872115c0cf0ee9089e067831e8447033c80f4159819e056210fc0cf154d0876067843e8437033c8554219819e32420fec0cf0d3507be067833683db033c6f041dd819e0ff20ebc0cf0db507560678c1c839b033c7a441cb819e440a04ec0cf0139072606791ba8377033c32041b5819e227a0d9c0cf215906c60679052835f033c7f2414d819e05320d1c0cf2081066e067901a832b033c78f4193819e15e2010c0cf0041062e0a78153008a3f8a0c4c22d00d105d634b8b1b155905c65848b6a80330064193416998aa340c1588ccc82cf05940cf415d89fe1bca0adccb5218630d20a2ce251d760acc7754133894a150a092c61700d1042e8c0806882130c3c7f08bb081cb089c034401980320caa070c07302ee003606780150019037e19f90e6819f307c05e88c2819b13ac8e340c98f6201a205ec01900d102de1158068816302c45458b1506822c3a058c0b1067a2bc2058caa9067e2a72056c28b061e1a2c1e088670ac502962768b3481371afc827408588ca4362038c6bf18e2228c4228bea80d70d3428390f680d301a40358511137601c4092406b92ee01ac26289ba80e3006c4e1406b80d601a419685a680d725dc4e18069065a475441c4069938a01a44e380710eee01ac0ba861280d301c40358175139201a404289cb21ce228c42282e71386006c4db84ed00d605d44e49023136a29ec85b408580d601c40ba876f0c2501a64df86d900e2270c00d89b700d605d44e48535132a0b9c55c8069137901c64e184ab137501b629a8c6880d7242449389c280d31194190406387b20f9426f4049915e0004024898d115e0004024903b1d5228c2024c70520761d9c61981d9134218bc19286170d55007636a856f101d0006000816509f240d429f848f003a16ec2db81d303ae16cc2a881bd1cfa0124256814300c60d94550406380322652024c72d0e66199c65e401d82ca1b542b7903505ee335c82f400182ca13e4247800109ba007402485af036501260b2848f09f2007442b8994803b1b540e98ab71329000636a856f02ca13e481a853f091e000400e84ad0e7e335c28e85bb05ed0076024855100321b540b2801d05ea0bdc0e98364809313e40b2848f0b761b5417b8fc11fd1009601280f101fa379a012ce0502123732000d0350a7e06f4000401d9f82417a000c61f0c2e006436a801d02ca13e429f848f0002086c012900f00c62e2a012c0010c3e185c36a8571003a059427c816d0a7e123c3958727004a025c6c084df10e20eec0a18c1d1e29009610d85a305c2349c6338ccb194e00946bf82370bca01242d98c8f03c6072443187c10f8a30ac3da8f5f0f2615140d181fd17963554001800717160efc03640499afe134c36a85bd1ade074c0f8892c804b332c63385a3059648742db822f1ade01ac64785810392073407287c117963fb43da8545035e30ac1878246800314fc00e861f044a01a439380250e56185c27c848f02ca0f4c0b684970092121424080eb00fa0efc6338bfd19962f2c0f7800112721e446aa87b5195e27646b740698c3e185c00c86d502ca13e429f848f095a403c2bb80639b02147439d89352019012627c848f02ca0f4c00e90350a7e1cac393802509a6332c6b08d2718ce2ff446081090092312c15a89f6809313e425390bb1235009627c848f02ca0f4c05286d50ae2360426f852d10e20eec0519068803b14fc0b28c368037006c00c804902ea271200dc01b0032272200dc01d1f9a012400e8025016e138c00c89cb00c6004c4bb89b900362b345ce89bd138e1a141408bb280c70064388801d136a0cac4dc8313173a018a024c01916b1009600c802521620b9a012c049004a00642cf89b9136a271c4e58353069a25da031c9b5138e22344e54049804a1c4400c832b1965009600c82e7100e007600c89c4803700644bb887d0033009400e801902ea29ac00d801300322e74012801900c63f34536801d0036262c466801314d2021450e8183069a43dc45088a70f5e01244ae815b031a031c10e8a9513ba152c0da8a49019e102c52980b708ee1b3c5418a3d0c6226a2024c0250032018c7e68a6d003a006c4c58a1d069a29a487b88a11e5e004c02490b1043a28f417d80b712922922031c01b002600645ce80251316282c00d801d003205d45348a1d068a018c0348a6d21ca228c3d287ef00e22574477809b160204dc66181ed080d01c60318069004a2874534898b14160d14536808501c2006a031c01b01be0772012c01b002600645ce8025003a00640ba8a23132229d400d801300c63f3453c8c71114e064c4288963009242c410e8a43016e0bec38f8465149d018e012801d003205d4120801d0032) (ReplayFast.packedGroup 6 0x133426183f307de2e7c07c894301ee2ffc04a8c3102bb07a457b410f892a1334261807507e60fbc07c8a6718260902062c0c101890136053807f002603041df8521091e125405e8221042606dc07f8aeb00ea245c06790f3021e0fac0268151980e19c2026cc93099a133c02685bd0d21013632d8d77009a30a2087c5230a42124c24784cd09860fb40eb85fb0cae043c6af407580ea075207fc0bd1826067a067caf304fa2da2053c07f019e03fc0ad80a700162fda07fc0ff091e275c50d831114c6049452f411780162f7207fc0130eb1029e0ad800b014d033e03f80c10026148c289873f091e033c5238a6301fe2fc40058cbe81ff03fc20a8d4f0e26343a07fcbe10e262fda067c07f01fe029c067807e81ff2fdc067c00b02b5029e5e7849b17d101fe03f80cf007213342618fd107da03fc10880a7055e301c0ce40a78a4a148424a8075022e029c01040ff819e121c0678039194a01fc157815d017a033c01c8495016e0dec03e80770042080413d40cf817a033c0fa807f077e03fc0a840cf898613341f985950926123c28980cf055e339c158824c819f319435c86e90b96033a158cd03057230e20aec48f186a32c40ad8cc5057227ca0a8cbdd19f60b8c67740f98cb21724348407f961600fc26684c300fe2afa061c71314c501fe26684c31fa20fb408c80c1007e030c603807e809b178c2928513011e1f4c3c785ff01f201340f587a68183030415785210a260b0c21b80c1017a13440cf88c7194903062908513058610dc04582e7017a0ac423c847b09a203040a882cd200e067a0a8c48f092a133c26884c302a20b4c0bf83b902ba0b663c18d06859b1e0c664800b17f50b0e24a80b919fa0dea158c5210a2610bc1108430855f010c7d4426f84de0b6c09782ad04890aae29d8a6a851b0b7415582448503052c847426f85be21dc1224267858e335a130c16507b909360d689ea848f197c0c44245835a0d6a07dc56d0ae603ea083c8ff0a4e1dac31d8453089a1364083401d802600720b5c2a702d5086e7f58224841308240724109866a0422037c0bd00dd074e33f85f6806700cc1ce41cb8cf6064a0ddc1eb0b8906be161833a82e3153441d411185e60982083c24d048d04165638a1a820735d467c9125031103ee10d81b30e7903e66418c890e2631ca026c5230a4205c40268d1681e703cc6ef81111be103ce08381051d5d00960128dd71bf603cc74440ed81da36cc07c80fb1b1d03b60768102830b166c1aa40098fbe1f74146828f0012157c0ff4095812a017401041719aca358c29640fb89d22b9a07ac5ad0501038e365815c809f34141588c56804f038c01380f51002013a07ac02700260b6405e83270d3e1ca439687350d42038c27f81f51cf23fec26784d5180a088c1b1833b059a17cc0e5852d1e6e02442fc8403030a0cdc33281711e15013e013801305b202f419387290e5a1cd435080e31f3213fc0fa83590dce013c1af80f519d60abc0b982cd0122415c676833902e613fc19183010a5a0ef40d78b8708960912027c02700260b6405e83270d3e1cb439a86a10d26038c7cc84ff06b206ec1b1833b19d60abc0b982cd009e080c0e9402780260b6405e83270e521cb439a86a101c613fc0b681f514fe300c0bf81771cf2135c0b08163059a28648e6852d01f606ec1b1833b012203ac01340fb83ea2e1c114404f83760d8c19d80fb04dd009e7208edb1b5e344472e804f004d074e0c98d3f0b5d03ee2d681af1a7e17ca071c4ff002602f40b2817d064e1a4c350872d0e521a7c85180bd064e059436581f50026401466b866d0b160ccc17a80cb04b2074c1338b5d0452038c07d8f1482fb3384243817c866319fc3874317878a36ca0aac4ff02a9043e523891708d211745c040f981fa03cc6c340ed81f203b2081cb25021e040a0bac0bd012102c605881750d2e0cc40418a9083eb0dac00c41f3862e07d40f98e3486f702f40cf41f583ea0c5a1bcca2b0106261a1bac9050106244a1b5c12505690da60418a2e82e305c40418a67155e117c558432981062b220f6c0831461038e09286cb0ee213fc31b8227041a39e483a85670e12080c319824501c61a4483d83291e8e0f6a041c19906ea0da41b5801314160c9c365808303da0d94753816511fa0be453387710a1a428c70f80ca83db0dd41b5832706d2282c0c881ed12b9020e1ba836b06d2282c3658327002606444ae816509fe191c82b8a670ee2327483a80831a120ca4725437586ea29a21b4c19906d20d641868a6d162228721bbc14300410da61b581991d4e0dd4534832709fe0b841b5907d06d20d7a1bac8f90c8d0da60dd909886b3004c4fa835900260d6e05e89ea86b30664009897a81db13a459280ed1bb90d5e5358d79145d072e2b683ff03950d562ca866886a72614524819914510af636286c90366065439f41d38d960af417b81d3032505be27f815d1f2e4432034c16f00d10d463a280688107020c034434f967601a205cc0b900d109ce1398068869b18d4034434b8ac201a2134c26900d109861308068869320840344347873201a2116c22d00d10d163d08068868722cc034433f8fb601a219ed19900d103060608068866f2cbc034432b91b201a2192ce1500d10c864738068863f2e2c03441d583aa01a218ec93f00d106560ca8068861f)))) (q (q (q (ReplayFast.packedGroup 6 0x222c4eb85dd10a23f8c84680cd098e28ac0ee8a2882a3045c5178a330b2616442b4856706b2075c1938a27133e1cc480789d70d160e1c2948a2908d60cac489413d86b21a2c24b853107361c7c0d0807f027a116c8fc832b147104f60418aa3210e0de2094ca3b13ae297406681a1148e0cac48b411783da263206ec0dd012103f607e82b4809f013c66740fd8b2a1644009856901fa3c6405e8117064d049e1948974822f0d643b3810f86c60cec4ad40fd8b2216542b480fc81ff02f43c140fd86b2004c14f857481f33a1c74583c91b4503de01080a381463cf2078c0f104be098c32140f18236024206ec329011f0d644c58989131e2d9c4be400b823603bc0058083011d00be06e802e819f346416a8244800319e40e480010d71030e390870e818309bc1508244814f28844ce85c1142d026e16b8244812b1afc11c400b80162502047c00b125101fe005892080eb08242fa85eb01c9015e05e8912809b0c4c50a403183322412005c9051222002c1ac830d03062e8c487401b97c6026a005c37500362462004c00b0e2200242478cf9099e130c05e805705f600c41f3807519c2013203ac0091ede123c02b83ab022e32b2018c00900ae0854649848f19f2124c11684230756133426183f5161a16cc0184057817a067c004848f00ae47f460140578012015c2478cf9092a02e405e80c11711015e0048f6f002602f40058711091e33e42d08521099e144c2618283086a0d3c1f080ff19c21bcc3c1807500ae3b5a03ac493091e1acc6bd40578e2635da005c495091e002c0098009008e055c67c84450a42144c0fa807f0869002e24780090b42124c268800b00ae47f405e808f0d761acc1698074811f002424791fd19f21684291808f05ce0cf464986e91e821f0c34885c90b66339c5d780c31959015e0058009008e123c67c8521092a1334261809507ea029c173825715d6084c05c8c9300ae0ba46738ccd01f232b2053c009091e1334261809507ea33e424a80bd014e02e4060c077033d029e004848f19f21484289834f14e10256005800907c2134405382d30129029e00484951f36002403fc0bd07c2134479a819e80eb3f140cf400b8a46144c053800b0e7e01fc5c4807480ff01fc05384cf09861bcc00585230a261cfc05e848f001233e4290849509a20f8421a80b900ae0be453883470dee19ba005c48f001233e417d852305de02f426180a70756133c379800b1ede0b1c16640a78012130c005849300fe123c8fe8267217e0dea047c21301160a0a03fc49509260a94005c48f001233e429182ef0016022c17d8c9319ce333417e8b568017123c0048cf90a460bbc6738ccd001601d605e848f001233e429084cf0a26130c141834f009b1bcc16c400b8426324c17e8a2280130efc060807f054e004c00582d3058e002402680bd19ce32b46778d03199a1c4c03a8c9304262f7420a8b6115da09f41714075817a0bf45a68ae3063209dc42987fe801301fc00582c705a6004c15383bf0a46124c24585130e221cfc0ca808b0442168c64981a719ce32b46778d03172e33345ee83850b1219cc17e808d005a0c6440187ff0fc2205c43d885b0fbe002414983930d1e17a42f381f9024e04a424c86c10a1e08cc1189094809b01340478c92809b01fc00582c7009a0b840db80bd05a6004c15380c1077e029c6738d0319f6333433982fd00ea0a3c58687e319fe1f3c0fd40a7998a32d46588ca9197e19cc2c482fd044200241478bd7102a1f8c046802d07221f3c20781ff199232e42ef8620809b023c649804d044233ea047c08b19f5013603f80bd00160b1c1698013099a133c26884c303ee0c940268ce717ba32b46778ccd011a00b417e8075161a128c67f8be70b5203c456840759a06123c26784c30de60dcc55d404d8026013426784c30de6123c6738cad1a0633dc6668c6f05fa07ac56d8ae30d0a2b82026c1f7064a2c345ee8cad19de340c6668c6f19fe02341c285890ce617940d287d30b5100c65ee8cad18de2ebc67f808d03d20922005ccad00fe01341648013054e0efc24a80a70016324c0678aeb044201d407b83eb01fa30f46878c111a36344c0188585011e10348a587cc81fb01fc64982c901fa0bf466640fd818233bc6798b2b19f6103449d40f784422bac07b8aeb02a203e466a8cd919ba31b42bf85e3037503e626684cf09a2130c5f382fd11521f343c48cf7040e31ba07bcc3d1a1e345c6688c111a3600c42be808f0bc606ec3e68c730f3e19c40b6813c819f045c03f40c5817a2852005c07f001603145ee40c398de33340f482fd15bd029e26880959e6a0dea026cd03014e01fc026815b002632c4291848f0a26088439f80c3197d013605380c5192600fc03f80130a46133428984c3009a343c11081b70e7e351c2c187131e4221943ef808f18322bac1f78495099a130c575809507e62ee463c80f902b90136053807f00260efc247804d187a2ba431688150fbe033c07b811918261b8207bc495099a130c03a83ee819f01fc009848f099a130c48b80cf07de344c57580fd1821033e2478917018a324c03f8013091e133426180bd044206dc68d80cf011e03e46088aeb07e501362c480a7018a324c01f807f0026148c2898221036e013439f81db09361c4c2f1810f01ee2bac5ff808f0fa61e3c2ff40f7892a) (ReplayFast.packedGroup 6 0x3f4c732400b801a002a059c53f193d002e0688217017a037405988bb00150036070837b004e084400688d3038202ca068c0d101ba084446980e081a30b0406840e1817a09fa06ec37b004e084400640d1802e00643828d430eb61b441bd8027042207d4006855d0cce26aa059c1f5002e0252026c04d146902c62b7856903660bba052c7670e7101ae05e8091033e09fc013806b0026038458181f5002e234c15a866f0cce0cdc12e83f6812f067c013c027002e14340098359041a1bbc3628c0503563c6430340958cce0ad2041c6c300d901fe163878680e30964059403d86d2262a012c40d148d007e31f91f2803b116c22f835306a2009200bc019012e02f40cf801f03ee02f4396801706b20c3401e8a15146e03c400e8ba301c6280201ec01f042e08440fb80bd0e5e1cb400b830d010602544bf8993066a04f43c0898f00e200f4052807f0512115c08f835901621a9c4ad40a5976202944508503166d029e6da92171b35007e05e801f142a0dec396801706b20c34078898101220ca43b280e3146e2e8c500401f86f6025c041801f132501c60d08094803f020c4bf809500e202f43968017003e0594071808306b2263c276801b0122021c05a81b4803f0cd404a8083088a02f400b835912fa0a2c7f780911146229c05f87ef10a20d4c17280cd0386009403e801e812b020c4c54071812e0254038872f045202f40cf813d0e62004c05381bd010604e2053c083131d0256038872f04520dec09e80bd142a025c51b8703145e1cbc398801706b228cc3c086bf012a275c1d08bbd1062115c7ff80d0812b004c0de407186f604f407a87670e5a04dc25680bd06b2025451989d7146e28540388980812b04f407a876706b202540d08a1d14d229b44d4827d021102563968137095a020c4c480dd027a03d404183590276263c397822900263dbc3b3807f06560d643968711002e1a2c0538def1baa37cc2c28f2110d2205c04a89a30b820e4204ac40d071e37c423f860f012a28f2053c04f082a104c20b8eab0d7a3c446cb8e7b0cb611fc418808d1e26029c7ff8bb105a1013e027848881eb02f408b40dd826e1cbc3968013002e0d641bd80dd02de051206ec72d026e0dec25680bd0e5e0d640438091065226044c5897f131e138c3458eb306e2025c4c98b4322a5025e05e8767022d021e4c48083145900964c18083144d007e182827e801b005c05e8097004a024400f819f1a12164409b8013001a03a435c80dd092619dc13087a2803f0064012872903ea005c04b8d090e6a004c0078fa9003d009605e8091012e005c1ac8607025e004c00c81f519ae19fc39b853f02ae00dc043815302ca2a942b785691a1208a401285d908fe1c32078c4e1130103a60a48376812f005c1ac82bb00d702f40358591002619ec14f86b920be067a035c0170b4a0d62033c585082a1804027cf53015d00f619a8bb10fee0c0a00eca37146628540358980802f007400b867b0919005e05e8327003a004c00b8087003a005c0098183025202f4033829f0ade17541ac8767035e0d8c2ad401f812e013a00bc01f0e6200740c18129017a03a4097818f007a005c0bb403d817a04a400e81830e6203a4097818f026200f40bd40e980260a8c2b787a3007a059c0c7817b1e6600dc3ce9012807b13f40c7401f830602f400f87a3159a067a00fc129017a00740c1806706b2004c66b815106f600f40f084ad010617642d98127131e2624345801e809f028c114403d830602f407e401d830604a405e806706b20064397872d0e621c940b4804f003a08a401e809701d2195c3b380f5021e03c46078359007a073456940b186b20d94058895a821f043c1ac40f586b208a401e85751e2a2d7408780f1843e073417b86810b66064a074c0190e4a04a43968731003a1cbc1148183017a019c1ac804f0aea00940ae819e804b004c2ea85db0316056a00ec12900321cb43928731030602f403380f10f02198c0d28681003a00940748192804b0d642d982f101e900760d28681042e0d642ba8025034e064c2d9801d12d6067a0d3c20306c9069610b81a5004a087c101864e804b0d8412f8025023e01fa0d2c35901d2087c07ac1af12b503a61ac804f02d203a42ba40f186b200643968129009e05a42ba87250e62060c05e80670ece03c40d180e98bf20814074852c81e3406407a82170ec6338c80c8359009e05a42ba8013032616c40cf83230bb613f42d780f11a3906560d18762831713f427a8152830702f415a8771064d05b60709007025e07520b3c1310026054414e8165031505761ac803d03dd056e1ac80130ade16bc66b816882a30d642ba801302ce0a72094c013035604a209ec771056904a60098fd1017a2c0a033c0bd00ce173415a40fd81220ca44c0406780ce020c4c7811701fa0d6403385930b2215a42b385bf03ae0c9c3b384b102521f9c440888311163ffc7978851027a29b45d88a1c81fb067c03385930b2215a42b385bf026e03f43c0877d03ae1cc4807835902521f9c0a8888114da2f7c50e4129825229947508a1a82a31f9c82a83a082730d644c9898b178a262207ec0fd033e15a40098cd70da6059417a835d0eaa0c9c0ec811680cf164c2c885690ace0d642df8a33145e13b40a889531462075c1938a27133e1cc43b38067146e1afc37181391112)) (q (ReplayFast.packedGroup 6 0x26240f58036814b038410e8175042602fc070803906f6046403e803703f204ca01fc0a516a2048201cc2b5027200e401f821b014a023c3318b510c4506be27e837a83170f240e64139856a04e432e81af0442062a0d7c0e103e20572099c1db02920f140ae409b813604ca0d5c1af03760f240d5426388fe00da125c2b70495073e2d581ce8403058c0104057876200da018c057006224620d6c201035902f622d8108816f02f405b40f1817a03c2130c0bd0891097605e835284ab02f4385424d817a0d5a11dc0bd16a508d605e8ac4845702f41b34225817a109a103c0bd2019079e05e851a83cb02f457741d5817a28020e9c0bd0ef9069e05e8780833f02f41b2418f817a0d8a096c12d04e1062646e80e082b30c14070406980d21ada082c75702b1002624780091ead03260ba8771024a070434f80c90006041401e81bf090e1c720c1c0bd130105b605e8a3682a701f401b413d87e200da013ca6916b6009a09dc23b033d04ce1208661049904b660787a30b6616540c941298b820382093c13d04aa0792085c0bd145d042605e8a2a806f28f44c18199006d041623b8771024a08ac83d40f58ad601a204dc65d0cbe026a048c15b028a0f1c0e64071817a274a01cc035007200f2028c0bd146900de05e8a26805302f4001877100d200a41bd803721be03d201bc0bd06f601a40018771005203d4802803702ca1b2c0488051007a023c05a816d00e20422028c0bd06f6000c122809100fa09fc0348771005203d480280371f5204dc36584ff00a217f4330865d0612402c13486f31cfa04b40a18683126e04cc296813906a60fe411281051316264446584c91311041605e80291efe041429d818317b504260b286cb05ea09e466b8fc103a6074414d40f5817a0d8c19d812880a302f411a8090800702f40c480030b8e054c092810b0406081a001c0bd00a20494014805105f6062436c80e5021e063c0f889a901ea04ec00181a70c7e19544d2811680a3062436c8051017a199c31c8633040e00a2001c5811e86217c43087df0f6a16a400190b481eb16047e3812713b2079c3de8109108609747a181a680a3043c0c7858101ca023c333825d04c6042402880f4831306240ea86670c7218cc103826104121bba130c0bd04260974131802901ca043c0938109052203d20eac0bd0312171c1068203040e054a0c4c0bd024a054e01480ac8137075407e83c7022d01a604d876b0d8e1fec4cb862f22321bc432880688137026c3b5804a8137026c122876b09ee13fc05e8153005210b40c4409b824a270404d424f817a28a2058c0bd0a11002e00580b0827f002c09f424d80161e32067c00b019d01d600580748183002c060424980160a32123c00b048d040e005810281f7002c07d424180162a6211cc00b057908d600583208217002c0854233801614e2034c00b00d105ae005816a8463002c838422f80160d32116c00b069508ae005826c844b002c376421f80160e2a10ec00b0aad086e00585c2842f002c12742158016180a108c00b0c09083600583448413002c1a14207801608aa102c00b04350806005906c83ff002c11a41fb80162e920fcc00b063d07d60058c0883e7002c5fa41ed80162e620f5c00b153507960058e3283c3002c39d41dd80163bd20edc00b1d9907660058ef083ab002c77f41cd80163a4a0e4c00b0e7d070600587388377002c77e41b780163a6a0d7c00b1b8d06ae0058f04834f002c78441a5801638220cfc00b1ccd063e0058e4c8317002c71f4189801638b20c1c00b19c905be0058dbe82d3002c780416780163a5a0aec00b1da1056e0058e9482af002c6c54151801637da0a4c00b1d9d05160058da4827b002c6fa413b801639da09cc00b1d0504c60058dac8253002c7654127801637b208bc00b1e05043e0058f068213002c73440fd8016372207ac00b1c1503960058e9c81bb002c11240d187ce47f48f68ae50bb502de0d9819b0ef902b60058ed6814f002c4b640a58016079204dc00b0149025e0b0817a811f002c07240878b22072a026c00b1da500a63d980290099012e0058bf28093002c156809a807b002c0c4401d801602da00dc4f921da07ba00cc1f3014d005e6db8db1082a3622009c46914cd002e05e8097017a067c00b80bd03ea2d7c01e84ed00d6004c00c897f003a05d4005801b239226341a48352803b2604424884d1ffe21145d8899318ea012434190b712f9006e60d81770292115c05e803d003a223c090837901b20082009c0bd16be0d64035801700262624345837b0a02004c03580bd06b22d7c01e84ed131226044bf801b1326012c345853102ea002c00b8087011e25f409b86c1065e352405684571f8625e4090875b04d61d72043c01300d602f41ac8b5f007a13b44c4898112fe006c4c9804b0d1614c40ba800b002e0b2c6a18625010e0de4068835306922d0419f40d188b612dc6a4408780d6262405e8981007a2d7c1ac84ed12fe006c4c9817514122632035c0bd0a122d7a013c0bd1465003642780cc801705d405e800b00d6003401a801706b2004c05f80b5043a04b40978607033e0d4c341802700fa24ac1948983010e0e1c4c5406b801a005c1ac806b05750036222800b8016005c6f4400b8152002c00b80131d2239cc0fa82291dda00e40df8f6f0aca3b844378231045e) (ReplayFast.packedGroup 6 0x1e08a8db31b72368c11b81f702622eb405f81f9044236dc0ff8f1b03c61f2c2d482531b5e001c04982ff06e601c4127828504ca10443ec81831b3e1e240b881ce83ff36e411b8201026107e60fc80b2822b36e40fb81311b4608dc0ff811503c608061b9885883ff368c0fb8d8901ba0074046859b0b521f443cc80ab015e008c01684091b622b740ce41f983ee023c15a865d1b7907ce6cd8131056e05340438dba83e30bf46d541eb856a195c6de41e39b2236843e58db883b3237c4648b51036505be0588182825705bc1e481d880c704440958062832f03bc27c813a82ef065c0c140e78b82039c15a407b80f605da0f0c0bb006105de03b8020828f2a24010814700f205da0c5c20102fd045e0a98116813b058c04e4123829640d4091853d20b20a044ed822c82eb306c0ba803901a6008208bc117031501f603e803683af108c56e402f8c7e00ba0e4c315048906f63a181d283770bf406241b7816e2d7413981a30cee002c0e9410d821a00c204cc0991791025e0a0809682a3054415a41b5862203120d9c669056906c66a882b4835f044415a41a9814e0bec33441a780ae04ac8ae411385f6145a009c74b162e004a02ac05509be020408941a582aa0ad209ec169027906760b482b4832b02d4010418d8c7e0ad20c5c0bf0061031611f80c483030bec15a417b895e42843419061004d05d606b8038813b027426f416b81de054c0bc40f581ea0ad2001c003056903ae0a9812080c7018c02b8036810303ac040412381d6120a02cc0eb00b100c60918030823f047c0184121824200c208bc117006105a6131803082a7054c01840bf817e00c20aac47d0061054623b8030822b04540184119823200c206dc0db0061035e06b803081b3036401840b5816a00c205dc0bb006101ce039803080f301e401840d581aa00c2069c0d3006105361548130820b1d3c08240c38cf2030a0a4c533055504fe173825681030efc040413b877e0ea2099c3bf074900de1fa8036825b0fbc01b412b88e600da093c3df006d04761f0803682370e5c01b411788f600da089c3d9006d04462e9803681f7172401b40f78b9e00da076c3e7006d01de03b803680f701ec01b40c989ea00da04ec3b5006d01f61d9803680c713ec01b405b9ad6008200dc6fb0a9a032423b81748027039c02840018d5e3dbc67c80470b4236746b3801b15ae3d6427a800900020b1c03181c90442028400982390b960442009c1c9024a079c5f6805b00260532031c0631eb2006c2d087090e0a1c1c0d981d70b96069a031c31d0569006e00d86af06d6070200dc6af0b4233e40238d9d1eb213d40318001003601f40e481b30b72062203ec30b024a068c0d3401b8002011c67c8f590b42367400d8d6700fa1c8c27a8063024a081c04e84f51f72044416391be814303b408e8030813b049467c80470b4236746b38f5909ea018c1ea8bab0256027402d8013004102761108001007101f627a806303921c140d98fb9034e11fc0ce40638d4208e43794013813a0284009401b99f240d402385a11b3a06f2009c1e1040e1be2000c03b06f600042d08cf91b3a40d40de400186f600ec0098f370b3a43146ce8f8500fa0f841f280010036049407d4001a04a40d400087210466033a00dc07702f6123c26b801b02c203dc114401386f600ec0099035074a2d9408d401386f647b408b830b05e604945b2900b091e12b427c807d07c205cc08980131dca081c03181a6822f0dec01d8117023701f4117411780760e9c2b4816b0489044e35082b281f71cac0098ee481cf000c013405f80be0562009c0310026292a064c0e71ffe1d243a38625097e12ec0c68451107901465358b6300a1018e0d1806280eb04bc03a86f31f2e38ea03ac4f702a9000e092811301f603243b886a3000634ac070878b00ea046483d40fb8192049408986a30ee203ec2a082091a56038404c91970f1503ee3b881130d3e03ec113819c82271dc409281c0820703ac0ba40ef89fa00da074ceb106e6045a065c65f0165030660d837a8167006407040a788f200da052c1450316059a037c19503a501a60e9804a8073046c01c405f8352096c01cc0ef0061007e0ba837b056a04e4070801f0072044c08c8073007e017c034865707ee029c10581fe80d319a40db81a5019604ea02fc6250cd208540658213027e049c0f1824302a100fe4ee8979033201c201cc0e1043a007c09c82b502ea038401f820b00720dec331820d111e048405f8069004208640b1805f0302009c0378987014a13f45f7814b175102964c2803708b20522034c14102ed00fe01f808e803f03840ba82b502720294047801f007f086c331803e803f05d409c80a5016a02fc070837b056a044c08c807d036200dc014802700de1704034898502d2007c22c898680532a240144069a3da195c03e80370362023c36c806f0f462614081806904b207cc0c14069848a01bc4c2807d006e13c40d8816100e609d41968069185e264c35f8c87174e26444c484f901d202ca034c0c1031e1d9c0da80688207261432b85bf020609d4096818f0ece26444c5853508ca0bb44be412d82823fa414a84ca8207200412c87ac814b05d405f80e1007204e41bd82b5042602943318657041a09a4544802700de040c089807d0259040e4c28b851ad6306c4c381af0206))) (q (q (ReplayFast.packedGroup 6 0xad2024c1070569011e0c282b4808b1dac15a40438ece0ad201dc663056900ce33082b4802f040c00b402d836a0142015c2410eaa04ac0ee4017834a005a012c07906f5007607781530259005e0c080bf002e10ca00cc0fb0569005660d8020802316642c981b2801f001c093811d0013000405940078002001c0048015011d0026003800100820372003c00700220054000822d007a006409981190181001e0078001000e010401d8009048e017c79c803c8013001c01d8041001e0004116803d007201642bd80db1e71001e007800700020054010822d001200f456e8caf0232159c2b4859d02b2083c0e882a50491003e00780150002007405a803c803b005400c4007808a00540038019800208b400440078002006449780068033011400a8017800200f200ac59903ad002e1158182801300f404780410131001e08c80b280033dbc004800b000e33e41bd814b0b42011c56e8001004e014411d80b1030606840a9816b183605d40b181948013002c1bd800719f216840238add0192000400480ed024e009c02880e1183605fc11d8163016200fc010818304ee068405a810c8013002c0038cf906f6052c2d0804715ba032400081e700123fa403080e1004e014411d80b1007e060c4be8277034207140a98e57211203fc0b480368017001c67c86a906f5001e1bd81e7008e16840048197004a001c005811b023a054c03b801519c205040b9801901720154200813f086a0c3c0798223034601a412a4015800e002c03b80ed02a6047400a82210172058480385a1008e065c0f3800902c2015415a81b30b6a168402381970cde02dc3a981d304623fa40dc4015800e002c0768153023a00942d08047032e079c00482b505f6044c21a851907fe100403d813502c20a641648055032608c415981a30b6a074c332400b804a1684023813b02963e0c81a8007018a002c05f80190802005406882fb02aa10d200ac0e1004e170402880b103060c440ae400b808e020400a8018800f0ad42d08047000e0f8c09d4007800e011c2d08197014e002c32b802a8017029c0058007008e0bec01281e70b4200240d480fb0222005c28c821303de06dc1eb401783ce1684004841f0a5a007405083ff170e097c03781fd0461002e00380470b420f8c09d800b035203ec08880b68017011c17d80a70a2e084c2d081970e9e195c2f8803300fa030c0058272800f011c17d85a1005a14ac00383e30276029c00b866f042e00ca00bc0470b4219ac21280a708de0074080813b013e3e0c00b812312560082019c52b008e0bec01285a1032e079c00485f1020a0cc449b870f026a23b433e813b014e027405c8516805b011c17d80250b42065c016866b006600740f7817e8067084c45d80a0805b011c17d85a1032e079c0048425014e007409d80a3002e016a015cef3006d0096210842b085214f42a082b5004a014429780c5003a00ac8fe81b31176087c126831102ed00ae00e80510b42011c09d80c5071a084405083111176275c0d485bf0222009c11a86bc804b1684023813b022d00662d08047032e025c2d08047032e00840b1817f00f62f9409d4017808e16840cb81631e51001e05f81550225001615a8019031200646cf8017000a3684003808b1b6e008c6c480af0f361e3c2aa8795108204c402787131b7636f43888da303d61ba46dc85e1047a06f43144019800a368400380231b7a00943318018804b008c6c48017015e1e6c3c780051b42001c0458db71b7a36d42be8a851b72196c00cc1d90141005e0028da1000e022c6db80231b12102420980171b6616840238add02d1001e0118d89007a0bec0038019019e01240168f370f7636c43cc80af081e032c6d94019800a3684011803d0bde36246cd802b1b4604c45b68daf06da00943dd87b50f321f5c7d182871b222d4400c402580463624015813113b2092c6da8dbb0b66021a011c0051b4204c405f8fc7042636dc6cd80b303d6161c6dc85e1056a001c01187110bfe21a47a588f31b2a0094101802d16da36bc3af8224805b366c0a6804900663cdc6d84025800a36847e38db71b46084c05981eb1b7217846cd858700461c442ff886b100a001c2d9813103e6091418d81fd06da01245b68dae804700146d08fc71b6e04c40288713042602cc2df8dbd1b761ba401386dd1116214415a86631b66164400385b3017e074c05b80230bf20314126831109da093c2328c97034e0422011c1310e2616fc6de8dbb0dd2009c36e88831e5e0ad43318db30b22068c0f98193039609140678f27026e3cdc65580251b61001e83380e0800b04c400281eb1b6a02cc0118dbb000e02fc1108db70e260ad402881c10002196c6d883170279001e00281eb031207dc00281eb016600742cd85eb1b12008c6dd8da3026216dc0c98007005a365415c824510fe0a5c81f8dae805b010c163812f00fe091403a814f004e13e4343805105ce00047f14007800e04c2011c00503d602cc0118db70b2e00142f581eb1b4608846708d891b2a023470887950fbe062409888df0b6e36440e581f11151008e0fb81310bfa023c10482c9000f06ec6d540059b7207dc0988da3046e0ad40038d8901ba0074046812505f616a43e687d10fbe1f843cc87d5015638441428023000a00b46ca82051b623cdc15382c71b7601446d58311038d) (ReplayFast.packedGroup 5 0x2c40138025007e036c0698a530042051c221802914ba000424381431ea9009600b800d14da262c1bd80e10162009c00180510df6003c029801500160d04524894704ee294c06a8147035900760128017002a002c0068a6d1316292400780c703c20544529896f105a22940c8895d0036014415f8bb7004e437c505401b800603145d88026802b00344c5800b0162009c0378ea6801f0034536800f0016067c0f6400f802e002c006898b1d4e02c4013800300a200545298a490092305c1a083af0026189400d801d0232005c0018a49001e0934056803303f500764c5834121be282c0af904511461fbc17581c3031e09d200dc11f01d2007c1b9843a802b05440c681b1023e0484202803500e600bc0a38029008e06fa009c8790025003600b825d001600340a88015023e0dec024846501d2007c1b98e88802b002c162800b001a036c12880d901aa05441bd803f002a03344248fff0035005600b80d901aa015c0a980ef003a00c401b8041002a2cfa00dc00b002618944268855108a204400d80270006051c028824501c20c54183401b801613b435f80df00a20dac0d985bf0dc50036006800b0332261a006c37b08b614cc00d80c7001a06740a98031015200e42a984b509da36a4013882900d2209420d4039801a116c29988491096209c4128da91e560eb41c6801c8037116c1fd8533001601240668849109621347ff8825108a207c00d805b1e5610741c6838f0bfa00e408c803d0332002a01ec989183613e405d80b5031500e62758039007a019484e80e10b7e17040738199004e01444c98989176e05ec030897c80b70124066884d103e21144258ff5075e13ac22d8533001602a401c8065213a0f3c04280e1071a1054073819900a2264c4c4871b02f6072200dc4eb023e02a400d4049833a03aa005c18300920424085806306f6002c02d80f500d5016e00b824f07f6042c299854703aa05b413086c30162009c00180510df6411403688a5114e12cc25a882d107e061c6d44049802e0dec085800b03aa093c0a881830162009c001804900b601440b6826108ca13ac041401b819a213440f884b104a212441384650a660fec0068eb5083a031c31285fd024202240d9400d801a25ba005c00b02de009a005c017049e000c085814900a2031437e818301e2079486f815301ea03340b6800b10920b3c00d810880c7005c031406f82a606bc004806880b7054c02d4069835e0152002ce911cca07a40024063817a093a030c4ff02ca05f4071405f8622014200dc01b0569004e00982b480b7018c15a402f805e0ad202cc0f70569015609e82b4805300a415a404f8136)) (q (ReplayFast.packedGroup 4 0x13b40328153019a1194070884d0b82207c8168b1280030314000819d0062000c00580050086017c00f4005800600040ce8121000e016400c8009000a0382004c05d03be237c3dc819b17b1001e000800900a900060068001001e076c00b8006801f005c000800d001e001e003859303c22b72007c00b06e6000c756804300590006005800f06e603e400b8007000204840f0815915ba237c008400f801a003c0e68167028a001c1e5815a801f002c0078241021e03f400383cb01d1003e0058371001a000c0228027025207d40ee80070eaa00c409c81b2801b000c1c6800d001e0054015804f035601342f0806702ba0f240118156802b003c1c6800b06e603e2007c00f0027012c005400f8016000c021803b00a200c40da801e801b002c1b7837101ca024401d80a480070dec006898b00d60034012801d001e002c536898b0682005400d89dd0026036406a80211836297400190df028e014450585050489004e00b8a4914a6305c1d786270025006e00b8025003a0054005800d14da262c1a08a49001e031c06d80d301ae294c60b802107f60ebc4b781611836004c414882b105a297431288251e5e207c452853709ca127c1c7813708320f340bc85fd0b7e13fc00d81d30129009600b801d002a00344c58a49001e031c032805306f6) (ReplayFast.packedGroup 0 0x8180170016000c0008013008a010c013805104760afc29a898506f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26697 : (runProg 6 (evenMask 217) (s26697,get4 s26697 0) p26697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 54] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  intro h14 h16 h22 h28 h56 h64 h78 h79 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1071,(R (R Z5128 u14 14) u78 78),Z1071,Z1071⟩,⟨(R u109 Z1925 109),Z6110,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z7112 u88 88),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨(R Z190 u84 84),Z3858,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1223 u22 22) u56 56),(R (R (R Z5203 u79 79) u84 84) u112 112),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R Z2096 u112 112),Z6384,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2942,(R Z7640 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z365,Z4741,Z365,Z365⟩,⟨Z1477,(R (R Z5484 u22 22) u56 56),Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R (R Z6560 u28 28) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3119 45),Z7782,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z5063 u14 14) u78 78) u79 79),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5838 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2526 49),(R Z6710 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3656,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1140,(R (R (R Z5145 u14 14) u78 78) u93 93),Z1140,Z1140⟩,⟨Z1980,Z6156,Z1980,Z1980⟩,⟨Z2781,(R (R Z7248 u28 28) u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u81 81),(R (R Z5260 u79 79) u93 93),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2178,Z6436,Z2178,Z2178⟩,⟨Z2984,(R Z7661 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4767 u14 14) u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1560,Z5584,Z1560,Z1560⟩,⟨(R u109 Z2322 109),Z6592,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3185⟩,⟨⟨(R u16 Z797 16),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1775,Z5964,Z1775,Z1775⟩,⟨(R u113 Z2558 113),(R (R Z6808 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1157,(R (R Z5162 u14 14) u78 78),Z1157,Z1157⟩,⟨Z2017,Z6208,Z2017,Z2017⟩,⟨Z2828,(R (R Z7445 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z292,(R (R Z4151 u14 14) u78 78),Z292,Z292⟩,⟨Z1338,(R Z5310 u79 79),Z1338,Z1338⟩,⟨(R u43 Z2225 43),(R Z6480 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3009 43),(R (R (R Z7696 u28 28) u64 64) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z488,Z4867,Z488,Z488⟩,⟨Z1582,(R Z5700 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2363 109),Z6630,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3210⟩,⟨⟨(R Z934 u81 81),(R (R (R Z5096 u14 14) u22 22) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨Z2648,Z6849,Z2648,Z2648⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1189,(R (R Z5180 u14 14) u78 78),Z1189,Z1189⟩,⟨Z2056,Z6340,Z2056,Z2056⟩,⟨Z2880,(R (R Z7526 u28 28) u92 92),Z2880,Z2880⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4352 u22 22) u112 112),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1360,(R (R Z5370 u84 84) u93 93),Z1360,Z1360⟩,⟨Z2242,Z6524,Z2242,Z2242⟩,⟨(R Z3076 u28 28),(R (R (R Z7753 u28 28) u64 64) u92 92),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4918 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1620 u93 93),Z5766,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2500 49),(R Z6672 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3262⟩,⟨⟨(R Z988 u81 81),(R (R Z5112 u14 14) u78 78),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1876,Z6066,Z1876,Z1876⟩,⟨(R u49 Z2682 49),(R (R Z6981 u64 64) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R Z5132 u14 14) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1943,(R Z6124 u88 88),Z1943,Z1943⟩,⟨Z2764,Z7142,Z2764,Z2764⟩⟩,⟨⟨Z194,Z3862,Z194,Z194⟩,⟨Z1254,(R Z5223 u79 79),Z1254,Z1254⟩,⟨(R Z2101 u112 112),Z6394,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2961,(R (R (R Z7646 u28 28) u88 88) u92 92),Z2961,Z2961⟩⟩,⟨⟨Z369,(R (R (R Z4753 u14 14) u22 22) u78 78),Z369,Z369⟩,⟨Z1490,(R Z5521 u93 93),Z1490,Z1490⟩,⟨(R u45 Z2308 45),(R (R (R Z6568 u28 28) u64 64) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3139 109),(R Z7795 u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5857 u56 56),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6721 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1144 u88 88),(R (R Z5149 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1986,(R Z6166 u64 64),Z1986,Z1986⟩,⟨(R Z2809 u56 56),(R (R (R Z7256 u28 28) u64 64) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1312,(R (R Z5267 u79 79) u93 93),Z1312,Z1312⟩,⟨Z2202,(R Z6450 u88 88),Z2202,Z2202⟩,⟨Z2988,(R Z7668 u88 88),Z2988,Z2988⟩⟩,⟨⟨(R u1 Z423 1),(R Z4783 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5639 u56 56),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2326 109),Z6602,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1781,(R Z5984 u88 88),Z1781,Z1781⟩,⟨(R u49 Z2587 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3758,Z87,Z87⟩,⟨Z1161,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1161,Z1161⟩,⟨Z2032,Z6224,Z2032,Z2032⟩,⟨Z2836,Z7454,Z2836,Z2836⟩⟩,⟨⟨Z308,(R (R Z4164 u14 14) u78 78),Z308,Z308⟩,⟨Z1342,(R Z5330 u84 84),Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R (R Z6490 u64 64) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3033 107),Z7709,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z500,(R (R (R Z4906 u14 14) u22 22) u78 78),Z500,Z500⟩,⟨Z1586,(R (R Z5712 u93 93) u112 112),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6640,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z958,(R (R (R Z5100 u14 14) u22 22) u78 78),Z958,Z958⟩,⟨Z1853,Z6024,Z1853,Z1853⟩,⟨Z2660,(R Z6855 u64 64),Z2660,Z2660⟩,Z3517⟩⟩,⟨⟨⟨Z162,Z3813,Z162,Z162⟩,⟨Z1193,(R (R (R Z5184 u14 14) u78 78) u112 112),Z1193,Z1193⟩,⟨Z2064,Z6352,Z2064,Z2064⟩,⟨(R Z2889 u88 88),(R Z7538 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z352 u79 79),(R Z4496 u112 112),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R Z1383 u28 28),(R Z5381 u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2246 43),(R (R Z6536 u28 28) u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3089,(R (R (R Z7762 u28 28) u64 64) u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u107 Z558 107),(R Z4927 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1624 u79 79) u93 93),(R Z5775 u56 56),(R (R Z1624 u79 79) u93 93),(R (R Z1624 u79 79) u93 93)⟩,⟨(R u113 Z2508 113),Z6682,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3294⟩,⟨⟨Z995,(R (R (R Z5116 u14 14) u78 78) u93 93),Z995,Z995⟩,⟨Z1880,Z6074,Z1880,Z1880⟩,⟨(R u49 Z2700 49),(R (R (R Z7000 u28 28) u64 64) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1126,(R (R Z5136 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1957,Z6134,Z1957,Z1957⟩,⟨Z2772,(R (R Z7192 u28 28) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z211 1),Z3873,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1278,(R Z5234 u79 79),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,(R (R (R (R Z7651 u28 28) u64 64) u88 88) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z373 16),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1523,(R (R Z5537 u93 93) u112 112),Z1523,Z1523⟩,⟨(R u109 Z2313 109),Z6576,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7821,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z783 16),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1754,(R Z5868 u112 112),Z1754,Z1754⟩,⟨(R u113 Z2550 113),(R (R Z6738 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,(R (R (R Z5153 u14 14) u56 56) u78 78),Z1149,Z1149⟩,⟨Z1991,Z6178,Z1991,Z1991⟩,⟨Z2816,(R (R Z7401 u28 28) u92 92),Z2816,Z2816⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4124 u14 14) u78 78) u79 79),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1316,(R (R Z5294 u56 56) u79 79),Z1316,Z1316⟩,⟨Z2206,(R Z6458 u88 88),Z2206,Z2206⟩,⟨Z2992,(R (R Z7677 u64 64) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4795 u56 56) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1574,(R Z5653 u93 93),Z1574,Z1574⟩,⟨(R u45 Z2330 45),Z6610,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3200⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1815 107),(R (R Z5992 u28 28) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R Z6841 u28 28) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1165,(R (R Z5171 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2046,Z6300,Z2046,Z2046⟩,⟨Z2867,(R (R (R Z7502 u28 28) u88 88) u92 92),Z2867,Z2867⟩⟩,⟨⟨Z321,(R (R Z4180 u14 14) u78 78),Z321,Z321⟩,⟨Z1352,(R (R Z5347 u84 84) u112 112),Z1352,Z1352⟩,⟨(R u107 Z2234 107),Z6498,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),(R (R Z7736 u28 28) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4910 u14 14) u78 78) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1590,(R (R Z5744 u93 93) u112 112),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6648,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3241⟩,⟨⟨Z979,(R (R (R Z5104 u14 14) u78 78) u93 93),Z979,Z979⟩,⟨Z1862,Z6036,Z1862,Z1862⟩,⟨Z2668,Z6895,Z2668,Z2668⟩,Z3524⟩⟩,⟨⟨⟨Z167,Z3818,Z167,Z167⟩,⟨(R Z1197 u88 88),(R (R (R Z5188 u14 14) u56 56) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2079,(R (R Z6364 u28 28) u92 92),Z2079,Z2079⟩,⟨Z2893,(R (R Z7589 u28 28) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z356,(R Z4680 u56 56),Z356,Z356⟩,⟨(R Z1407 u92 92),(R (R Z5399 u56 56) u84 84),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),(R (R Z6544 u28 28) u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u92 92),Z7769,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R Z589 u28 28),(R Z5024 u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u16 Z1633 16),(R Z5797 u112 112),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z6692,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3301⟩,⟨⟨Z1002,(R (R Z5120 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1886,Z6086,Z1886,Z1886⟩,⟨(R u113 Z2718 113),Z7025,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1130,(R (R (R Z5141 u14 14) u78 78) u93 93),Z1130,Z1130⟩,⟨Z1964,Z6142,Z1964,Z1964⟩,⟨Z2776,(R (R (R Z7228 u28 28) u88 88) u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1290,(R (R Z5254 u56 56) u79 79),Z1290,Z1290⟩,⟨Z2172,Z6420,Z2172,Z2172⟩,⟨Z2978,(R Z7656 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z392,(R (R (R Z4763 u14 14) u78 78) u112 112),Z392,Z392⟩,⟨(R (R Z1544 u14 14) u22 22),(R Z5546 u112 112),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u109 Z2317 109),Z6584,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1770,Z5956,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z6781 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,(R (R Z5157 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1995,(R (R Z6194 u28 28) u92 92),Z1995,Z1995⟩,⟨Z2820,(R (R Z7434 u28 28) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z283,(R (R Z4140 u14 14) u78 78),Z283,Z283⟩,⟨Z1326,(R (R Z5304 u79 79) u112 112),Z1326,Z1326⟩,⟨(R u43 Z2214 43),(R Z6470 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2996,(R (R Z7689 u28 28) u92 92),Z2996,Z2996⟩⟩,⟨⟨Z475,Z4848,Z475,Z475⟩,⟨Z1578,(R Z5667 u112 112),Z1578,Z1578⟩,⟨(R u45 Z2335 45),Z6618,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3206⟩,⟨⟨(R (R Z930 u81 81) u84 84),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u107 Z1828 107),Z6002,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R (R Z6845 u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,(R (R Z5176 u14 14) u78 78),Z1185,Z1185⟩,⟨Z2050,Z6326,Z2050,Z2050⟩,⟨Z2872,(R (R Z7512 u28 28) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z333,(R (R Z4236 u79 79) u112 112),Z333,Z333⟩,⟨(R Z1356 u92 92),(R (R Z5363 u84 84) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2238 107),Z6514,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R (R Z7741 u28 28) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4914 u14 14) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1605,(R Z5752 u93 93),Z1605,Z1605⟩,⟨(R u49 Z2492 49),Z6656,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3255⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5108 u14 14) u78 78),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨Z1867,(R Z6056 u88 88),Z1867,Z1867⟩,⟨(R Z2678 u84 84),(R Z6973 u88 88),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3547⟩⟩,⟨⟨⟨Z178,Z3830,Z178,Z178⟩,⟨Z1207,(R (R Z5192 u14 14) u78 78),Z1207,Z1207⟩,⟨Z2087,Z6374,Z2087,Z2087⟩,⟨(R u113 Z2924 113),Z7610,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z360,(R Z4720 u56 56),Z360,Z360⟩,⟨(R Z1411 u92 92),(R (R Z5414 u56 56) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z6552 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3105,Z7776,Z3105,Z3105⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5059 u14 14) u78 78) u79 79),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5818 u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z6700 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R Z3311 u112 112)⟩,⟨⟨(R Z1063 u22 22),(R (R Z5124 u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1890,Z6096,Z1890,Z1890⟩,⟨(R u113 Z2726 113),Z7098,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1072,(R (R Z5129 u14 14) u78 78),Z1072,Z1072⟩,⟨(R u109 Z1930 109),Z6112,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2758 u22 22) u56 56),(R (R Z7117 u64 64) u88 88),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨(R Z191 u84 84),Z3859,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5206 u79 79) u84 84),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R Z2097 u112 112),Z6386,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2946,(R (R (R Z7643 u28 28) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨Z366,(R Z4746 u112 112),Z366,Z366⟩,⟨Z1487,Z5515,Z1487,Z1487⟩,⟨(R u45 Z2301 45),(R (R Z6562 u28 28) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3121 45),(R Z7786 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R Z5843 u56 56) u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2527 49),(R Z6712 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z1141,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1141,Z1141⟩,⟨Z1981,Z6158,Z1981,Z1981⟩,⟨Z2785,(R (R Z7249 u28 28) u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z237 65),Z3883,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5262 u79 79) u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨Z2985,(R Z7663 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4768 u79 79) u84 84),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1563,Z5597,Z1563,Z1563⟩,⟨(R u109 Z2323 109),Z6594,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5080 u14 14) u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1778,Z5972,Z1778,Z1778⟩,⟨Z2575,(R (R (R Z6819 u28 28) u88 88) u92 92),Z2575,Z2575⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1158,(R (R Z5163 u14 14) u78 78),Z1158,Z1158⟩,⟨Z2018,Z6216,Z2018,Z2018⟩,⟨Z2831,(R (R Z7448 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4152 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1339,(R Z5312 u79 79),Z1339,Z1339⟩,⟨(R u107 Z2226 107),(R Z6484 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3018 43),Z7697,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z489,(R Z4899 u56 56),Z489,Z489⟩,⟨Z1583,(R Z5701 u112 112),Z1583,Z1583⟩,⟨(R (R Z2381 u78 78) u112 112),Z6632,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3211⟩,⟨⟨Z936,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z936,Z936⟩,⟨Z1840,Z6018,Z1840,Z1840⟩,⟨(R Z2650 u56 56),Z6850,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R (R Z5181 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2058,Z6342,Z2058,Z2058⟩,⟨Z2883,(R (R Z7529 u28 28) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R Z348 u79 79),(R Z4408 u56 56),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1371,(R (R Z5371 u84 84) u93 93),Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z6528,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7754 u28 28) u92 92),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4919 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5769 u112 112),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u49 Z2505 49),Z6674,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3263⟩,⟨⟨Z990,(R (R Z5113 u14 14) u78 78),Z990,Z990⟩,⟨Z1877,Z6068,Z1877,Z1877⟩,⟨(R u49 Z2688 49),(R (R Z6992 u28 28) u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1091 u81 81),(R (R (R Z5133 u14 14) u78 78) u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1949,Z6128,Z1949,Z1949⟩,⟨Z2769,(R Z7144 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1255,(R (R Z5224 u79 79) u93 93),Z1255,Z1255⟩,⟨Z2102,Z6396,Z2102,Z2102⟩,⟨Z2962,(R (R (R Z7647 u28 28) u88 88) u92 92),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4754 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1492,Z5522,Z1492,Z1492⟩,⟨(R u45 Z2309 45),Z6570,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3143 109),(R Z7807 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z732 16),(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5858 u56 56),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6722,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3683,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),(R (R Z5150 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1987,(R Z6168 u64 64),Z1987,Z1987⟩,⟨(R Z2810 u56 56),Z7263,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z3980 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1313,(R (R Z5272 u79 79) u112 112),Z1313,Z1313⟩,⟨Z2203,(R Z6452 u88 88),Z2203,Z2203⟩,⟨Z2989,(R Z7671 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),(R Z4791 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5645 u112 112),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2327 109),Z6604,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩,⟨⟨Z883,(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),Z883,Z883⟩,⟨Z1782,Z5988,Z1782,Z1782⟩,⟨(R u49 Z2588 49),(R (R Z6829 u28 28) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3463⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨Z1162,(R (R (R Z5168 u14 14) u56 56) u78 78),Z1162,Z1162⟩,⟨Z2034,(R Z6232 u64 64),Z2034,Z2034⟩,⟨Z2837,Z7459,Z2837,Z2837⟩⟩,⟨⟨Z309,(R (R Z4168 u14 14) u78 78),Z309,Z309⟩,⟨Z1343,(R Z5333 u84 84),Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3035 107),(R (R Z7733 u28 28) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z501,(R (R Z4907 u14 14) u78 78),Z501,Z501⟩,⟨Z1587,(R Z5714 u93 93),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6642,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z959,(R (R (R Z5101 u14 14) u22 22) u78 78),Z959,Z959⟩,⟨Z1856,(R Z6028 u64 64),Z1856,Z1856⟩,⟨Z2662,(R Z6889 u88 88),Z2662,Z2662⟩,Z3519⟩⟩,⟨⟨⟨Z164,Z3814,Z164,Z164⟩,⟨Z1194,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1194,Z1194⟩,⟨Z2067,(R Z6356 u88 88),Z2067,Z2067⟩,⟨(R Z2890 u88 88),(R Z7569 u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z353,(R (R Z4536 u93 93) u112 112),Z353,Z353⟩,⟨(R Z1385 u28 28),(R (R Z5392 u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2247 43),(R (R Z6538 u28 28) u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3092,(R (R Z7764 u28 28) u92 92),Z3092,Z3092⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z4932 u79 79) u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1625,(R (R Z5779 u56 56) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2509 113),Z6684,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3295⟩,⟨⟨Z996,(R (R Z5117 u14 14) u78 78),Z996,Z996⟩,⟨Z1882,Z6076,Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7003,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z5137 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1959,Z6136,Z1959,Z1959⟩,⟨Z2773,Z7193,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z213 1),Z3874,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1279,(R (R Z5243 u56 56) u79 79),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6410 u28 28) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2973,(R Z7653 u88 88),Z2973,Z2973⟩⟩,⟨⟨Z380,(R (R Z4758 u14 14) u78 78),Z380,Z380⟩,⟨Z1526,(R Z5539 u93 93),Z1526,Z1526⟩,⟨(R u109 Z2314 109),Z6578,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3176,Z7830,Z3176,Z3176⟩⟩,⟨⟨(R u16 Z784 16),(R (R (R Z5072 u14 14) u78 78) u79 79),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1755,(R Z5869 u56 56),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z6747 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1150,(R (R Z5154 u14 14) u78 78),Z1150,Z1150⟩,⟨Z1992,Z6184,Z1992,Z1992⟩,⟨Z2817,Z7402,Z2817,Z2817⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R Z4127 u14 14) u78 78) u84 84),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1317,(R Z5296 u79 79),Z1317,Z1317⟩,⟨(R u43 Z2210 43),(R Z6464 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2993,(R Z7683 u88 88),Z2993,Z2993⟩⟩,⟨⟨(R u65 Z449 65),(R Z4804 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1575,(R (R Z5658 u93 93) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z6612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3202⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5088 u14 14) u22 22) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1818 107),Z5996,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),(R (R Z6842 u28 28) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1166,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1166,Z1166⟩,⟨Z2047,(R Z6304 u88 88),Z2047,Z2047⟩,⟨Z2868,(R Z7503 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z329,(R (R Z4184 u14 14) u78 78),Z329,Z329⟩,⟨Z1353,(R Z5353 u84 84),Z1353,Z1353⟩,⟨(R u107 Z2235 107),Z6501,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3044 107),(R (R Z7737 u28 28) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4911 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1591,(R (R Z5745 u93 93) u112 112),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R Z6650 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3242⟩,⟨⟨Z980,(R (R Z5105 u14 14) u78 78),Z980,Z980⟩,⟨Z1863,Z6048,Z1863,Z1863⟩,⟨Z2671,(R Z6900 u64 64),Z2671,Z2671⟩,Z3525⟩⟩,⟨⟨⟨Z172,Z3820,Z172,Z172⟩,⟨(R Z1198 u88 88),(R (R (R Z5189 u14 14) u56 56) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2081,Z6366,Z2081,Z2081⟩,⟨(R u49 Z2902 49),(R (R (R Z7596 u28 28) u64 64) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z357,(R (R Z4696 u56 56) u112 112),Z357,Z357⟩,⟨(R Z1408 u92 92),(R (R Z5404 u56 56) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z6546 u28 28) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3102 u92 92),Z7770,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z593,Z5044,Z593,Z593⟩,⟨(R u16 Z1639 16),(R Z5798 u56 56),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2515 113),Z6694,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3303⟩,⟨⟨Z1005,(R (R Z5121 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1887,Z6088,Z1887,Z1887⟩,⟨(R u113 Z2719 113),Z7029,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1131,(R (R (R Z5142 u14 14) u78 78) u93 93),Z1131,Z1131⟩,⟨Z1965,Z6144,Z1965,Z1965⟩,⟨Z2778,(R (R Z7238 u28 28) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1296,(R Z5256 u79 79),Z1296,Z1296⟩,⟨Z2175,Z6424,Z2175,Z2175⟩,⟨Z2979,(R Z7657 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z4764 u14 14) u56 56) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1545 u14 14) u22 22),Z5550,(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R u109 Z2319 109),Z6586,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u16 Z794 16),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1771,Z5958,Z1771,Z1771⟩,⟨(R u113 Z2555 113),(R (R Z6783 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1154,(R (R Z5159 u14 14) u78 78),Z1154,Z1154⟩,⟨Z2006,(R (R Z6196 u28 28) u92 92),Z2006,Z2006⟩,⟨Z2821,Z7435,Z2821,Z2821⟩⟩,⟨⟨Z285,(R (R Z4144 u14 14) u78 78),Z285,Z285⟩,⟨Z1327,(R (R Z5305 u79 79) u112 112),Z1327,Z1327⟩,⟨(R u43 Z2217 43),(R Z6472 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2997,(R (R Z7693 u28 28) u92 92),Z2997,Z2997⟩⟩,⟨⟨Z479,(R Z4851 u93 93),Z479,Z479⟩,⟨Z1579,Z5671,Z1579,Z1579⟩,⟨(R u45 Z2337 45),Z6620,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3207⟩,⟨⟨(R (R Z931 u81 81) u84 84),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R u107 Z1830 107),Z6008,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),(R (R Z6846 u28 28) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3769,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1186,(R (R Z5177 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2051,Z6330,Z2051,Z2051⟩,⟨Z2874,(R (R Z7522 u28 28) u92 92),Z2874,Z2874⟩⟩,⟨⟨Z336,(R (R Z4296 u84 84) u112 112),Z336,Z336⟩,⟨(R Z1357 u92 92),(R (R Z5367 u84 84) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2239 107),Z6516,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3073 u64 64),(R (R Z7744 u28 28) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4915 u14 14) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1607,Z5754,Z1607,Z1607⟩,⟨(R u49 Z2493 49),Z6658,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3258⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5109 u14 14) u78 78),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨Z1869,Z6060,Z1869,Z1869⟩,⟨(R Z2679 u84 84),(R Z6974 u88 88),(R Z2679 u84 84),(R Z2679 u84 84)⟩,Z3550⟩⟩,⟨⟨⟨Z182,Z3845,Z182,Z182⟩,⟨Z1209,(R (R Z5194 u79 79) u84 84),Z1209,Z1209⟩,⟨Z2088,Z6376,Z2088,Z2088⟩,⟨(R u113 Z2928 113),Z7616,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z361 16),(R (R Z4733 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1468,(R Z5451 u22 22),Z1468,Z1468⟩,⟨(R u107 Z2276 107),(R (R Z6554 u28 28) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 Z3108 45),Z7777,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z5060 u14 14) u78 78) u79 79),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1673 u88 88) u92 92),(R Z5819 u56 56),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨Z2522,Z6704,Z2522,Z2522⟩,Z3312⟩,⟨⟨(R Z1064 u22 22),(R (R Z5125 u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u45 Z1892 45),(R Z6098 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2731,(R (R (R Z7108 u28 28) u88 88) u92 92),Z2731,Z2731⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,(R (R Z5130 u14 14) u78 78),Z1078,Z1078⟩,⟨(R u109 Z1931 109),Z6116,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R Z7131 u28 28) u92 92),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨(R Z192 u84 84),Z3860,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5207 u79 79) u84 84),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R Z2099 u112 112),Z6388,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2958,(R (R (R Z7644 u28 28) u88 88) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z367 16),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1488,Z5518,Z1488,Z1488⟩,⟨(R u45 Z2306 45),(R (R Z6564 u28 28) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3134 109),Z7788,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z5065 u14 14) u78 78) u79 79),(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5854 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2528 49),Z6713,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z5147 u14 14) u78 78) u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1982,Z6160,Z1982,Z1982⟩,⟨Z2787,(R (R Z7253 u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3884,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (R Z5263 u79 79) u93 93) u112 112),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2200,Z6444,Z2200,Z2200⟩,⟨Z2986,(R Z7664 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4769 u22 22) u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5612 u112 112),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6598 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3188⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1779,Z5976,Z1779,Z1779⟩,⟨(R u49 Z2576 49),(R Z6820 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1159,(R (R Z5164 u14 14) u78 78),Z1159,Z1159⟩,⟨Z2020,Z6218,Z2020,Z2020⟩,⟨Z2833,(R (R Z7451 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4156 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1340,(R Z5328 u84 84),Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R Z6486 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3028 107),Z7703,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z495,(R (R (R Z4904 u14 14) u78 78) u79 79),Z495,Z495⟩,⟨Z1584,Z5707,Z1584,Z1584⟩,⟨Z2382,Z6636,Z2382,Z2382⟩,(R Z3232 u64 64)⟩,⟨⟨Z941,(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),Z941,Z941⟩,⟨Z1849,Z6020,Z1849,Z1849⟩,⟨(R Z2651 u56 56),Z6851,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,⟨Z1191,(R (R Z5182 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2060,Z6344,Z2060,Z2060⟩,⟨Z2887,(R (R (R Z7530 u28 28) u64 64) u92 92),Z2887,Z2887⟩⟩,⟨⟨(R Z350 u79 79),(R Z4452 u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,⟨(R Z1381 u28 28),(R (R Z5377 u84 84) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2244 43),(R (R Z6533 u28 28) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7758 u28 28) u64 64) u92 92),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4920 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1622 u79 79) u93 93),(R Z5770 u56 56),(R (R Z1622 u79 79) u93 93),(R (R Z1622 u79 79) u93 93)⟩,⟨(R u113 Z2506 113),Z6676,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3291⟩,⟨⟨Z992,(R (R Z5114 u14 14) u78 78),Z992,Z992⟩,⟨Z1878,Z6070,Z1878,Z1878⟩,⟨(R u49 Z2694 49),(R (R Z6993 u28 28) u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R Z5134 u14 14) u56 56) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1955,(R (R Z6130 u28 28) u92 92),Z1955,Z1955⟩,⟨Z2770,Z7165,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1275,(R Z5225 u79 79),Z1275,Z1275⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6398 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,(R (R (R Z7649 u28 28) u88 88) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4755 u14 14) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1519,Z5531,Z1519,Z1519⟩,⟨(R u45 Z2311 45),Z6572,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3145 109),Z7810,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z750,(R (R (R (R Z5069 u14 14) u56 56) u78 78) u79 79),Z750,Z750⟩,⟨Z1731,(R (R Z5864 u56 56) u112 112),Z1731,Z1731⟩,⟨(R u49 Z2532 49),(R Z6730 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R (R Z5151 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1988,Z6174,Z1988,Z1988⟩,⟨(R Z2811 u56 56),(R Z7264 u64 64),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4052 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1314,(R Z5276 u79 79),Z1314,Z1314⟩,⟨Z2204,(R (R (R Z6454 u28 28) u88 88) u92 92),Z2204,Z2204⟩,⟨Z2990,(R (R Z7672 u64 64) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z437 65),(R Z4792 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1572,(R Z5647 u56 56),Z1572,Z1572⟩,⟨(R u109 Z2328 109),Z6606,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3197⟩,⟨⟨(R Z904 u22 22),(R (R (R Z5085 u14 14) u78 78) u84 84),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1784,(R (R Z5989 u28 28) u92 92),Z1784,Z1784⟩,⟨(R u113 Z2602 113),(R (R Z6839 u28 28) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3760,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1163,(R (R Z5169 u14 14) u78 78),Z1163,Z1163⟩,⟨Z2043,Z6294,Z2043,Z2043⟩,⟨Z2838,(R Z7460 u64 64),Z2838,Z2838⟩⟩,⟨⟨Z310,(R (R (R Z4172 u14 14) u78 78) u112 112),Z310,Z310⟩,⟨Z1350,(R (R Z5336 u56 56) u84 84),Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R (R Z6494 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),(R (R Z7734 u28 28) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z505,(R (R Z4908 u14 14) u78 78),Z505,Z505⟩,⟨Z1588,(R Z5715 u93 93),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6644,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3237⟩,⟨⟨Z960,(R (R Z5102 u14 14) u78 78),Z960,Z960⟩,⟨Z1858,Z6032,Z1858,Z1858⟩,⟨Z2665,(R (R Z6891 u28 28) u92 92),Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨Z165,Z3816,Z165,Z165⟩,⟨(R Z1195 u88 88),(R (R (R Z5186 u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2076,Z6358,Z2076,Z2076⟩,⟨(R Z2891 u88 88),(R Z7570 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z354,(R (R Z4540 u56 56) u93 93),Z354,Z354⟩,⟨Z1397,(R Z5395 u84 84),Z1397,Z1397⟩,⟨(R u43 Z2248 43),(R (R Z6540 u28 28) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3099,(R (R (R Z7765 u28 28) u64 64) u92 92),Z3099,Z3099⟩⟩,⟨⟨Z565,(R (R Z5007 u93 93) u112 112),Z565,Z565⟩,⟨Z1627,(R Z5782 u112 112),Z1627,Z1627⟩,⟨(R u113 Z2511 113),(R Z6686 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3297⟩,⟨⟨Z999,(R (R Z5118 u14 14) u78 78),Z999,Z999⟩,⟨Z1884,Z6080,Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R Z7008 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R (R Z5138 u14 14) u78 78) u93 93),Z1128,Z1128⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨Z2774,Z7200,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,(R (R Z5247 u79 79) u93 93),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6412 u28 28) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2975,(R Z7654 u88 88),Z2975,Z2975⟩⟩,⟨⟨Z383,(R (R Z4759 u14 14) u78 78),Z383,Z383⟩,⟨Z1532,(R Z5541 u93 93),Z1532,Z1532⟩,⟨(R u109 Z2315 109),Z6580,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1756,Z5872,Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6754 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1151,(R (R Z5155 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1993,(R Z6186 u88 88),Z1993,Z1993⟩,⟨Z2818,(R (R (R Z7424 u28 28) u88 88) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z276,(R (R (R Z4128 u14 14) u78 78) u84 84),Z276,Z276⟩,⟨Z1324,(R Z5301 u79 79),Z1324,Z1324⟩,⟨(R u43 Z2212 43),(R Z6466 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2994,(R Z7685 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z455,(R Z4805 u22 22),Z455,Z455⟩,⟨Z1576,(R Z5661 u93 93),Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z6614,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3203⟩,⟨⟨Z926,(R (R (R Z5089 u14 14) u22 22) u78 78),Z926,Z926⟩,⟨(R u107 Z1819 107),Z5998,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R (R Z6843 u28 28) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R (R (R Z5174 u14 14) u56 56) u78 78),Z1167,Z1167⟩,⟨Z2048,(R (R Z6310 u28 28) u92 92),Z2048,Z2048⟩,⟨Z2869,(R Z7504 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z330,(R (R Z4188 u14 14) u78 78),Z330,Z330⟩,⟨(R Z1354 u92 92),(R (R Z5358 u84 84) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2236 107),Z6506,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),(R (R Z7739 u28 28) u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z509,(R (R Z4912 u14 14) u78 78),Z509,Z509⟩,⟨Z1592,(R (R Z5746 u93 93) u112 112),Z1592,Z1592⟩,⟨(R u49 Z2490 49),(R Z6652 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3246⟩,⟨⟨Z981,(R (R Z5106 u14 14) u78 78),Z981,Z981⟩,⟨Z1864,Z6052,Z1864,Z1864⟩,⟨(R Z2676 u84 84),Z6969,(R Z2676 u84 84),(R Z2676 u84 84)⟩,Z3545⟩⟩,⟨⟨⟨Z174,Z3823,Z174,Z174⟩,⟨(R Z1199 u88 88),(R (R Z5190 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2082,Z6368,Z2082,Z2082⟩,⟨(R u49 Z2908 49),Z7602,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4700 u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1409 u92 92),(R (R Z5410 u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z6548 u28 28) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3103 u92 92),Z7771,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z606,(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84),Z606,Z606⟩,⟨(R (R Z1647 u28 28) u64 64),(R (R Z5807 u56 56) u112 112),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2516 113),Z6696,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3305⟩,⟨⟨Z1008,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1008,Z1008⟩,⟨Z1888,Z6092,Z1888,Z1888⟩,⟨(R u113 Z2720 113),Z7073,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),Z1138,Z1138⟩,⟨Z1967,Z6148,Z1967,Z1967⟩,⟨Z2779,Z7239,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5258 u79 79) u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2176,Z6428,Z2176,Z2176⟩,⟨Z2982,(R (R Z7659 u64 64) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4765 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1556,Z5575,Z1556,Z1556⟩,⟨(R u109 Z2320 109),Z6588,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3183⟩,⟨⟨(R u16 Z795 16),(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1772,Z5960,Z1772,Z1772⟩,⟨(R u113 Z2556 113),(R Z6794 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1155,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1155,Z1155⟩,⟨Z2009,Z6198,Z2009,Z2009⟩,⟨Z2822,Z7442,Z2822,Z2822⟩⟩,⟨⟨Z286,(R (R (R Z4148 u14 14) u78 78) u93 93),Z286,Z286⟩,⟨(R Z1330 u28 28),(R (R Z5306 u79 79) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2222 43),(R Z6476 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2998,(R (R Z7694 u28 28) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4854 u93 93) u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1580,(R (R Z5698 u56 56) u112 112),Z1580,Z1580⟩,⟨(R u109 Z2360 109),Z6622,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3208⟩,⟨⟨(R (R Z932 u81 81) u84 84),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1833,Z6012,Z1833,Z1833⟩,⟨Z2626,(R (R (R Z6847 u28 28) u64 64) u92 92),Z2626,Z2626⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2053,Z6332,Z2053,Z2053⟩,⟨Z2877,(R (R Z7523 u28 28) u92 92),Z2877,Z2877⟩⟩,⟨⟨Z342,(R (R Z4300 u56 56) u84 84),Z342,Z342⟩,⟨Z1358,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1358,Z1358⟩,⟨(R u107 Z2240 107),Z6518,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7746 u28 28) u92 92),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1616,(R Z5756 u112 112),Z1616,Z1616⟩,⟨(R u49 Z2495 49),Z6664,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3260⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R (R Z5110 u14 14) u78 78) u112 112),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1873,(R (R Z6062 u28 28) u92 92),Z1873,Z1873⟩,⟨(R Z2680 u84 84),(R Z6976 u88 88),(R Z2680 u84 84),(R Z2680 u84 84)⟩,Z3553⟩⟩,⟨⟨⟨Z185,Z3847,Z185,Z185⟩,⟨Z1218,(R (R Z5196 u79 79) u84 84),Z1218,Z1218⟩,⟨Z2091,Z6380,Z2091,Z2091⟩,⟨(R u113 Z2930 113),Z7630,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z363,(R Z4734 u79 79),Z363,Z363⟩,⟨Z1471,(R Z5473 u22 22),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R (R Z6556 u28 28) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u45 Z3115 45),Z7779,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z5061 u14 14) u78 78) u79 79),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5826,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2523 49),(R Z6706 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3313 u112 112)⟩,⟨⟨(R Z1065 u22 22),(R (R Z5126 u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1918 109),(R Z6100 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,(R Z7109 u88 88),Z2734,Z2734⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R Z5131 u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1939,Z6120,Z1939,Z1939⟩,⟨Z2762,Z7139,Z2762,Z2762⟩⟩,⟨⟨(R Z193 u84 84),Z3861,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5210 u22 22) u79 79),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R Z2100 u112 112),Z6392,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2959,(R (R (R Z7645 u28 28) u88 88) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1489,Z5519,Z1489,Z1489⟩,⟨(R u45 Z2307 45),(R (R (R Z6566 u28 28) u64 64) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3137 109),(R Z7790 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u16 Z726 16),(R (R (R Z5066 u14 14) u78 78) u79 79),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5855 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6719 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1143 u88 88),(R (R Z5148 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1985,Z6164,Z1985,Z1985⟩,⟨Z2807,(R (R Z7255 u28 28) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1307,(R (R Z5266 u79 79) u93 93),Z1307,Z1307⟩,⟨Z2201,(R Z6448 u64 64),Z2201,Z2201⟩,⟨Z2987,(R Z7665 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4773 u79 79) u93 93),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5638 u112 112),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3189⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1780,Z5980,Z1780,Z1780⟩,⟨(R u49 Z2579 49),(R Z6823 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1160,(R (R Z5166 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2021,Z6220,Z2021,Z2021⟩,⟨Z2834,(R (R (R Z7452 u28 28) u64 64) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z300,(R (R Z4160 u14 14) u78 78),Z300,Z300⟩,⟨Z1341,(R (R Z5329 u84 84) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R Z6488 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3031 107),(R Z7704 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z499,(R (R (R Z4905 u14 14) u78 78) u84 84),Z499,Z499⟩,⟨Z1585,(R Z5711 u93 93),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z957,(R (R (R Z5099 u14 14) u22 22) u78 78),Z957,Z957⟩,⟨Z1850,Z6022,Z1850,Z1850⟩,⟨Z2659,Z6853,Z2659,Z2659⟩,Z3506⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,⟨Z1192,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),Z1192,Z1192⟩,⟨Z2062,(R Z6348 u64 64),Z2062,Z2062⟩,⟨(R Z2888 u88 88),Z7536,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z351 u79 79),(R Z4456 u56 56),(R Z351 u79 79),(R Z351 u79 79)⟩,⟨(R Z1382 u28 28),(R (R Z5378 u56 56) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2245 43),(R (R Z6534 u28 28) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,(R (R Z7761 u28 28) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4926 u79 79) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1623 u79 79),(R Z5774 u112 112),(R Z1623 u79 79),(R Z1623 u79 79)⟩,⟨(R u113 Z2507 113),Z6680,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3292⟩,⟨⟨Z993,(R (R Z5115 u14 14) u78 78),Z993,Z993⟩,⟨Z1879,Z6072,Z1879,Z1879⟩,⟨(R u49 Z2699 49),(R (R Z6995 u28 28) u92 92),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R Z5135 u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1956,(R (R Z6132 u28 28) u92 92),Z1956,Z1956⟩,⟨Z2771,Z7191,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1276,(R (R Z5230 u79 79) u112 112),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6400 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2968,(R (R (R Z7650 u28 28) u88 88) u92 92),Z2968,Z2968⟩⟩,⟨⟨Z372,(R (R Z4756 u14 14) u78 78),Z372,Z372⟩,⟨Z1520,(R Z5532 u93 93),Z1520,Z1520⟩,⟨(R u45 Z2312 45),Z6574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u93 93),Z7815,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u16 Z782 16),(R (R (R Z5070 u14 14) u78 78) u79 79),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1742,(R Z5866 u112 112),Z1742,Z1742⟩,⟨(R u113 Z2549 113),(R Z6736 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1148,Z1148⟩,⟨Z1990,Z6176,Z1990,Z1990⟩,⟨Z2815,(R Z7399 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4056 u79 79),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1315,(R (R Z5281 u56 56) u79 79),Z1315,Z1315⟩,⟨Z2205,(R (R (R Z6456 u28 28) u88 88) u92 92),Z2205,Z2205⟩,⟨Z2991,(R Z7676 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4794 u84 84) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1573,(R Z5648 u56 56),Z1573,Z1573⟩,⟨Z2329,Z6608,Z2329,Z2329⟩,Z3199⟩,⟨⟨(R Z905 u22 22),(R (R (R Z5086 u14 14) u78 78) u84 84),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1789 43),(R (R Z5990 u28 28) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),(R (R Z6840 u28 28) u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1164,(R (R Z5170 u14 14) u78 78),Z1164,Z1164⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨Z2839,Z7492,Z2839,Z2839⟩⟩,⟨⟨Z320,(R (R (R Z4176 u14 14) u56 56) u78 78),Z320,Z320⟩,⟨Z1351,(R Z5339 u84 84),Z1351,Z1351⟩,⟨(R u107 Z2233 107),(R (R Z6496 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),(R (R Z7735 u28 28) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4909 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1589,(R Z5716 u93 93),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6646,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3239⟩,⟨⟨Z962,(R (R Z5103 u14 14) u78 78),Z962,Z962⟩,⟨Z1859,Z6034,Z1859,Z1859⟩,⟨Z2666,Z6892,Z2666,Z2666⟩,Z3522⟩⟩,⟨⟨⟨Z166,Z3817,Z166,Z166⟩,⟨(R Z1196 u88 88),(R (R (R Z5187 u14 14) u56 56) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2078,(R (R Z6362 u28 28) u92 92),Z2078,Z2078⟩,⟨(R Z2892 u88 88),(R Z7576 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u16 Z355 16),Z4628,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1403,(R (R Z5398 u84 84) u112 112),Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R (R Z6542 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3100 u92 92),(R (R (R Z7768 u28 28) u64 64) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),(R Z5016 u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1628 16),(R Z5792 u56 56),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2512 113),(R Z6688 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3299⟩,⟨⟨Z1001,(R (R Z5119 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1885,Z6084,Z1885,Z1885⟩,⟨(R u113 Z2714 113),Z7020,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1129,Z1129⟩,⟨Z1963,Z6140,Z1963,Z1963⟩,⟨Z2775,(R (R Z7205 u28 28) u92 92),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1284,(R Z5248 u79 79),Z1284,Z1284⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨Z2976,(R Z7655 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z386,(R (R Z4762 u14 14) u78 78),Z386,Z386⟩,⟨(R (R Z1540 u14 14) u22 22),Z5542,(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u109 Z2316 109),Z6582,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1768,(R (R Z5915 u28 28) u92 92),Z1768,Z1768⟩,⟨(R u113 Z2553 113),Z6779,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1152,(R (R Z5156 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1994,(R Z6188 u88 88),Z1994,Z1994⟩,⟨Z2819,(R Z7425 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z277,(R (R Z4136 u14 14) u78 78),Z277,Z277⟩,⟨Z1325,(R (R (R Z5303 u56 56) u79 79) u112 112),Z1325,Z1325⟩,⟨(R u43 Z2213 43),(R Z6468 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2995,(R (R Z7688 u28 28) u92 92),Z2995,Z2995⟩⟩,⟨⟨Z459,(R Z4838 u93 93),Z459,Z459⟩,⟨Z1577,(R Z5662 u93 93),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z6616,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3205⟩,⟨⟨Z927,(R (R (R Z5090 u14 14) u22 22) u78 78),Z927,Z927⟩,⟨(R u107 Z1827 107),Z6000,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),(R (R Z6844 u28 28) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1168,(R (R Z5175 u14 14) u78 78),Z1168,Z1168⟩,⟨Z2049,(R (R Z6312 u28 28) u92 92),Z2049,Z2049⟩,⟨Z2871,(R (R Z7511 u64 64) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z332,(R Z4220 u79 79),Z332,Z332⟩,⟨(R Z1355 u92 92),(R Z5362 u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2237 107),Z6508,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3047,(R (R (R Z7740 u28 28) u64 64) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4913 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1603,(R (R Z5748 u56 56) u93 93),Z1603,Z1603⟩,⟨(R u49 Z2491 49),Z6654,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3252⟩,⟨⟨Z982,(R (R Z5107 u14 14) u78 78),Z982,Z982⟩,⟨Z1866,(R Z6054 u88 88),Z1866,Z1866⟩,⟨(R Z2677 u84 84),(R (R (R Z6972 u28 28) u88 88) u92 92),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3546⟩⟩,⟨⟨⟨Z176,Z3825,Z176,Z176⟩,⟨Z1206,(R (R Z5191 u14 14) u78 78),Z1206,Z1206⟩,⟨Z2085,Z6372,Z2085,Z2085⟩,⟨(R u113 Z2921 113),(R Z7604 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z359,(R Z4704 u112 112),Z359,Z359⟩,⟨(R Z1410 u92 92),(R (R Z5413 u56 56) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),(R (R Z6550 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3104 u92 92),Z7772,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R (R Z5058 u14 14) u22 22) u78 78) u79 79),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1655,(R Z5811 u56 56),Z1655,Z1655⟩,⟨(R u113 Z2518 113),(R Z6698 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3308⟩,⟨⟨Z1042,(R (R (R Z5123 u14 14) u56 56) u78 78),Z1042,Z1042⟩,⟨Z1889,Z6094,Z1889,Z1889⟩,⟨(R u113 Z2725 113),Z7086,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),Z1139,Z1139⟩,⟨Z1976,Z6152,Z1976,Z1976⟩,⟨Z2780,Z7246,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5259 u79 79) u93 93),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2177,Z6432,Z2177,Z2177⟩,⟨Z2983,(R Z7660 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4766 u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1558,(R Z5580 u112 112),Z1558,Z1558⟩,⟨(R u109 Z2321 109),Z6590,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u16 Z796 16),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1774,Z5962,Z1774,Z1774⟩,⟨(R u113 Z2557 113),(R (R Z6796 u28 28) u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1156,(R (R (R Z5161 u14 14) u56 56) u78 78),Z1156,Z1156⟩,⟨Z2012,Z6202,Z2012,Z2012⟩,⟨Z2823,(R (R Z7444 u28 28) u92 92),Z2823,Z2823⟩⟩,⟨⟨Z289,(R (R Z4149 u14 14) u78 78),Z289,Z289⟩,⟨(R Z1333 u28 28),(R (R Z5308 u56 56) u79 79),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2224 43),(R Z6478 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),(R (R Z7695 u28 28) u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z485 u14 14),(R Z4858 u93 93),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1581,(R Z5699 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2361 109),(R Z6628 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨(R (R Z933 u81 81) u84 84),(R (R (R Z5094 u14 14) u22 22) u78 78),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨Z2628,Z6848,Z2628,Z2628⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1188,(R (R (R Z5179 u14 14) u56 56) u78 78),Z1188,Z1188⟩,⟨Z2054,Z6334,Z2054,Z2054⟩,⟨Z2878,(R (R Z7525 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z345,(R Z4312 u84 84),Z345,Z345⟩,⟨(R Z1359 u92 92),(R (R (R Z5369 u56 56) u84 84) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2241 107),Z6520,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R (R Z7747 u28 28) u64 64) u92 92),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4917 u14 14) u56 56) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1619 u79 79) u93 93),(R Z5757 u56 56),(R (R Z1619 u79 79) u93 93),(R (R Z1619 u79 79) u93 93)⟩,⟨(R u49 Z2499 49),(R Z6670 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3261⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R (R Z5111 u14 14) u56 56) u78 78),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1875,(R (R Z6064 u28 28) u92 92),Z1875,Z1875⟩,⟨Z2681,(R Z6980 u88 88),Z2681,Z2681⟩,Z3555⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3854,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1222 u22 22),(R (R Z5201 u79 79) u84 84),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z2094,Z6382,Z2094,Z2094⟩,⟨(R u113 Z2937 113),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z364 16),(R Z4740 u93 93),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1475,(R Z5482 u22 22),Z1475,Z1475⟩,⟨(R u107 Z2278 107),(R (R Z6558 u28 28) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3117 45),(R Z7781 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (R (R Z5062 u14 14) u78 78) u79 79) u93 93),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z5828 u56 56) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u49 Z2525 49),(R Z6708 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3314 u112 112)⟩,⟨⟨(R Z1067 u22 22),(R (R (R Z5127 u14 14) u78 78) u93 93),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1924 109),Z6102,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2756 u22 22) u56 56),(R Z7110 u88 88),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩,Z3598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26697 ok26697)
