import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s31882 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441009) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 9371765728147973521432) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 7600959377255090946100) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 9002947931467330224136) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 139648916504604) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 927841584031383580) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100948774286038799349235726) (lf 9371864829330008408128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449747505) (lf 9003056024455457079316) (lf 7449747505) (lf 7449747505))) (node (node (lf 9346855575561) (lf 1008911876090257472) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437512780695877238806) (lf 7527091324072197799966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 1044951121959649300) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544365527102) (lf 134155988795496) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563219) (lf 8264961079325340647440) (lf 2080563219) (lf 2080563219)) (node (lf 34638576148511) (lf 139650057355316) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 122609506648144) (lf 1728715) (lf 1728715)) (node (lf 3326259) (lf 9002866888664269963312) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1008889887468552216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668906181) (lf 7379562420672666271798) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 130851279847436) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403045515) (lf 12215148598) (lf 10403045515) (lf 10403045515)) (node (lf 11879678096) (lf 1008911876090232860) (lf 11879678096) (lf 11879678096)) (node (lf 8781650092016033906830) (lf 1144026463994839116) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306045013) (lf 107763280150566) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 97316511015049) (lf 6715299469142098378768) (lf 97316511015049) (lf 97316511015049)) (node (lf 9076653869361651826838) (lf 8265060166213724373022) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777875) (lf 14161576004) (lf 1777875) (lf 1777875)) (node (lf 3318163) (lf 828760198977306660) (lf 3318163) (lf 3318163))) (node (node (lf 1261056275853262856) (lf 9371954874934276915216) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1144019871287689374) (lf 12483231802) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843421) (lf 134154579509356) (lf 1843421) (lf 1843421)) (node (lf 3506497) (lf 855781792983531570) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 13221568645) (lf 13221568645)) (node (lf 10994520700901422022666) (lf 810742494416699420) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5167996939) (lf 1008906380142968886) (lf 5167996939) (lf 5167996939)) (node (lf 8255283307) (lf 855760902262603788) (lf 8255283307) (lf 8255283307))) (node (node (lf 95117487743115) (lf 15033983072) (lf 95117487743115) (lf 95117487743115)) (node (lf 133603213631667) (lf 1008922871206674460) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 1004407179635572744) (lf 5436448785) (lf 5436448785)) (node (lf 8121147447) (lf 12349472816) (lf 8121147447) (lf 8121147447))) (node (node (lf 82814444134824463330082835) (lf 79172890492944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8254873651) (lf 11543707692) (lf 8254873651) (lf 8254873651)) (node (lf 6510288981) (lf 950363985986175012) (lf 6510288981) (lf 6510288981)) (node (lf 3424537) (lf 855785095410728998) (lf 3424537) (lf 3424537))) (node (node (lf 1946378259) (lf 86871619387416) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 116561923440716) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 6125057697579801018376) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440975) (lf 9003056057440805912656) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208351879) (lf 107214463729692) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 14227767324) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 918836586618650682) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735147) (lf 127553281785876) (lf 8523735147) (lf 8523735147))) (node (node (lf 43432789811215) (lf 954870335600754742) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702591025331) (lf 109961766567966) (lf 134702591025331) (lf 134702591025331)) (node (lf 1008921229322190992) (lf 950340894765252622) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523833459) (lf 15570763880) (lf 8523833459) (lf 8523833459))) (node (node (lf 99516071190675) (lf 112159850332176) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959791645) (lf 900814491527741484) (lf 3959791645) (lf 3959791645)) (node (lf 1008925627771322520) (lf 116010826203184) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3260709) (lf 101166479147050) (lf 3260709) (lf 3260709))) (node (node (lf 10551960982613777367054) (lf 112160387203096) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7822338331541218279556) (lf 8264961099116549947444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 765686710691774472) (lf 1892515) (lf 1892515)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3178869) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 7379562404179991855128) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527523827993837576) (lf 918833288083767348) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443547845) (lf 81373255860236) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 10940039198) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634421388) (lf 1144014369366392860) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300559) (lf 8265096213702441074752) (lf 114912858300559) (lf 114912858300559)) (node (lf 7047094321) (lf 97867541135396) (lf 7047094321) (lf 7047094321))) (node (node (lf 44531361898505) (lf 918844288233209928) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 9371765731446508404766) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406036) (lf 14161313828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718399) (lf 828753601907441700) (lf 17114718399) (lf 17114718399))) (node (node (lf 10671562903) (lf 7527109330774125920272) (lf 10671562903) (lf 10671562903)) (node (lf 11732417495893935570974) (lf 112162400469046) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1663131) (lf 14966784108) (lf 1663131) (lf 1663131)) (node (lf 3522871) (lf 8781587024572645507120) (lf 3522871) (lf 3522871)))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 7046750245) (lf 10603446300) (lf 7046750245) (lf 7046750245)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032807) (lf 828752500785184780) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624500363) (lf 13087752250) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 954873077803057180) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 1144037459111116896) (lf 5436465229) (lf 5436465229)) (node (lf 16443662549) (lf 130853024677926) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697043081) (lf 684626316250775568) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115288719513) (lf 8265096195010743402526) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 15571083368) (lf 1777815) (lf 1777815)) (node (lf 3244301) (lf 1044936279626416164) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 10200776728) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592305) (lf 113262583201856) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 78074452492296) (lf 794719) (lf 794719)) (node (lf 3227973) (lf 114361558204496) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 1144021517400522768) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431499) (lf 927836086473162780) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893197963) (lf 7527136375461634375738) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 114358739402766) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787525) (lf 1597560) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061900174174208146) (lf 139646433427484) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510223377) (lf 14161117196) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 127555160834096) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 810742498980167724) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 1044957720103157796) (lf 6510288969) (lf 6510288969)) (node (lf 3375389) (lf 8560145025396877279270) (lf 3375389) (lf 3375389))) (node (node (lf 10671579283) (lf 711652312061558808) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 116562057658446) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 7674584199774221926408) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391829))) (node (node (node (lf 7305658333200028598407) (lf 107214866432028) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703013) (lf 819754091852234780) (lf 3288703013) (lf 3288703013)) (node (lf 114912724082829) (lf 8265096210403906191418) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 828752501322055700) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87420906365063) (lf 927843788759089210) (lf 87420906365063) (lf 87420906365063)) (node (lf 101716973625493) (lf 123155906297886) (lf 101716973625493) (lf 101716973625493)) (node (lf 679955) (lf 950350790370050062) (lf 679955) (lf 679955)) (node (lf 2056435) (lf 114361960628286) (lf 2056435) (lf 2056435))) (node (node (lf 117108257235077) (lf 9664659472) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557138461) (lf 8265069181109560524844) (lf 3557138461) (lf 3557138461)) (node (lf 1007691) (lf 1044951123838697520) (lf 1007691) (lf 1007691)) (node (lf 3260711) (lf 1098971775352274986) (lf 3260711) (lf 3260711))) (node (node (lf 999903581552459926) (lf 10201530392) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 7379535397975390371892) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 792708308456046600) (lf 1990851) (lf 1990851)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3342709) (lf 1597573) (lf 1597573)) (node (lf 1026919682161262724) (lf 864774699392434200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 1008905280631341108) (lf 128106595147973) (lf 128106595147973)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 864780749256523806) (lf 1138699) (lf 1138699)) (node (lf 3288702993) (lf 927843783054671900) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 8265060189303468556360) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657384043480219696) (lf 114360215797796) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 44533509398541) (lf 954875284275494988) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 974937) (lf 14161412144) (lf 974937) (lf 974937)) (node (lf 1843393) (lf 8781397866791225835556) (lf 1843393) (lf 1843393))) (node (node (lf 12282159251) (lf 9371783738148436525072) (lf 12282159251) (lf 12282159251)) (node (lf 106115691372703) (lf 12214796342) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321749) (lf 1044951124778221630) (lf 6510321749) (lf 6510321749)) (node (lf 3277117) (lf 9003056039848619868208) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 2483134469) (lf 2483134469)) (node (lf 3288637449) (lf 900806791724777500) (lf 3288637449) (lf 3288637449)) (node (lf 7969930299079227113608) (lf 9371846809433940754486) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860233) (lf 6494019602851450667020) (lf 860233) (lf 860233))) (node (node (lf 24740957921293) (lf 13423108168) (lf 24740957921293) (lf 24740957921293)) (node (lf 92487031301390908245950482) (lf 927853678659469340) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523123217) (lf 950349690455752712) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443547829) (lf 12349423658) (lf 16443547829) (lf 16443547829))) (node (node (lf 936828446616682632) (lf 9663905808) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717040857240) (lf 1144001175227400222) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827015) (lf 15973736558) (lf 1827015) (lf 1827015)) (node (lf 3457297) (lf 8560226089090658467876) (lf 3457297) (lf 3457297))) (node (node (lf 828746454143238280) (lf 900803493189877784) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575601) (lf 139650862661696) (lf 12953575601) (lf 12953575601)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 130854232637548) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 1053936882281627786) (lf 1144008871808172060) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 42336231399437) (lf 864793391090106426) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 8781695092272004923406) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 17047249022) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187605) (lf 6862963501421172195358) (lf 3557187605) (lf 3557187605)) (node (lf 123709085573321) (lf 122607895674892) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144050111280365750) (lf 12349489202) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46731190509587) (lf 94567664025616) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004372998013082) (lf 819749698234925100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 5973286937) (lf 1004399485067329574) (lf 5973286937) (lf 5973286937)) (node (lf 3359007) (lf 6567833617236861780010) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 8264916047727113371672) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 123159530176596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892581) (lf 828753600028393480) (lf 1892581) (lf 1892581)) (lf 3424599))) (node (node (node (lf 1677860873) (lf 113260637044764) (lf 1677860873) (lf 1677860873)) (node (lf 3020201997) (lf 918833285130780700) (lf 3020201997) (lf 3020201997)) (node (lf 121510062301325) (lf 7527172407557188288576) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877774) (lf 765693307761541140) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 113810124955783) (lf 1144021520219095098) (lf 113810124955783) (lf 113810124955783)) (node (lf 828761849185206420) (lf 6862999530218191224862) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1728659) (lf 950349691261059092) (lf 1728659) (lf 1728659)) (node (lf 16846315707) (lf 13154222148) (lf 16846315707) (lf 16846315707))) (node (node (lf 954846693886673028) (lf 7379508356586416799760) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1423172670111186972) (lf 102266661453876) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1827037) (lf 1071972721602969648) (lf 1827037) (lf 1827037)) (node (lf 3162411) (lf 801737497943359536) (lf 3162411) (lf 3162411))) (node (node (lf 303139) (lf 7600869289869380583448) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 936849886690279432) (lf 7852597349) (lf 7852597349)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 8265060162915189489688) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595147913) (lf 7527109351664846848054) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 107761535320076) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 4362477585) (lf 1144016568389681180) (lf 4362477585) (lf 4362477585)) (node (lf 8781650092566125297862) (lf 1144024264971583560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 93469628776486) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389090457605734408) (lf 1144037463741677664) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7010591510958326464662) (lf 7600959365160463040542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974919) (lf 1728696) (lf 974919) (lf 974919)) (node (lf 3227907) (lf 828759099465662500) (lf 3227907) (lf 3227907))) (node (node (lf 1253401) (lf 8265006115321614434320) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 112162668904506) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820701) (lf 1099000917376532542) (lf 6241820701) (lf 6241820701)) (node (lf 3375425) (lf 936849889508851762) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 107212047613968) (lf 4630814725) (lf 4630814725)) (node (lf 1333122667527847972) (lf 1008893184392282140) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 8560262142083443753096) (lf 927841586850152502) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108541542600) (lf 8560081960708442816524) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 81000834017446539126980612) (lf 14228676692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 133602945179827) (lf 1144026463994478620) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395977) (lf 1004399483054063624) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 127554758180906) (lf 2023543) (lf 2023543))) (node (node (lf 936845489248239752) (lf 900799095143366672) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4228341811) (lf 105564659515436) (lf 4228341811) (lf 4228341811)) (node (lf 1630359) (lf 1004399484933111844) (lf 1630359) (lf 1630359)) (node (lf 3227925) (lf 828759099599880230) (lf 3227925) (lf 3227925))) (node (node (lf 972878684850667656) (lf 1008889885857382424) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 581699) (lf 123158724870216) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (node (lf 3375437) (lf 8560226106682844512324) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 89620801110044) (lf 10134560903) (lf 10134560903)) (node (lf 3288703019) (lf 12885426204) (lf 3288703019) (lf 3288703019)) (node (lf 59928551661581) (lf 900822188109135930) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693645) (lf 96766955749396) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 1144021519816441908) (lf 1171471) (lf 1171471)) (node (lf 7852171301) (lf 98966650126366) (lf 7852171301) (lf 7852171301)) (node (lf 114912724066449) (lf 116007872856076) (lf 114912724066449) (lf 114912724066449)) (node (lf 13872496543863466164312) (lf 134152364916786) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 46731190509573) (lf 100065222246416) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362559533) (lf 9371783753541599313964) (lf 4362559533) (lf 4362559533)) (node (lf 14564368537) (lf 116009617686566) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 792727000153718826) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 100065759117336) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 139653010145376) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 8781397851398063046664) (lf 1876131) (lf 1876131)) (lf 3440987))) (node (node (node (lf 84122371432583) (lf 123156241842204) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318390292645) (lf 1144013269854748700) (lf 97318390292645) (lf 97318390292645)) (node (lf 990904631520952460) (lf 9371846814931498893376) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449976913) (lf 1098979474081218580) (lf 7449976913) (lf 7449976913))) (node (node (lf 927828394321764490) (lf 927847081589628992) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1098979476296204436) (lf 810734802398773278) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 102762089264516544363790356) (lf 122607895740436) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16779215068) (lf 130855843250256) (lf 16779215068) (lf 16779215068))) (node (node (lf 1237015) (lf 9371756716550672252944) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 113261777895476) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810587) (lf 116010422992946) (lf 1810587) (lf 1810587)) (node (lf 3162419) (lf 101166881800240) (lf 3162419) (lf 3162419))) (node (node (lf 1351843) (lf 6863008534118911098904) (lf 1351843) (lf 1351843)) (node (lf 15503843527) (lf 7822284277342989189172) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 3557138469) (lf 8264979098121896673304) (lf 3557138469) (lf 3557138469)) (node (lf 57729259987013) (lf 8265042163909842763828) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1044909887589253128) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 139651063988252) (lf 110511187370117) (lf 110511187370117)) (node (lf 96768634470564) (lf 954863182198259740) (lf 96768634470564) (lf 96768634470564)) (node (lf 100949364644900102929465358) (lf 7822347334334842257472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315726417) (lf 91270471270436) (lf 7315726417) (lf 7315726417))) (node (node (lf 26939175854093) (lf 1008913531800387648) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544503480342) (lf 7600878300367170224158) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 134704470204565) (lf 116008409726996) (lf 134704470204565) (lf 134704470204565)) (node (lf 14093884494345342271550) (lf 15972810860) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 2080563207) (lf 819734305072136208) (lf 2080563207) (lf 2080563207)) (node (lf 69823216705591) (lf 102266795671606) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 127557510299752) (lf 2056403) (lf 2056403)) (node (lf 3359031) (lf 882802291236175920) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 9371954879332323426328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 7527136373262611120182) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 134149814779916) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 12886352016) (lf 1144019866924613660) (lf 12886352016) (lf 12886352016)) (node (lf 1712209) (lf 1144027563506466894) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 114360350015526) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059465) (lf 6862873421732043227152) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 918821193455861790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827033) (lf 14161674320) (lf 1827033) (lf 1827033)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935))) (node (node (lf 1261056275853246472) (lf 1143993478646005776) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1144019871287656606) (lf 139650460008506) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 14832804045) (lf 76974940848136) (lf 14832804045) (lf 14832804045)) (node (lf 3522881) (lf 8781505960878864318514) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 878304191582781456) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380184383522) (lf 819749693805658140) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 13893214411) (lf 9371954895824997842998) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 8560226075896518934540) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 983075) (lf 112709673787531) (lf 112709673787531)) (node (lf 6863008549520194945170) (lf 1144030862041055260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510223433) (lf 950373879711924232) (lf 6510223433) (lf 6510223433)) (node (lf 8523800691) (lf 104465416306736) (lf 8523800691) (lf 8523800691))) (node (node (lf 10134659219) (lf 1143993478645252112) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124557991190806554) (lf 139649520484396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385289) (lf 1004407181514620964) (lf 5973385289) (lf 5973385289)) (node (lf 3473689) (lf 936849888703545382) (lf 3473689) (lf 3473689))) (node (node (lf 1946378251) (lf 6641539518842936737816) (lf 1946378251) (lf 1946378251)) (node (lf 46734412161093) (lf 123158993305676) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 6493992579054663139336) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457359) (lf 1071971067906326608) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 100066497314844) (lf 13355835527) (lf 13355835527)) (node (lf 3020251149) (lf 15033171996) (lf 3020251149) (lf 3020251149)) (node (lf 100344827939107644646129676) (lf 9371864826031473524794) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 9932996628) (lf 8523735143) (lf 8523735143))) (node (node (lf 43432789794823) (lf 1144021519950659638) (lf 43432789794823) (lf 43432789794823)) (node (lf 99517816152213) (lf 112160789856286) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322158224) (lf 14161133582) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523833451) (lf 1507436) (lf 8523833451) (lf 8523833451))) (node (node (lf 117108257235091) (lf 113259361976336) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362510381) (lf 7600977387255553949740) (lf 4362510381) (lf 4362510381)) (node (lf 761931) (lf 122607895969840) (lf 761931) (lf 761931)) (node (lf 3309861) (lf 855777394937020458) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572064459407374) (lf 113259898847256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 819754096281436212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 828759097586614280) (lf 1990891) (lf 1990891)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3228021) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 7527136356769936703512) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 99135754527527676485877768) (lf 8265069185507607035956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 6493920523659648335884) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 13087522846) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1450033) (lf 864793387331960860) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 9371900858127027437632) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657385143260479568) (lf 12349374500) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 44533509398543) (lf 927851487487967304) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802102669491) (lf 7084387480700872769566) (lf 135802102669491) (lf 135802102669491)) (node (lf 9002984002601856041108) (lf 14966620196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9408965512754617893054) (lf 7010510435711887654948) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893319) (lf 7600896307069098344464) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405495) (lf 113261912113206) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056347) (lf 130856850489454) (lf 2056347) (lf 2056347)) (node (lf 3391803) (lf 9002947953457562779696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 3288653833) (lf 810734797835190300) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035209) (lf 864791192066850870) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032807) (lf 8560027917512914272268) (lf 8121032807) (lf 8121032807))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 1008916274136809500) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523155985) (lf 950337595827666952) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662517) (lf 134151559610406) (lf 16443662517) (lf 16443662517))) (node (node (lf 114910844559501) (lf 9371630615761105649680) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115288703129) (lf 954849990474891294) (lf 106115288703129) (lf 106115288703129)) (node (lf 1728711) (lf 1728620) (lf 1728711) (lf 1728711)) (node (lf 3293453) (lf 101166076493860) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 810731499300290584) (lf 101715094446217) (lf 101715094446217)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 81372987424776) (lf 778319) (lf 778319)) (node (lf 3260741) (lf 1071971072872398928) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 107212584484888) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 954857684640038940) (lf 129205167038635) (lf 129205167038635)) (node (lf 15772246155) (lf 7600923351756606799930) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 127552879132686) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552868493) (lf 17046683683) (lf 112711552868493) (lf 112711552868493)) (node (lf 8929061901273685835922) (lf 94568603549726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 14966423564) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114783975) (lf 11812044848) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013756563) (lf 6862900443329807499280) (lf 12013756563) (lf 12013756563)) (node (lf 855786745484361882) (lf 9371756731943835041836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967257) (lf 116009483468836) (lf 8120967257) (lf 8120967257)) (node (lf 3391773) (lf 8560226090190170095654) (lf 3391773) (lf 3391773))) (node (node (lf 10671579275) (lf 9371657641756916432920) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 123159127523406) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 8560027915313891016712) (lf 876645) (lf 876645)) (lf 3473749))) (node (node (node (lf 1122313) (lf 105564055535644) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 837768490630152220) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 1008908579166224442) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773452495) (lf 8560027921910960783380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113809185431687) (lf 954870335869190202) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702591025317) (lf 10604183582) (lf 134702591025317) (lf 134702591025317)) (node (lf 1745107) (lf 116010825924622) (lf 1745107) (lf 1745107)) (node (lf 2056427) (lf 127556100358206) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 139647641436176) (lf 117110136316053) (lf 117110136316053)) (node (lf 11658630516849915559964) (lf 927836089292013612) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 614427) (lf 1044957720908464176) (lf 614427) (lf 614427)) (node (lf 3326247) (lf 828760199782613040) (lf 3326247) (lf 3326247))) (node (node (lf 999903581552459918) (lf 139648178307096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5302198343) (lf 7600896326860307644468) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 7674647250169005228040) (lf 1990819) (lf 1990819)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 8412526040113556504708) (lf 9371810764144247308312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 9371954894725486215220) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 93467883945996) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 11544059948) (lf 1006739467) (lf 1006739467)) (node (lf 4362477585) (lf 954865381221548060) (lf 4362477585) (lf 4362477585)) (node (lf 113813078204559) (lf 918844283200045128) (lf 113813078204559) (lf 113813078204559)) (node (lf 8255348851) (lf 127554355527716) (lf 8255348851) (lf 8255348851))) (node (node (lf 44533509398537) (lf 1144026463994478627) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 729111) (lf 14966718512) (lf 729111) (lf 729111)) (node (lf 17047486656) (lf 6494019616045590200356) (lf 17047486656) (lf 17047486656))) (node (node (lf 10671546503) (lf 7379562399781945344016) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1044957721847988286) (lf 6510321741) (lf 6510321741)) (node (lf 3309885) (lf 1071953475720282160) (lf 3309885) (lf 3309885)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 7046832165) (lf 918821190502694940) (lf 7046832165) (lf 7046832165)) (node (lf 8560226109437932765320) (lf 8265060179407863906358) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8121032777) (lf 7010528436916257636364) (lf 8121032777) (lf 8121032777))) (node (node (lf 42333143965709) (lf 13423370312) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 954875276826345500) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223439) (lf 1004392885984198664) (lf 6510223439) (lf 6510223439)) (node (lf 16443416757) (lf 104465013653546) (lf 16443416757) (lf 16443416757))) (node (node (lf 7674638247921714299016) (lf 810727101253779472) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105565532897432) (lf 98967589650476) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023647) (lf 950350791846445092) (lf 2023647) (lf 2023647)) (node (lf 3522833) (lf 1044925280752042020) (lf 3522833) (lf 3522833))) (node (node (lf 972861642219094152) (lf 918817891967795224) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526449) (lf 112163608428616) (lf 12953526449) (lf 12953526449)) (node (lf 1827023) (lf 93467615510536) (lf 1827023) (lf 1827023)) (node (lf 3408201) (lf 8781695118660283990078) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1006706695) (lf 918841536568459288) (lf 1006706695) (lf 1006706695)) (node (lf 8633913990596238000266) (lf 12080021532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 59928820162629) (lf 7527172404258653405242) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 90169885884436) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401546) (lf 878304193998700596) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171315) (lf 8264916051025648255006) (lf 7852171315) (lf 7852171315)) (node (lf 114912858284177) (lf 950363984375562252) (lf 114912858284177) (lf 114912858284177)) (node (lf 13872496543863466164312) (lf 104465550524466) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 29139004497941) (lf 774698308798349328) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126002723126591642) (lf 9371765739143089799212) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8120901657) (lf 116010826121254) (lf 8120901657) (lf 8120901657)) (node (lf 3408159) (lf 7231916403891613597738) (lf 3408159) (lf 3408159))) (node (node (lf 837756402512576650) (lf 774702706844860440) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 14228062292) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925349) (lf 7010510420318724866056) (lf 1925349) (lf 1925349)) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 116559171977244) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315234853) (lf 927840484519739420) (lf 7315234853) (lf 7315234853)) (node (lf 990906280989769924) (lf 7600959383852160712768) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139654017663182) (lf 792714905525813268) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 711647915559436422) (lf 918841539252813888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1098979476296319140) (lf 7379508364282998194206) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1744981) (lf 950350790772703252) (lf 1744981) (lf 1744981)) (node (lf 16846250171) (lf 134153572876356) (lf 16846250171) (lf 16846250171))) (node (node (lf 954862087250813074) (lf 7600869285471334072336) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 116010826219570) (lf 1810643) (lf 1810643)) (node (lf 3244331) (lf 8781451916583824146480) (lf 3244331) (lf 3244331))) (node (node (lf 319523) (lf 8264952076524132401176) (lf 319523) (lf 319523)) (node (lf 13893181639) (lf 7379562419573154644020) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 1044936277747367944) (lf 7047258181) (lf 7047258181)) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 918817894920978456) (lf 100066766635142) (lf 100066766635142)) (node (lf 119311039013061) (lf 8264979114614571089974) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 114358605185036) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403029131) (lf 12080144436) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766673) (lf 918839882200645660) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191291231262545068174) (lf 8265069198701746569292) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 96768163708966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 684626310076760080) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 8265042151815214858270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 581655) (lf 1827000) (lf 581655) (lf 581655)) (node (lf 3252619) (lf 7674638258362913259556) (lf 3252619) (lf 3252619))) (node (node (lf 1261021641035644936) (lf 900799098364952592) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 140200551833759) (lf 113262180548666) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241755165) (lf 127557509677160) (lf 6241755165) (lf 6241755165)) (node (lf 3408193) (lf 1044936280565940274) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9463472261) (lf 13087408144) (lf 9463472261) (lf 9463472261)) (node (lf 1333122667527847944) (lf 86869471903772) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1663051) (lf 9371873831031705026614) (lf 1663051) (lf 1663051)) (node (lf 15638249672) (lf 792710507479302156) (lf 15638249672) (lf 15638249672))) (node (node (lf 81000834017453136398098442) (lf 15033172003) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816485367955) (lf 1008919572671741980) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436448841) (lf 116010825875464) (lf 5436448841) (lf 5436448841)) (node (lf 8121147507) (lf 11409391658) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 918813493921284112) (lf 3422724115) (lf 3422724115)) (node (lf 4228341803) (lf 109962706092076) (lf 4228341803) (lf 4228341803)) (node (lf 2023575) (lf 950357388916310052) (lf 2023575) (lf 2023575)) (node (lf 3293461) (lf 7674638259462424887334) (lf 3293461) (lf 3293461))) (node (node (lf 972878684850651272) (lf 83570937004056) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1614019) (lf 13422755912) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391821) (lf 936856481880997956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 1335324) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 13422362652) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947140) (lf 9371846811632964010042) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 97866467393556) (lf 7315497005) (lf 7315497005))) (node (node (lf 17043571204107) (lf 864791194952532022) (lf 17043571204107) (lf 17043571204107)) (node (lf 7852171285) (lf 100066161770526) (lf 7852171285) (lf 7852171285)) (node (lf 123709085556881) (lf 122604942622732) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264484952) (lf 12752191550) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801187861) (lf 102264245534736) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362559517) (lf 7527172396562072010796) (lf 4362559517) (lf 4362559517)) (node (lf 15101272265) (lf 1071972720931880998) (lf 15101272265) (lf 15101272265)) (node (lf 3522847) (lf 8781442906086034505770) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 102264782405656) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125907840311429) (lf 17046683768) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 6494019600652427411464) (lf 1925351) (lf 1925351)) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 123151745310748) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390292621) (lf 837769590141796380) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989720716) (lf 7600977398250670227520) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7449976881) (lf 8560226080294565445652) (lf 7449976881) (lf 7449976881))) (node (node (lf 927828394321764486) (lf 954870336271843392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 9371756724247253647390) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1004407180440879124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2089087) (lf 134154378182736) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 6863008529720864587792) (lf 2080579607) (lf 2080579607)) (node (lf 35738356211743) (lf 116560312827956) (lf 35738356211743) (lf 35738356211743)) (node (lf 1827019) (lf 116011228921918) (lf 1827019) (lf 1827019)) (node (lf 3227955) (lf 1071957878195994672) (lf 3227955) (lf 3227955))) (node (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 13893165191) (lf 8265006135112823734324) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 8560226073697495678984) (lf 7315693605) (lf 7315693605)) (lf 3342701))))) (node (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 88255274414894044026257412) (lf 837753101628162072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 900818889574252596) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 8781695088973470040072) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 774706000279396382) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768634470540) (lf 1008906378532012060) (lf 96768634470540) (lf 96768634470540)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315726385) (lf 93469494558756) (lf 7315726385) (lf 7315726385))) (node (node (lf 44531361898509) (lf 1144019869408149568) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015777091763) (lf 8264961087021922041886) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406084) (lf 1071972719723921428) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 115457101795695841518534718) (lf 16375513196) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691241495) (lf 9371765723749927010320) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705567) (lf 105565330604086) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 127558315606120) (lf 1728667) (lf 1728667)) (node (lf 3424567) (lf 8560226095687728234544) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 1143997876692516888) (lf 3288653861) (lf 3288653861)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 6272631652368769122316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (node (lf 105564995944592) (lf 918844280247222300) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523156041) (lf 1008922872817385556) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724918087124272316468) (lf 127554489745446) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 114910844559503) (lf 7526956208386795044880) (lf 114910844559503) (lf 114910844559503)) (node (lf 106115288719541) (lf 927828392710619166) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777863) (lf 14966980688) (lf 1777863) (lf 1777863)) (node (lf 3547567) (lf 855785095276511268) (lf 3547567) (lf 3547567))) (node (node (lf 84122774184073) (lf 711652306021744664) (lf 84122774184073) (lf 84122774184073)) (node (lf 1144019321196298398) (lf 109964048269376) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1810645) (lf 828739306377019400) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 1044939579503476798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 878307490117713936) (lf 11074117765) (lf 11074117765)) (node (lf 10994736873683535806474) (lf 900814488306286620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 15772262603) (lf 1144014369366933558) (lf 15772262603) (lf 15772262603)) (node (lf 8255299691) (lf 8781695091172493295628) (lf 8255299691) (lf 8255299691))) (node (node (lf 112711552835723) (lf 1335416) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061901273753084066) (lf 123153356161052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750363153) (lf 1044951121154342920) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 107763951239216) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 6862999537914772619308) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901717) (lf 950367284521107492) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 1044936279760633894) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 7084261376612771282968) (lf 3959660571) (lf 3959660571)) (node (lf 55531042086981) (lf 13691191372) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305041) (lf 828752500516749320) (lf 15101305041) (lf 15101305041)) (node (lf 3539279) (lf 1098992666073202768) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11208417415) (lf 107214597963804) (lf 11208417415) (lf 11208417415)) (node (lf 7315234859) (lf 983068) (lf 7315234859) (lf 7315234859)) (node (lf 100344827939109294114897932) (lf 927843785873408058) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927759) (lf 130851816718356) (lf 7449927759) (lf 7449927759))) (node (node (lf 87420906365067) (lf 900827140340645946) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573477) (lf 113260301500446) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 14966439950) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523833403) (lf 15973417070) (lf 8523833403) (lf 8523833403))) (node (node (lf 117110136283283) (lf 116557896908816) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362510365) (lf 8265060173910305767468) (lf 4362510365) (lf 4362510365)) (node (lf 1007709) (lf 950363986791481392) (lf 1007709) (lf 1007709)) (node (lf 3326245) (lf 936842188229836842) (lf 3326245) (lf 3326245))) (node (node (lf 105014032031887) (lf 116558433779736) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412670170696942895236) (lf 9371765743541136310324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 7674638242969750470664) (lf 1925315) (lf 1925315)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3277173) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049378) (lf 7600923333064909127704) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99135754527527676485861384) (lf 927840487338524724) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 7674512144379207122956) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803498022609030) (lf 810737553727979550) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 4362477613) (lf 900822184887795740) (lf 4362477613) (lf 4362477613)) (node (lf 114912858267791) (lf 1144019866925072448) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657385143260479536) (lf 104464611000356) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 26939175837705) (lf 1144024269602144328) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091751) (lf 8264979101420431556638) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 14966636582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089185) (lf 7674593222366639472676) (lf 2089185) (lf 2089185))) (node (node (lf 12282175639) (lf 8264979093723850162192) (lf 12282175639) (lf 12282175639)) (node (lf 106115691405471) (lf 116560447045686) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 134154580066420) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178813) (lf 1044931877821808688) (lf 3178813) (lf 3178813)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 7046832167) (lf 819741997224149020) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906121) (lf 9371810780636921724982) (lf 128107668906121) (lf 128107668906121)) (node (lf 8121032777) (lf 738667311950757900) (lf 8121032777) (lf 8121032777))) (node (node (lf 1155085) (lf 12885450816) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 109959216431132) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412361) (lf 950340894362599432) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706483601589) (lf 96768432144426) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114910844559497) (lf 711647907975233552) (lf 114910844559497) (lf 114910844559497)) (node (lf 105565532897460) (lf 1008893186003435550) (lf 105565532897460) (lf 105565532897460)) (node (lf 2023635) (lf 1826924) (lf 2023635) (lf 2023635)) (node (lf 3375377) (lf 1098979475154960420) (lf 3375377) (lf 3375377))) (node (node (lf 119309428007061) (lf 819738698689249304) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 123158187999296) (lf 106115691389105) (lf 106115691389105)) (node (lf 1040479) (lf 7674512142180183867400) (lf 1040479) (lf 1040479)) (node (lf 3293509) (lf 127555697737832) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221798021) (lf 13087473688) (lf 13221798021) (lf 13221798021)) (node (lf 837764100167843978) (lf 1008900880973791260) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8634004080183119200394) (lf 7822284280641524072506) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 130851414065166) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835717) (lf 17046986878) (lf 112711552835717) (lf 112711552835717)) (node (lf 1482805) (lf 6641602572536254922782) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1004392886252634124) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114783927) (lf 130853695766576) (lf 17114783927) (lf 17114783927))) (node (node (lf 7748434236364146507923) (lf 711647914015047696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 6863008545114027376684) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288921) (lf 122606553235492) (lf 6510288921) (lf 6510288921)) (node (lf 3440925) (lf 1044926380263669798) (lf 3440925) (lf 3440925))) (node (node (lf 12550660251) (lf 94568200896536) (lf 12550660251) (lf 12550660251)) (node (lf 117111747322053) (lf 13825409102) (lf 117111747322053) (lf 117111747322053)) (node (lf 942187) (lf 8781388844198808289288) (lf 942187) (lf 942187)) (lf 3539285))) (node (node (node (lf 4899020807) (lf 107215269134364) (lf 4899020807) (lf 4899020807)) (node (lf 3288702989) (lf 864790088797028380) (lf 3288702989) (lf 3288702989)) (node (lf 121510062301381) (lf 9371954898024021098554) (lf 121510062301381) (lf 121510062301381)) (node (lf 1144045712696983758) (lf 9002749779680795328532) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124972175) (lf 1008913531397734458) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702591025301) (lf 139648580960286) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728707) (lf 122607895691278) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 114362363281476) (lf 2056379) (lf 2056379))) (node (node (lf 117110136283269) (lf 6715425569931664982032) (lf 117110136283269) (lf 117110136283269)) (node (lf 1423172670513905708) (lf 1144008871808794668) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1007643) (lf 116010288775216) (lf 1007643) (lf 1007643)) (node (lf 3457321) (lf 7010564485504485965872) (lf 3457321) (lf 3457321))) (node (node (lf 999903581552427150) (lf 6862999526919656341528) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 6912811079) (lf 8264979113515059462196) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 8560090965708674318344) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 8265042148516679974936) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1144013269855305780) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 96766418878476) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 1144008871808172067) (lf 2885787659) (lf 2885787659)) (node (lf 532529) (lf 1008908577555300380) (lf 532529) (lf 532529)) (node (lf 131405532717199) (lf 8265069196502723313736) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679219) (lf 11006738468) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389090457605750796) (lf 1144026468625399884) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105015642841255) (lf 8265006123018195828766) (lf 105015642841255) (lf 105015642841255)) (node (lf 680007) (lf 14161428530) (lf 680007) (lf 680007)) (node (lf 3187075) (lf 8560054952304818077732) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 7527136352371890192400) (lf 12282224791) (lf 12282224791)) (node (lf 105015911309471) (lf 105565599039546) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321693) (lf 122608298065982) (lf 6510321693) (lf 6510321693)) (node (lf 3244351) (lf 1098975073887158320) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 7046733833) (lf 927828389891653660) (lf 7046733833) (lf 7046733833)) (node (lf 8560262138234951729288) (lf 918834387595395126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542600) (lf 765688909715030028) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217805837) (lf 13691805772) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816619602099) (lf 1008918473160097820) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750412305) (lf 1004393985495842824) (lf 53331750412305) (lf 53331750412305)) (node (lf 134705544077493) (lf 107763548586026) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 936845489248256140) (lf 819734300642738192) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105565532881048) (lf 100067101294636) (lf 105565532881048) (lf 105565532881048)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 3358995) (lf 8781695104366632828964) (lf 3358995) (lf 3358995))) (node (node (lf 972878684850667668) (lf 927825091356753944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115624272048) (lf 113263120072776) (lf 106115624272048) (lf 106115624272048)) (node (lf 2089183) (lf 96766150443016) (lf 2089183) (lf 2089183)) (node (lf 3424585) (lf 1098982770468552766) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 954870333587488792) (lf 4765048839) (lf 4765048839)) (node (lf 1053944578863022218) (lf 12214255644) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535388872717) (lf 7600959380553625829434) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 91269397528596) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 878307492533633076) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412501) (lf 774706005379743774) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709085573265) (lf 1004407179904008204) (lf 123709085573265) (lf 123709085573265)) (node (lf 1693419988264583272) (lf 114361155321906) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 46731190542357) (lf 9371720687753653223440) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 8264979109117012951084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272277) (lf 122607895887910) (lf 15101272277) (lf 15101272277)) (node (lf 3440927) (lf 7674638261661448142890) (lf 3440927) (lf 3440927))) (node (node (lf 1946329101) (lf 9371720692151699734552) (lf 1946329101) (lf 1946329101)) (node (lf 117111478853765) (lf 139652204838996) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885)) (lf 3359067))) (node (node (node (lf 4899086345) (lf 116561319460892) (lf 4899086345) (lf 4899086345)) (node (lf 59926403915789) (lf 1008905279020367900) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 7822320312737077985344) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630414) (lf 9002812830075578630164) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7600770206283894702214) (lf 927847081589604387) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098979476296319124) (lf 7600869293167915466782) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 64327135043605) (lf 950357387842568212) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056437) (lf 127557308317776) (lf 2056437) (lf 2056437))) (node (node (lf 954862087049461892) (lf 8264952072126085890064) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 109963242962996) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 1004407182454145074) (lf 1810635) (lf 1810635)) (node (lf 3260715) (lf 936849889374634032) (lf 3260715) (lf 3260715))) (node (node (lf 352291) (lf 810731503863889944) (lf 352291) (lf 352291)) (node (lf 15503794375) (lf 7527136372163099492404) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 101164197445640) (lf 7047258149) (lf 7047258149)) (lf 3178861)))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 1335435) (lf 1335435)) (node (lf 126456052375714) (lf 8265096191712208519192) (lf 126456052375714) (lf 126456052375714)) (node (lf 128107132035269) (lf 837769594302578742) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 127552744914956) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 105564995944592) (lf 927847081589604380) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297806) (lf 8265096220299510841420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 97867675353126) (lf 2007157) (lf 2007157))) (node (node (lf 97316511015053) (lf 5829855753602429288464) (lf 97316511015053) (lf 97316511015053)) (node (lf 9076653869361651925142) (lf 900806794946347038) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 974871) (lf 14161526846) (lf 974871) (lf 974871)) (node (lf 3285391) (lf 8560081973902582349860) (lf 3285391) (lf 3285391))) (node (node (lf 10330573011789929414664) (lf 8265069165716397735952) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864796144299327646) (lf 116560715481146) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 1071984268823871592) (lf 15101305045) (lf 15101305045)) (node (lf 3440961) (lf 101167016017970) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 810737552788455440) (lf 10000343173) (lf 10000343173)) (node (lf 1333122667527831560) (lf 1144001175226662940) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 5302231115) (lf 8265096208204882935862) (lf 5302231115) (lf 5302231115)) (node (lf 15638233288) (lf 9002803818478277361676) (lf 15638233288) (lf 15638233288))) (node (node (lf 81000834017453136196747268) (lf 15033720928) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 133603213615283) (lf 113257751363612) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510223437) (lf 122607895642120) (lf 6510223437) (lf 6510223437)) (node (lf 8523817079) (lf 134151828045866) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422740499) (lf 927820693310242832) (lf 3422740499) (lf 3422740499)) (node (lf 8254906427) (lf 113261241024556) (lf 8254906427) (lf 8254906427)) (node (lf 9076798002143725928598) (lf 116010826104868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3375385) (lf 8560081975002093977638) (lf 3375385) (lf 3375385))) (node (node (lf 1269787) (lf 1143997876691763224) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 139651399532616) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 9127690248) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457357) (lf 1044949470007853136) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355786375) (lf 548892) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 13690830876) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344237589254090412032012) (lf 7600977394952135344186) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429720636300764741676) (lf 12349243412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 17043571204103) (lf 878307492667850806) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716973740197) (lf 102265185058846) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 1071972719187050508) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988130267224) (lf 13154844740) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 83417800140907063963435012) (lf 105562780467216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857197) (lf 7600959372857044434988) (lf 3959857197) (lf 3959857197)) (node (lf 15101272217) (lf 122607895920682) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 9002803834970951778346) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 105563317338136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377182341) (lf 6863008549512073887796) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990887) (lf 7674611221371986198536) (lf 1990887) (lf 1990887)) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 10939727900) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 864791188308672540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 7822338327135587500096) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 936830093601931284) (lf 7449944145) (lf 7449944145))) (node (node (lf 927828394254614662) (lf 1008911876090232867) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512784544503578662) (lf 6863008537417445982238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 134704738771141) (lf 950367283447365652) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093884496544902529118) (lf 15570141288) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910023) (lf 7084369458605781860368) (lf 1677910023) (lf 1677910023)) (node (lf 69823350956087) (lf 123157382692916) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056415) (lf 116011631575108) (lf 2056415) (lf 2056415)) (node (lf 3277107) (lf 7674701315354766327856) (lf 3277107) (lf 3277107))) (node (node (lf 1400995) (lf 8264961083723387158552) (lf 1400995) (lf 1400995)) (node (lf 15503777927) (lf 864790092555223092) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 936823496532164616) (lf 7852564549) (lf 7852564549)) (lf 3285391))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506545) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 9371783742546483036184) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877828) (lf 9371846808334429126708) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 78074720927756) (lf 15638241445) (lf 15638241445))) (node (node (lf 684626317392527492) (lf 774706001822973982) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119165653132) (lf 100063611633692) (lf 95119165653132) (lf 95119165653132)) (node (lf 100949364644899552838074382) (lf 9371873836529263165504) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315529777) (lf 96768029491236) (lf 7315529777) (lf 7315529777))) (node (node (lf 26939175854089) (lf 1144021520621748288) (lf 26939175854089) (lf 26939175854089)) (node (lf 101717107957927) (lf 819742001653530654) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 1098994317488193556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783935) (lf 6494001601647080685604) (lf 17114783935) (lf 17114783935))) (node (node (lf 10268893331) (lf 7084387473004291375120) (lf 10268893331) (lf 10268893331)) (node (lf 69823216672799) (lf 109963377180726) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 14161477740) (lf 2056395) (lf 2056395)) (node (lf 3506487) (lf 936845486764720176) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 2617548809) (lf 774706000279355420) (lf 2617548809) (lf 2617548809)) (node (lf 128107668971721) (lf 7822284278442500816950) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 6493992581253686394892) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 12483584058) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9371954912317672259668) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724904574675183108148) (lf 11140956198) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 97316510998665) (lf 8264825971336519286800) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107974297) (lf 9371873817837565493278) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023641) (lf 15570985064) (lf 2023641) (lf 2023641)) (node (lf 3178765) (lf 936849888569327652) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462613) (lf 774702701744455704) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 112163071557696) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 7674476113383164837896) (lf 1810637) (lf 1810637)) (node (lf 3178821) (lf 1044949475108126800) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 900827137522073616) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 918828887084204060) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13758980235) (lf 7379562422871689527354) (lf 13758980235) (lf 13758980235)) (node (lf 7449960523) (lf 96766553096206) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743109) (lf 983107) (lf 95117487743109) (lf 95117487743109)) (node (lf 8929043885775664726162) (lf 1144037459110920220) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436416017) (lf 1044957718224109576) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 114361021104176) (lf 17114783987) (lf 17114783987))) (node (node (lf 12013707411) (lf 6641539514444890226704) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 8264952087519248678956) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 1044951123033391140) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 101166210711590) (lf 3522841) (lf 3522841))) (node (node (lf 3959676955) (lf 8264852997332330070040) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 139651667968076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101272273) (lf 7010501413119470108680) (lf 15101272273) (lf 15101272273)) (node (lf 3375445) (lf 1071984262045859944) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13356032135) (lf 102265520603164) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 17046683676) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082885) (lf 9371873833230728282170) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 6567779561946705330196) (lf 8523735119) (lf 8523735119))) (node (node (lf 113809185431691) (lf 918841538850160698) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702322573461) (lf 116558836432926) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 950349690858405902) (lf 696403) (lf 696403)) (node (lf 2089211) (lf 16376070260) (lf 2089211) (lf 2089211))) (node (node (lf 99516071190661) (lf 123154966773776) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362444829) (lf 9371864818334892130348) (lf 4362444829) (lf 4362444829)) (node (lf 761883) (lf 1004407182319927344) (lf 761883) (lf 761883)) (node (lf 3227943) (lf 1044928579286925354) (lf 3227943) (lf 3227943))) (node (node (lf 999886538786652302) (lf 123155503644696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670172895966150788) (lf 7084387492795500675124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 8560081958509419560968) (lf 1925283) (lf 1925283)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3309941) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 7822284261949826400280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 8265096207105371308084) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803498022609028) (lf 878300893987373086) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 401453) (lf 918836583665713180) (lf 401453) (lf 401453)) (node (lf 131405666967695) (lf 7600977402648716738632) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385142991847472) (lf 107763145932836) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 44531361882121) (lf 927853686511222860) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802505339063) (lf 837756400163045406) (lf 135802505339063) (lf 135802505339063)) (node (lf 729159) (lf 14161362986) (lf 729159) (lf 729159)) (node (lf 2089153) (lf 8560036937906308562980) (lf 2089153) (lf 2089153))) (node (node (lf 10671546515) (lf 837748703581650960) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 123157516910646) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 1004410481794383934) (lf 1810525) (lf 1810525)) (node (lf 3244349) (lf 8781695110963702595632) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 837756396002066460) (lf 7046750217) (lf 7046750217)) (node (lf 8560262142083443769540) (lf 900819989085880374) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 991337) (lf 828753600296828940) (lf 991337) (lf 991337))) (node (node (lf 15944059559941) (lf 13087801408) (lf 15944059559941) (lf 15944059559941)) (node (lf 92487031319406406334308386) (lf 1144024264971190300) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465225) (lf 14161084424) (lf 5436465225) (lf 5436465225)) (node (lf 16443547861) (lf 97867943788586) (lf 16443547861) (lf 16443547861))) (node (node (lf 792713258540826760) (lf 774698303697944592) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864792845495992472) (lf 9371954882630858309662) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728663) (lf 15973638254) (lf 1728663) (lf 1728663)) (node (lf 3440913) (lf 8560145024297365651492) (lf 3440913) (lf 3440913))) (node (node (lf 119309428007049) (lf 837753097467166744) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575609) (lf 12885884992) (lf 12953575609) (lf 12953575609)) (node (lf 778271) (lf 90169080578056) (lf 778271) (lf 778271)) (node (lf 3211591) (lf 1071984267011932264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7231862348606289805445) (lf 878304192119652376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1053944578930204834) (lf 94566053412892) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1679437) (lf 8265006138411358617658) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8781505941087655018510) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 17046683715) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187621) (lf 6715389548831227346974) (lf 3557187621) (lf 3557187621)) (node (lf 114912858316945) (lf 116010825908236) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577781943) (lf 134152230699056) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 9371657637358869921808) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 8264961094718503436332) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901705) (lf 1071979317867429924) (lf 8120901705) (lf 8120901705)) (node (lf 3522845) (lf 8781695105466144456742) (lf 3522845) (lf 3522845))) (node (node (lf 12550627475) (lf 6862963498122637312024) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 139651802185806) (lf 125907840344261) (lf 125907840344261)) (node (lf 106994141370981130044981282) (lf 6494001586253917896712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359063))) (node (node (node (lf 13745036271621) (lf 112163272884252) (lf 13745036271621) (lf 13745036271621)) (node (lf 7315267629) (lf 900818886352863260) (lf 7315267629) (lf 7315267629)) (node (lf 114912724033677) (lf 1144016568390189114) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017663206) (lf 6494019607249497178132) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 113810124955787) (lf 1144016570873266234) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 6715425577628246376478) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 14161182740) (lf 1990867) (lf 1990867)) (node (lf 17114816699) (lf 127556503011396) (lf 17114816699) (lf 17114816699))) (node (node (lf 810731505810817156) (lf 6862999522521609830416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1423169371576303644) (lf 100067638165556) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 104576584825608356753915930) (lf 122607358541872) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522857) (lf 7674647272159237783600) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140077751713934) (lf 7084360455804573614104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4899528711) (lf 837768494790950964) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069)) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 10847144912192639614982) (lf 9371846792941266337816) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614601) (lf 7084387493895012302902) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 12349177868) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 12080021539) (lf 2885804043) (lf 2885804043)) (node (lf 401425) (lf 102262634922012) (lf 401425) (lf 401425)) (node (lf 131405532684431) (lf 1008916275747618888) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 134151425392676) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750792) (lf 1144030866671910996) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135801968418983) (lf 7527172388865490616350) (lf 135801968418983) (lf 135801968418983)) (node (lf 679959) (lf 14966734898) (lf 679959) (lf 679959)) (node (lf 3195139) (lf 765702103854563364) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 7600923328666862616592) (lf 12282159239) (lf 12282159239)) (node (lf 140200551866551) (lf 109963645616186) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 1071979319612260414) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 855785096216035378) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 878285499884830736) (lf 4630683653) (lf 4630683653)) (node (lf 7046832137) (lf 954849988058529820) (lf 7046832137) (lf 7046832137)) (node (lf 8560262142083443769480) (lf 9371864823832450269238) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638249700) (lf 7231916387398939181068) (lf 15638249700) (lf 15638249700))) (node (node (lf 80999653353768227677749252) (lf 13826023502) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 100617462112403) (lf 112158239719452) (lf 100617462112403) (lf 100617462112403)) (node (lf 5436465169) (lf 950356287525617672) (lf 5436465169) (lf 5436465169)) (node (lf 1103514964915290292) (lf 114360618450986) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 936845489248256136) (lf 837748699420655632) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 1531963) (lf 102266124582956) (lf 1531963) (lf 1531963)) (node (lf 2023623) (lf 950356289404665892) (lf 2023623) (lf 2023623)) (node (lf 3178773) (lf 9003056033251550101540) (lf 3178773) (lf 3178773))) (node (node (lf 7969822186296669536392) (lf 954846689523630104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 565315) (lf 116561655005256) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 12349145096) (lf 1826975) (lf 1826975)) (node (lf 3457353) (lf 9003083069142965534782) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 1144021517937393688) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 12482723868) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 8265042167208377647162) (lf 59928820162573) (lf 59928820162573)) (node (lf 1126030764498567338) (lf 93468420816916) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 918828891648401540) (lf 918841538447507508) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557072917) (lf 9371720695450234617886) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556937) (lf 1044951121422778380) (lf 123709085556937) (lf 123709085556937)) (node (lf 1693419988264583256) (lf 127555295051826) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 46732801155093) (lf 98965710602256) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362559541) (lf 837764096744439852) (lf 4362559541) (lf 4362559541)) (node (lf 14564368585) (lf 1004407181648838694) (lf 14564368585) (lf 14564368585)) (node (lf 3473695) (lf 8560081977201117233194) (lf 3473695) (lf 3473695))) (node (node (lf 10478164980977407000588) (lf 98966247473176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 15033368672) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (lf 3391835))) (node (node (node (lf 4899151881) (lf 123151745048604) (lf 4899151881) (lf 4899151881)) (node (lf 7315234829) (lf 98964099989532) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769868) (lf 8265042170506912530496) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976937) (lf 1044936278552674324) (lf 7449976937) (lf 7449976937))) (node (node (lf 927820697673220230) (lf 927847087293972544) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1098977826827436180) (lf 8264952079822667284510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632900) (lf 116010825973780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007261) (lf 13959528528) (lf 2007261) (lf 2007261))) (node (node (lf 954862087250813060) (lf 810727105817378832) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35738356244511) (lf 112162266251316) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056413) (lf 1044951123972915250) (lf 2056413) (lf 2056413)) (node (lf 3309867) (lf 1044936280431722544) (lf 3309867) (lf 3309867))) (node (node (lf 417827) (lf 9371756720948718764056) (lf 417827) (lf 417827)) (node (lf 13490512007) (lf 7600923348458071916596) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 8560145008904202862600) (lf 7852630117) (lf 7852630117)) (lf 3244397)))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 954846691940007960) (lf 126455045701766) (lf 126455045701766)) (node (lf 114912455598217) (lf 9371783759039157452854) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 9396125708) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 12214255651) (lf 13624254603) (lf 13624254603)) (node (lf 12886352044) (lf 954868679756480540) (lf 12886352044) (lf 12886352044)) (node (lf 8781650092566125265038) (lf 1008918474770874444) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306159701) (lf 12349390886) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 114908697059469) (lf 83572547584016) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076626847213796245654) (lf 9371846796239801221150) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038938879508502) (lf 14966833214) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3293443) (lf 792723701618835492) (lf 3293443) (lf 3293443))) (node (node (lf 1261056275853262868) (lf 1008885489422041104) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1144019871287689398) (lf 123157785346106) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 130856044576876) (lf 15101305037) (lf 15101305037)) (node (lf 3473729) (lf 1098979476094484530) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074084997) (lf 878301992559493136) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 11543085084) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 9371900852629469298742) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 1044936278015803404) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098436) (lf 15033172035) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 102816619585683) (lf 1144027563506122780) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 950363984107126792) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147495) (lf 97868346441776) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 1008885487810871312) (lf 3422773267) (lf 3422773267)) (node (lf 3959840811) (lf 123156845821996) (lf 3959840811) (lf 3959840811)) (node (lf 1777753) (lf 122607895871524) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 828760199111524390) (lf 3408153) (lf 3408153))) (node (node (lf 2080612379) (lf 6346391613663047041048) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 113263388508236) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348696) (lf 130851011411976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359055) (lf 8781695128555888640080) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134610055) (lf 1597468) (lf 10134610055) (lf 10134610055)) (node (lf 3020251173) (lf 13825064988) (lf 3020251173) (lf 3020251173)) (node (lf 100344827885064449117683724) (lf 8265060181606887161914) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1957999) (lf 114359142055956) (lf 1957999) (lf 1957999))) (node (node (lf 43431850270727) (lf 918841538581725238) (lf 43431850270727) (lf 43431850270727)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 1071979316256817164) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056315) (lf 13960151120) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371454885892) (lf 109960827043856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959857181) (lf 8265042159511796252716) (lf 3959857181) (lf 3959857181)) (node (lf 14564270233) (lf 1004407181917274154) (lf 14564270233) (lf 14564270233)) (node (lf 3227941) (lf 1044936280029069354) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777399822) (lf 109961363914776) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167502018) (lf 7084369478396991160372) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 8560054936911655288840) (lf 1892547) (lf 1892547)) (lf 3408225))) (node (node (node (lf 84122371432581) (lf 13087211548) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 918834384642424860) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 8265060184905422045248) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449944113) (lf 8781695095570539806740) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187857) (lf 1008911880586788928) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578646) (lf 7379517371482252951582) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704738771093) (lf 950373880517230612) (lf 134704738771093) (lf 134704738771093)) (node (lf 14093884496544902398014) (lf 130857453863016) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3691192343) (lf 7379517363785671557136) (lf 3691192343) (lf 3691192343)) (node (lf 69823350956063) (lf 12080578612) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 116012436881488) (lf 1826971) (lf 1826971)) (node (lf 3309875) (lf 8560145030894435418160) (lf 3309875) (lf 3309875))) (node (node (lf 1466531) (lf 819738703118647320) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 9371810779537410097204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 8781587002582412951560) (lf 7852564517) (lf 7852564517)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75a855c5ad0d8a0df437f50a9839a16dc7ee834f031e065416350a78b5a1b141c386fea14b0e540ca8fdca14715342df50a187e610da84fc5af06ee071c0ee47c9881a1ece3e488270f654276273854109f6426e8038fd2a13313ec0cf90978f92209c39f509583ba147437f5093831a06d23acc7e70eb142461b981dc8e97209c3a5508f8dae42363f287e7103d422e3a8908990561e62843c18d0d9a0c72842c75110561d22841c1891fb940862d89020a103072c0f4507f8b460f34283507d8aa60682310c6230c4214f283dc6510cdd40360fd86232019419e0fd832d062614f43119066a0f3178c2f3814b059141de40f90758fce1d12839c09d019d41c63bc875ca0df180c31b400383e20ab4001820481af018410d40d381a6002c06b506d83fe41b2835c64920d51ff630c8dfc8f231ff43c8506d828e0b9c815506b812e0912834c59d0a11419e033821ea0cb07fc1708697058d1eb63ed87aca0c70fd421b4dd584523752830c147008605ba82fc6430cb9417630a85ec875b0eb4151505b87ee009282cc5dd0baa18da82bc3b709ea0f2282ac1ff0bb6178c11180150595414e0ff80130036088c2ee82caa0a3051c0ba504f8126040c05b504d8aae14f2825c04b0a0605d2806c06704412046025900c8e471c8c408504983a2073c012504783ea0cec1d4902ca08b178c3375043839e0d3a38bc717000d4106329858c901f155c284477990461de23a3c1a10e4b1c943a347218b0e11da0afc6a702be1c844074de59bca1de21f3c3bb07cd40fe033853c9bff184c31c43cb876e0f2c35387ab101b1ff44064de590461e322f7cde50bdd37f6030821e8bdf17bc6ff47fb8e461fea6f2cdfd0bde379430386851bf540f60fc804d0c1a08426ffcdfd1bca1a146ff8dfb0ecf184c31b471b8e361d9a81dc5cf0e461fca81cc3bd00c6125c30e83fea06f190c1214df18bda009410c85ed004a1b3c0cb83208e6f006c12482c88bdf1cdc2f78df08feb07e481a820f0ba2174c3fa50358012002c10f85db04a140ce3bc8823101140c630c86368efb04ec156471d8e3a1df26fcc1f91bf140b60ea809504c60dac12087710f1938060fc820e9bf301141074deb87620a7a6eec7710e4d36b61dd804d0c1a0f8a6d3c7090e251cee1dd804d0c1a0f92390c7210e75330e2ed86368ee3208c3b8420b83f2082a3fac21f0026094223dc5a708f51cde0fc827f04f237f46d38ddd205a1fd46fc860d0e6e08423fbc44708ed1cde3fa8df90c1a37f413f8da704f23774816864304ae0b343fb8dad0e2a37ac1728e010bee36b401781d5012a190c12b8cc30e6e40be32e80bd204f1fe4395c7db0e551cde1dd844f07c60f9c2ab85a50a111c5601781d5077602540fa833f0276091c3b887150e4e1cdc05e815f089e13cc1f347f785d237c23fac27f1b4e09e46ee80951bfa190c0fa82570bf211643fb90271bd60cfc12387710e2a1fd432e502780660edc17182e51b5a38040ea84f5017a0f2c3d4c72910261ea23fbc27f1b4e00cc6fe84590bf20edc13c8ddd205a025432181f504ae07e410885d50c16380432e87f50fee1c5438d87710f52091c1e58337067e13d46f590271b5940b604a864303ea095c0fc800d004e013410380491bf236b41db85f908b2075405e87270e521c5438d87710f52091c1e58337067e13d46f58e0120571a5c16445ef83f240a46fc902b0016009c02280491b4e36b42f7820d059a0b741758deb1c0207dc09d869509ea07540af87370e2a1de41598337067e09346ee45ef809236b40228da7004e002c1db81f90ba617bc3058dfd1c02116427a83cb0f521c6c39482511bba025413381d5017940ae8148df903f2082c10782cd05d20b7417585d30bde36b46f58e01027613d40fb86950d4e202438a877905660cdc19f824f1bb940a60fc804d0c1a083a3afc8130ebd00d62fd80350409409e0a382c88fdb1c6c3f685cea04b028c811c65104a140862ce85550b91407e39680fb90561d4207cc0f9002603ea80ec69705ca1ada735c2d905b639aa5b0c63116c1406e054858ca0331af436d90178756206440d879ca02b2074809c8050f6d3fd62d8855b09ba172231ecaf30c5a2be231dc63d0ba218ea6e5c22d044a372a210c5b31fe9104621084110a793356328867099a7334c66a853ca023194c128500fa01e1a243438faca01f3ddc3418f788de71bcc37885ec9fcb3f940f7843983960092219c4390a4a10ca806c3bb0a0618241f347078e0e1c4a326c64f0c9a1632805c55f036d40262af81b8a00f1f7c802c8270f91400e40d874ca00316540eb85bd1fff1d2c41387de9ffb10f422e4ffb889212827fcc5b307e6110c265849a9fef16c42688ff587e6127a7f9c6ed0df13fc622184728ceb194412a46738cea176c3394fef8ea220ac39e4fed8d9a0e827f5c5af038e1b940ef8fe98dfe3f9e3ac87e710650d3629e86cf0bd906ee32a858c836306ec29481b086970d342c5834a9fcb063c0e481ee96ab2d5454a835914992d561ad836716a93f8e14c84c11fc302cc08a4fdf8b5e06fc7eb4fdd839a07a27edc2a905fd3f662a986d69faf0dec7e84fd5865a06d27e9c5a90a8216442df4fd1830a07726ffcdff1bfa19ec6f24fcf8b5213242a685c29f9b15342dd409f8136027c2c64fcb828e0b1a7e4c04301a1) (ReplayFast.packedGroup 6 0x147436d4b6b96da18bc31d8ec895a72db431782951fea18ec8a349538346035c59c85a10b5e0dfc8a28ad3054a254c2898511225e20ac443495395a60dfc0df85af2292254c8a5888710561d448a681df09a203845b5514d8b5e1d4441481df03ba0364070851d16d61c0c32f8420a29718ec5b08ec8a2932b4c1bf8f40a28b0dfc2ae85b10b5e3fd42e4863b094613548a486bd228a144c2a7912f16ba20ac33382950c5e1ffc3475149852a2d848a3c29f1d9145161bf82951e811cbe3da881b0e5d44d62cd9134a2870a541d550ff8786101a873c04902e1068e0d18b3e84430dfc35e85af02f6154c110912e8e3f001c3ed871e93a30e5c4e841a383462d02866c595037e1fce2d790e68f2f1acc3f941a381ae2ce437687130b6a433487f86cd0e161e5c0d182b520fe0d2c0e8902383fa408a0d1c335034544260bd819ea20f08947604797a19a43fc4e887968a1313ac2d28508a12316bc84850ff86e60a543c150918d721474848831ca19b16bc88087dd10561d447ef8b3496cf01c40d0495592aa02cc5b34fd18b5e0e1c7e850c989ce053c27d4f25836206cc0c6832c9bb314e40d9413d8816404c3a140d7827a035c5654acf8db6199c567881c8e671e943994dcd9c0a37341148dd88f7f20ac3df40d781ae3c9459c507f8dda42f27a0c62f20313c9685283330345254601d80ce83470a5486440d7967207342d085b10dda15740c490a5210617240f383730946036414f8295034625447608d1107560cb42c6879f014a122440280f70e62005c02b811701ae06cc11382e91d0d068e8528189024606e419681890dda048c0d981b905da1be20cdc1a30a26066a6f7c4e70a8a056c351859909f52d3e27590cc967713ac83f4ad385262542567c68f1007201440142fd82fe438a09ec13d05fa2b2a4e8c2b5210d1e0e2d48b3a85fb0bf459f43d387a6141217ec6ed073207341a781ff05fa0d445a082a713a216a488087e110361d043f287e7103e1f7441587830a962cd44e686c122861b6a4e8c1ff0b6a07341cc818903de028c2d491010fca1f9c40f854b04a2194486b86b9112718bc36d480f89d61694359880e85fb1b3417e90d6827b04f45a048878f320eaa442c547220d1fce27585a521fd083e0c485b703ce06e40da80e5041d035e2db81e701ae3a6a107c161223504f65a18b39027a2b2c37681cd069e07fc153820f056a1e5e1b28b32841f083c1be8b34841f1af42d6862b0666083c5a789d10aa605fc17f8783044320ac3cc88150e7a0eac36d82370341083e2a591010fca1f9c3d0881f07561b6c11b822d046637bc7a08f2500b6088401f85d1041d18ae2db9082827b04f41ca8aca827b0dcc35e85ad066e224c442888715a62b3c2a591010fba1f9441587e70f0620a43d0881f0dfe0d941d586d70db61b8437185f10c5608b42e7813d0fe61e5c3c0489386e616b40e6914510561e0c44983330d7a0d9459f8b35139a2ccc0bf82ff054e4422449c373031216b42db81e71126254459f82931677444c88048938b5a1af40748893167e086c2a591010fca1f9c3d0881f07561b6c3198237045a2cec0428db0a28b1f748808b3ea28705fc180822f034145062d386f8a10f0c9c84342fd8dde0e5c0e682fd227544fe1c28fe98b5a3fa2896c5532259400e2cd80b30e82400c0eb513da23a1b5a89dc5b7032a07340f751398c5a102a29bc5390a6e0c72884c54b0b5216542df87e50fce207c36b910921c544de2d286f8a26b02cc0eb513388861632898c1630049423e2a58fd30d46423a897c751105207742b686fea25b067c83b86d686370a841da4319863214ec18d512b8b3205540bd9098a25343cc3694fe99fd20772893c18d224b15640da51238aee15e41a750a58b6e4292845c1dd21160eaa890c397215d447e0429008a23b401440b511b80fe01e401251198d461b5a3c5c8270f15445e4158782a22b42c440a47cf90561f3c28f46c78d8e1b2c2f65113a16a0eaa853c56d214d14262ac8508a22318b4770510f859e3a2a3d1c7a50f45443641887c3900a1f0a885c073034144260a7869d05e9441e0aa819ea20b0cac0d851038d823f6a880c54b0b2a16fa812c5a90d821b941c186ff216616fa17ed02506a104f617e8303027a0aca7eec5b707323f7287fc16b0a1143f62a790fb8c5a1b6a2ddc549098616ea87cc0ed1ff143de04f8024a1eb19cc69850f38a32102a878c073033943be303820ca1d716dc87550ed8a9213142de50eb871a3f72874c595214541a62759068a1cf428c0bd87e903ba1d6e3d2875aa1cb167c26d85c88f0b206c3c250e38b2a1534851819f21c31f8486fc81b0e8143763cc87a110561f9c3a887e503ba159c2df5089a11220a2405c6a50f1e204c40550db82fe0e0486c50bba1761d4286cc54d0b52071c04781dca1af16d437783990e154356076849aa1a313ac86850d387d214f2868c5a30a11433e2758508a19b0f3428250cb887611e2864c29f1d81431e2758504a18b1f9c3f250c3828e0b0a860c74b0e7d023e7f7819e811b0234004808ea17f0ad41a550bd856a0d3a84ac5ad212942ee41587dca17316dc1c8819503d142562df87dd10561d444149094a16f072c07281e6a133151c27390988f131e943c450b58fca1f9c3d050b38fba42c64158828a15f0ad418e50ad8202)) (q (ReplayFast.packedGroup 6 0x5fc0d051d380820f82894c62d22514746222858c9057065c41551cf879a11ea8e6c17b037e076a8e5d00709ed47262ca85bf037e471e3ee80fb03b5421684281daa38b42cc2df51c383461f2e80287df0b7d1ef61e181a308b61ef43e551af8b221a8c8d751c1834646fe80287df0b791ece2cb83c30f66068a8dec18f004946ee0f381cd073d46e62a685c2a36f0adc0a651b58c120f8a8d9d11d09ed46c62b58480a35f16f480384faa35b063c0a651ab8c3e088a8d4c64d0ce104f609e81a0a34f14346d682f8a13b166c0aa8885078642728d2c71f0fa10fc61f887d0a34718141f151a18cee11fa8cfd0df0faa154c8978884a33b425c0ce45378a6e10c28c9d1930da5466e316840ca3331f548a2919107821a742865197809a18341095195a11a170a8c9c519080d464631686dca28b1ed43ea862d080e440628c86daa1db10f423f50e3856a0c6286ec7bf08fd432e86390b780960f8a84ed097034540de333847ea06b18141ef502d800e1ca2812c3f3085d400602b805d09353fae01e80410a0d3f960cb8dcb80ba14f2415c1910049209e2d590ca8e2b0b4438a48258ab242da411c5a921c5206e2d490dc879717f41e5481983ea40b2409c5b71fc920162d490008fe3071c8a247ef8b2242723f5c54b20491f9e1c28fea8fb716a487647d98b5244023ebc22b1b951cde00e87368efb07dc3be47a583ea40da0f8c1fd206900d60f8803483bf16bc0ef45c38b52170a158c1f705610abe0fb82ae856707dc15942ad83ee0ab210bc1f3042d09160fa8244848307d4120424783ea091a121c1f504850f1e1db83c687930edc1e4420583e20812240c5ab090113ee27384fa89ef139c27b45c18b52170237fc5ad0dfd078e2d781e283b716bc0ed41e18b5e0782380c5ad0e011bf62d686fc8e0b16b438244878b56121a242c5ab090911fe2d5847e890716ac241476f8f4a1dba39ac7e70e69001e40980068e73204c39c4717904a1c5a3dec8050f791cc640287308edb20143b6451f9036147a3eac81b10311ebe41387ae8f77209c3dd47b190561ec20a0c82b02810fc63ed83f08fa7208c3e945cf8fde173a3e9c7eb0b9d1f463f885ce8adf1f642b747b18faa15ba3d7c7d70add147e3e8851e8e6b1f4c28f43f18f620fc238cc7af07e1050639a8140800f1c64003518f8d7a44fe37281c7227d16ee2d485baa31b06140eec5af03b916f62d485bca3170b8434b814906120b1a5a7c5570b462d3a8aac18903d11c0e2d687029fb31b047ec4fd78b5e3f5a1e9c5a507a543962d890e4a187157c8aa50818b6e4202835c1ff218540ae0fa906a9bfb07ec6fe501d8c164072808c1ff20553fee30f8cd49f9307f48084dc98b663fea33ac1fd0ce9084e0fc8212842307e410843df87760f7a1f2c3bb07c91a6e277869a829b13c40a6420d83f20832111c1fb044509360fe824c8b9316c42e4421f83f6087a10ec1fb0439086e0fd821a8a1b13ac286450789d6141a285c4eb0a1511361df844c87c30eec1f0409b81363f221f1c3bb07c5126e2d9849a87ff0ef41ff425583fa0952127c1fd049d094e0fe825284a307f4128449d8b66127224cc5b30931127e2d9849e894316cc250470b8b6a1c2a2f7c5ef1b910b260ff82c8859707fc16542c783fe0b1a161c1ff05850b160ff82c49f9707fc7e541ed8b6e07b20f3c5b703cd07a62db81e883d716dc0f547e58ab61f9289dc39522751ff60fd87fc8feb09e43fa5189830e06ca8c3c041010d07be2db81eea30b0fd429e518387e6134c21b4fcd82fe15342d481a121c23f328c0c54d0e8e3f4a8b8c44308ed1d1e3a387e8a1b305ec86c43d389d61abc1e94ad382ae2b4a282c6330a0943a62d983f30a7942de0da81b902c6446a851c5b7216d1f962d8859f09ae172217ec5a905f91ede14b868e8c73181c31c47b38f66101a3a0c5a921461f943f087e71036207c3a091508e8b16a4874450589d601dc2a991710a3a14640d087430e8a20143f387b7103e102436e83c10d3a14128bfc8050a321edc20546d9a23a1b628bec0e501d200928a8c55300ee18cc8a8517b886610c430186170c6d45e60c48fdc8b7f16a42df51778a7210da8bac04b086545ce36086d6a2e313ac2a9863322de1b6c28d881d103e20143f387b70e8a10240cd83c1029e141a8b7c55300ee18cc8b6c1a122d741dc36d5169856a0bc2841c5b12105459e2d7817b03b943be0fc90eea2cb18bc3a85163829e066a844d089075545860a790cea2bf144c3a8515d8dd61ba42f6515b8af2162c37c47b590361ed28acd0e103351d3e3d2874ea2af1f9c3a2819aa2a344bc0d040d781ae454459c5155831202140d9515386b62d5a8a8c35b166d2d962528b64a29f1b6c40a8829905616b441486fe8ef7204c3bd514da11a1b6a8a5c6e50b5a0e0c36286fea293165437281c5070a425684a85130a223fa28a3c0b31c35432e865847ea28b152c3728385212943562db83f309a643525b5c6c10db51e5e1e1840c89f315643cb42a5819200920d1c4e709f1035e15280d71672068c0df870d16860dfc14a908b0a2605ec7a089d295a71a8c84c49558b32254e0aa9098854b068c2ae8b390b4216c43868953052a2b4c1528b6b12aa1722845c5af2115255626b80d312aa38523a8c5af07561e643ce882b10361d4440c81dd225f) (ReplayFast.packedGroup 6 0x4d7e39987e8a6bb02cc08c535b8b2a4d4a9acc60b04194d5e022820aa6ab48ec0ed52cfa59e1b6a783c22f1e0d4d4e2a5862f229a16fa101c28f04063a1a9a8c01b02e94d3e04f9321019d4d368638174a69718bc36c53498d461b629a3c04302e94d1630a86d0a5cf1bec96692e6924b132425e8924a687152c2df5341829e2cea99fc5930b794cf62c984bd0b794cee07880ef00494ce604e80d0a66f012428653358092013428353338bbe179433852bd8ba619c294ec1850d82152c1c392bd232b4a742df51618faa437c8b050fb8a96130c8ca90fa860307cc0fb8300a42f1d4c059859b242d4cc62a9819ea51f154c94751618aa645847ec51ed8cce0fac8f6532f8ad211fa8b0d161033d4cae863932b219d4cb686790c7028e4cae025816e9fcf15dc2bc83509fa30e1c7f38fd0a6531b5c88a86fca64f188411141938a72064c24d932588920092991c58903dd2cee2ab8b3aa643010c0238506a2fb4c2c8be8439a61607b40f5819308714c7e1488ecaa63b15342df531b8baa0b1298cc6e5139d4c5e75f833f1d594c562c38472a62707340f553118a5214e421a530f9fb242343a2530d82f6192a979c3fb01d6126a89ec5e30d6d3a2635e913c9cb7396c16892f29cb7396c16b8e88a56f06148a58789256d4c2e0e4818f03d11f2e2c887caa35b07248d65309831e43aa983c17b25554c1601d80d0a607129c980c43d090547c62a291f0a5ff440c97ad2f5244d4bf6376834ea5f7073c1634aef82fe05ec57751bd8d320b1a8d0c193237940de25d843d07d640da3dec4bb087a46843de4a2d82fe05ec51652f98d821af454447358e6a1b6a36cc5450db213ea4a9c59902fe254a97bc1bf22cd440e0c29102a5eb1d643c352f3859e394a881c38122054bc63af8728a5df177435b52ed8092084e3058212a5d74bac56d838517054bae1c1838715b928762a58a1c811f05ec0479166a5d3012c1f352e78d8a27fa972d1150db54b8e2b285be943b15142a98a1ca5c3109c20a853ca5bf185c30a853ca5bb164427d4ca589761f2250fca1f0a9a329295fd11d09f53b6695f8ed8939f273c2de52bf85a64afa96dc6bd0d82261289ec59122794b060bf819e9db34b0476c52d98a8a4b5e351859722794b561e181a2a5a71af43608c3ea5a31b5c967d08d0b794b3635e86c114014b2e35e86c118854b262a987d521be1b6c28e819ea58f0d3c7e4834aa58b002c12852c3812e0902960c2cf1d2d4afe16c8e88a57b159c2b28fe8a577092c2f647898f1220d295cc17f22594ade1c19102a56b44548a552b39c0e36a40868e46a56313242e0529ba53610ba957c153033d4ab61c582b5224546761c38b34939f20a43ee47f18fe2273a0bbd0071bdd05ce0bb800d02e542b625f80b310091d3e0bd81bf0a8e05542cc919d09f61f1c3e680fb0e9e42b40ed52ab82a6208a954c045019d4a9e7e987e10c5e467a952c0a300494a8e038819a8c97055441143438686192c12252a18c0e380294fc09d04a14a768f387dca53701041f35299877e163294bc075022d4a563f48733022d4a4e2c885bc9fcf3f9c38152918a7607ba947c0730c5a4752946c6130c0617b2945c65501520942857c5290a4e0e2c85750a78f0e1e143ac882f214d4a260e6907ea1cf0ad483f82f505e605148735287838e0e143729094a50b011410952838d7a1b5a3e8c7d10f5a0f1a940c2b524ff1bbc1a7527d80e249ec40f907503411ea63d483c6a4f718bc36e522381c2488c241527981c2076a905c1c7241546060389180a4ef01c47e652758cd619a42f65273839603bc0f352718c5a153c35e843d07d6199c23f92650f813f460df8fd0a4df1efc240526d837e0772935c3ff0a7949a636c84f6a4cf1f0441791eca4cb1f5436d47358e6a207a931c0fb0f7e48b691681daa4c313d4206525f888e11e292ec75b10413ffe7ff85bea4b7062c04452598dde1c2a92bc18d037149561f9849888c315a423051938faa1ed48c95253a18a1702928c43d0f61493e293853b0365493602383e0a49714ec0da52498b1211da923c3eb21d949162c8854109720f0c8e0524381d600923e5c7cb09f549063198b6aa47f481437c4441888210fc8d2523d872e1c2a894c075225148ee85d85bca4730b0434d52378c1a0f9a91acef51d4608a474852338a7606e2918c7c30fc548be0c481b8a45b146c240522b8cbe48a625390eca44f0e040e3918ca44b199c24284830a36488e2b581daa4430fcc270521f88620f040d1521d86e6486e32f870aa4330f0434e90c6a42f1d2c0eb51f3816647ca90ac17f1109484e1cd81e8a423161c37c520f8f8620c438147c98786165c3e481a2a27b44f427d520d8cbe1bf2905c38522cd482623f910d0df9481e80284faa33b467427d52058b0e11e2901c6cd07361c2a8fcc6bd23f1480600a816ea3ff1f0c3ab50c98d3a43228fec19f23f7147436b51f98cce1bf28fbc3c108e547d6239804707c947ce2cd874b0f76075c2b5845ca3e337bc351913ca3df111423942b98d920ae434d51ed88fe47ae2b486fca3d315b437f51e781f642c4853d0a71fa1479635e86fc8807100c3694349869216328ead1d520ee2daa8f1c1cd03dd478600d816ea36f06448db51df8146408a8eec6e523b71af437f51618d3a45828ecc3f30935475e3738712a3ab))) (q (q (ReplayFast.packedGroup 6 0x24341e189169a6b039c224849a8f7b0fac2cd8551078605540d187b30f8e1efc3de4d2d8b3a141a669c50307c9332e2d88b3e998f1d14859914a8fe715942b687f2966f154c95a8b6a8ae315c41b88cc716722cdc6658d3904e635ba665c371198e2ce459b8ccb04de3532665c371198e09a459c4b3786e2331c59c8571205638040228d1304da332a2b8ccd30afe15f4696837306a234d49d68325166e15c46ae857f0afa0dcc1a893a504be16cc2da8d4f06762e8c3338b9a8ae3334c2bf857d1a5a0dcc1a88d35275a0c942998535063a15c46c44d5f801234c600580fc99a74e94698919d0cce37ac6968cc706e215fc2be85310a6616d429a852317620ec41a88d5f04c63654669519d998e16cc5d483b11a3d37ae663837116720ec41b893a51b2e16cc2da8b3d0cce2d0a66fccdf04e2353a696cdeb06e2347c6968b371a1609dc665809d008a36666cc8250966f0dc42da85b715962d0c8ce8385217a2cda6a4c2e3069d336e126824f00163662666cd49199a09cc66d4deb86e237aa685cd2d04e6342a9e2c25106a54ebe0ff81fd06a543d687a8d12a0e341c415953a784a20d4265cc05b010d32ce6598cb8a5e3176c128516d8afe15f42da85b71b0a0d3a87ac26f04d23532815c60b279136566ca826504e6357c6a1809d04a601146ccc5d31c01363e04e824c9b17181c6fc4d85861a0e8a6bac619043935ae34a82b29ac7004c1284d57838e459a6aac6071aa300fc7004d4984e2352269fc2b5074532f669f8cbd046a36126a4c2771a99331e1d393b28ff717fc3fd4cb39966331c1188d48996708cc6594d1b8062024c67dd2f1040932e669c8cb9046a35aa672cd631aaa089469f4cc180b6088a3c9d3dd27890dc63c9837119ca346c6a882cd0afe15f42da85b10b6e15c429182dd05d60ba48678d8b069e4eb46ab8d9919f635d4115822d0d2a04ec6608d932726363c01b84f50bfa2b9c5ce8bd517a245240af4d8b8b6a16dc8154d518b6a16dc10e821b0c32016c6a882dd1b1640ae1d783a29b1715fc2be93da9b130b9437c47938f260c9468d47939a363624672857f0afa0b74186834f0f2536266c485330a6a0c8418f93cf274d3626672857d0ae2360617586f89a1b05ec8b64ce586e20a2c9d08ce5064a4eca672cd0d06e132ce11b8cb299a30ab483882048ff700c4102437186e24eca3c9cd351a3d0dc62d985b506e243d23bac61f04390dc61b883251a2616cc2db829b01f233942d985b10b6e4ebc3338ae517962e2c94e8bcc86e30dc46b147658e561e4a1b8d3e3059a1d942d985b50ce60a6c1d3825719da362c2d985b10b6e357481593af0eea199c3c88ae517960dc48a4836c8ecb16cc2da86730536095c13c827b1b16342c2d985b11b12334431f85fb006208143b287fb0cba113c22b84e11b014f96533866714bd4f8e2d985b701f20a6c6b153e180c2086a9edc34f275a4f826a8cd5127b6331a9f0ccc1046e364a6a8c2371b0934d69ee93e0996b32d46a88cb9044e34e265accb5044a08ac6594cb5996a08c469a53e18b6a16dc5d893c5217a4f7c56f837d15b54f7e1bf838717094f762da85b727ba2e8c1bf8adca7bb16d42db837706f22bb29dac38514514eb62da85b7275a2bb49da8b92a7b708dc65e50bd8afe15f485e53d9807a02229e3c02f03aa4f1a9e9c61927954e869d08d3f1ac608941188d5527a632f29ebc05b043d34366858225046608c4686821d0436186402d8cc6a7ab016c10d53d380b6186410f53d18802137a9e7c5b50b6e0d141d052f1a5e202da9e6c5950a9246529e5c21f003217b29e4c57d0ae21be29e3c72b016d4f162da85b727872e5456f838517614f062e98254a737190c9cd53bf80b6091630f821e812f025c12253bd81fe03e2324c64904894eee07f80d0a7730e9c38953a78b6a16dc9d383a2a76f016c01253b587022e8a9d9c5b50b621c4a9d8c32703714e9e9d383a0a75f16cc2da85b715da2f3c070896aa75b16dc97553ab814619d29d4c1bf0b2a075a9d3c57f0afa4e9a949c54125254e9e15a8352a74b16cc2da8672a747187c6fe53a19b0a358c1198d3e9bc708cc11a8de2a73f019c030849aa73b107c6d6539b812a0912872c55d21c94e661f584ad09014e5e34b82c6991f12f46474c91895212bc6484c8f8966130c64753958932128409184e4a7271094302804107c94e460a280a100494e3e2a485c2a71b143c28d85bd217607729c5c195072207b29c4c4b30cce4e1c37e85110a3216f4918847ea70f20c441987c3218a11fc28785bca41f199c81b86c5241d4e162ac807f02d206ca9c1c5490986273a9c0c24f04aa0274144537f8082181421283e2a6fb3ea47ba86851f4d4dee7818ecd0d0a3bfa9bcc27d008a03529bbc5650b26165455c93298d7a4ca29bac15505f94dce79493719be6089c7a2536f90061f8a783c5a50b4e0f9a6e7c4010c69370e0d5816e9b83370c119822d046e37026e1cdc3046a08a46e74dc39e0e370a9b6c60b05d61ada9b5d36b04b209a478a536b9e3a097c7ab4e2ba6d638e41348e2aa6d709c41368f1ca6d336ec75282271d252d863178b60a6cf00f4045536585f2051c1655363a6c6098c1388f16a6c738d412f8e2ca6c3002c00d81709ec7002400a81709c83152c25e92d09c6738cc7b182631c8138ce13282771c65) (ReplayFast.packedGroup 6 0xef482d54cb8b2e18b496a87b3200a146440b90fca5371af4645521989a20fcc2ad929b21411b763ea87b50dba486420354c98c763bd2a63d4c1298b1e741d550778dba41dc83e51e98aa61af41bf91e8a2ff0dfc5d1501fa03e045281aceed206a3bd2686cd0d22fe1d0a979c4d525e5530e14a862f22bd53063ea90df0f0a13a483e822f060552c61bb94b0a97f1a7493d54bd86fe2f6269fc3531a7e0d42a5dc19708c952e635790cea96f0dec5c754b58d5e1be29f9c0fb21624fca210c4d3084152ce40886f88a2b10f43df87b10a2a43b2a58c37b183552be5d694ad86ee2e7aa55c04528a952a616b8f2ca94f177c2f486d1284152962eb85df0c693d3e2ef83bd0bca0efc7a754a38bb2178431b54a1a27a1be2a4fc099293b015c079549b86420c6436482c8a46f013491b54998c5e525e35e86e5070a453aa4ad4731835330e2e98cc2a9270ba4a48c0490421523e32d8690a14f429c1c382fea3d31b5c40a80fb216247a48b3548d8d3e173aa45c0711a195226215863aa90f053c1535365a6ca0bcaa42c09901e5520e3178ee0a903051c164547fa85627ca972c6bd23b618bc9724065843608740328620a8fb1bb41d7834e9f5719ec7d5547b81520952232c3f72099117e22f856308c951e685891daa8ef51dc1c28381188551de6368387183551d635991a6a8e701c4a38c62f23a9468e20e91a2a8df200c3a14fd98c5e1b6c7ec881ea4fb051c16f82c69f63154c0bd927c9f53051c1a74f799ef23ec43408fa8891312242c6546d8a4e14a418e546b82f644b2a34c4d50899519e0708480a8cb015c04354638c1609fc6fc4de59f5a3cac11a8df486d737941b55461852e25d2a2ed45d0505517e7bc8fad0cfe3ec2a2ec5d327014e1e9c38702a2af455c40f43f18d420fc2a2dc4a7267d490e0739242a8b309241a85457a07a10caa2ac60b0421514e5ec8385173d3f6683a9108854f1b043ea87851fb20bfc34e82a705e951463aa90df27f5513e1fd84a0a8571af4a15544d8b660fcc826544b8c66165c1e191b2a8930e941da54478a96164c35191caa88b081c1445443870a4772a20c54b0b7e1f843ea90df23f9488621a9221086534d61f98d34a87f00ec1da8321024e50f602d8088a39712e41e191cb0b7950ee24e84a107e61392a1cc5b50dde406c1a851a7a19e155c8d3513d8ba644f2a1bc1f905e150d635184faa867164c98e5431a1c24c72a17c69d0df150b67f581b2a85705ec89f52d78c5a4992569d2d70a3a2b4aa14c009001603ca850c55b09a24282414c37f1052144c80c515f838e0ddc8af8fbaa84f05ec35e94291f8b03ec85894269f77071c1bb908a9cfb3f1473e84f51f7511862b2846095a7165c56954298aa6205439e86d705b64cc2414c6bd06fe0eac84587990ada20a2a13c37f27e7476c2b69166a1130de484493f29fdf0ddc0bd8d571fde41f2a12c5530db534362a98d0ca8473b6c19d8eb0a4d318b42a7859707861a8c9344f9d9e3e097c7ac4f619ec20cfc7ce4d9f8d821af46164d9b9ada366c33f8d9ea8430ef4276853ca83f164c2dd541d8b6a13ac2d286e7013d506e06080c7004946262ac81632311506625284b9157546ce2a291b2a82f01a41fd84de9c7b0aeca0a4e0b9c7a13d47055415830e0532925c5272495504e0c580689bb314946ec541187ee01a295ac08527b64ad2a07c437086218141f351198a8a4462676cced19d614f24cec4c1097a12a44ce50dd89ce165c3d7487390e621d40124acf8cce2b3c347850f21ba1ffa567c6bd159d5036350869f05661c742e753b1831a4ec236ac6d50a221b72a05c6bd2813199c381910d260146ce8d986dca80f062c03e81b2a80b134c8ec54038ab613442e452d78aa6055c96b540189aa17242928529093616240f353ff8b2e4b529e5c1fb27954f4e0fd93d2a7fb16548ca537d8d824d4a807d00f26f93a262a58e88a55f05fc95753fb8aa62d9a652c543194949ee2a9927aa3ab154c8ea51af8a9646ba3e4c5430f911ece2a187b2a32315248c84c9189663242940c6030ecd287e50e8a1e8e330e5c94044e98aa62daa0a0c4e902810ee61dc871899a718246695379813a4de29fcc03f04154fde051824ca15f0c948575213832a484a944c395251147062a0859123814fd60c490ea9a5b155469652ed85de4bb21e9c55707a54fce372837923b54fc6333932f0e014c9624f849d07f64c92826c4eb209911fe25683eb08fd44863669120a7df017420983fea7db07342db86ed0b4e16329f5c1cd03cd4fa60c481b92146446a9ccc43d27314f9e3729388a7c73b6c1d48ec0a7bb128426f4e0587760ef42ef85d70aae38127b2cf6504b23e1a9edc5df0bae18da9d6c5550b3a431a788c3bf0bca0ef42ef84d52759381631b842e9b9b38146e6822f046a3c429e7c4d91add3ef67de8f850cf63efa9d6c66f09313d3e33784a09e1f01ac0974e418cce2342702ce051e9e089c79a4dd78b2639026aec591139d1f5e6e08d5d0fae3c3c1188dd6a56b0eec1de919d8abe10d2815d31120111bfe1c286ff1e7b14740ee4deb840209cc9b14d95a7020a0a6c4c5b509da0ef46a7c6cd1a9d243e376858c9217243c25384b91215243e48784ad121135be1dd83bd010a157c2184d5d9b82379c78e82271e79353e0c6853c9a9b06541904d39922a)) (q (ReplayFast.packedGroup 6 0xc0c63485452ad930669d8836517d92d36ab094c316992a0e7e98a82969b26dcab28b4d0eb22e0a5a6c9b72aca0214ab384f92ade42ec3ee87e901f61e8c60c84d92ad62d340c29522a1771f647e98a92969b29ec3c1828b2a2e0d9c5a64c19951e42ec60c556f936e152c2c985bf0fd21e8cab2956b228555b611686daaad70dec5c155698c5e1a3aab3cbdd14d642ee7ef90bb0fb15596ab2836514ad5596042855f27622dc2ab1c2950c5e20a2a13d4270fc555865cb835b14b5557e9b7868ea84f200c7e249b7936e16847fa89df136e16847fa95610e1a557ca138b74aac3154c4db85a11fea1c34ab08a5b037e023c0a781552a222edaab0c37f177945fe1bb870d22fd557e6038365155d544635990689f771a7483449b7936e279c4db8fbb2a2155460df8153011d5446531943386ca2df27ddcfbb136e05ec9148295211606fc53152298dda0dcca5b8a63056a448c91486f8a45718bc764522982f61a74359895517a1427e9408ff29f7726dc4f389b7155352bc0bd829515513816354923895533eec84581bf152926de70289b713ae0d944d449b7a13e38145548713136e1f843ea87dd01f6436491489d91fbe26a2914c2b5072e41fc366834b037a162492c81dd03be05e406c8323280a3fea86cc37321b20ad489191838c5e538436a50d986f6276284fce05213d1d662a5837b2a220b4c3ac509f93b60d6c4d449b78a961f647e985bf136e164c3598b4f13653f1631782950d1d38165548fc5213e43647028a6702f64aac5c04e058a96460c98e94330fb23f4c2e1856714c2128c70283d30dda216c52e8fd709662d3c52a8a5f0d521b341cb92750e15460e0bd854b0fc2437c884918324524aac3258b7aa453294c0ab8a60a307152c0bd87e121be06840359109029e1f543ee87bf0dda16942ab91611676433c34e86d70daa1ae428c8627230648a495590cd06e61c2c5bb922b16f148a63ee87bf14aa297452f8397243648a2999c1ff03fa0d2a86ccaa9213e3f140bd854b21b24ccc533864b17a953ee3ec8fd315854cce0bd86b3101e2d3c0a791091046437c55c87e12865436686c94330fb23f4c530956114b943660bd854b0fba1f8407d87d521be44240d0814f00d6203ca7d90d9171a192c52a50d98dda05ec15a86cd072e41fc1a5870b037a16240e881fd03b60364a028ffb19aa4ccc191861310564c4402694bf2aa1427e0bd90d92abe0d5c7f7835906b6427c7dd806b148203ec14595170fba50cc538555fa1b205ec52b92ab16e13f5e7eb94fb0ea943660bd955f06ee3fbc1ac835b213e3eec86c806b01f60a2c0a787dd101e50cc7e98ab32a2e292aaafd55f28661f647e98a8f152655863598b4eaabf05ec2a587e121be44240a7880f14ae192c5ce551789b2545a89bc6b3226d55762d29474aab72a442538a8e95532ee44ef8aa902f6296c9558b749553277c0bd8aa90c96296a554caa9176e556635995578b4a3fca554c17b15523f4c32587dd01f6427c5464aa99f8a2e5c1ad8aa9155e555635985a52aa71b9c37c5551856a0bdaaa7c06b029e06c2aa4c0850abe4ec4aa48bfaaa9b43945d6554b8d9a0e5c92c83231ff60d52aa4cdef223a5372aa3d1890049551625e8a7d0b7a550e31786c122992f7e5f9924117bd550602181708f8b1f143ad81daaa7f2cec1768b4eaa7b1b0487d553b8d822e12a9cc82f0faa1b4a23ac3d908e91ab635682b8a9970a6c1da540d8976532a96ac5970a8a139c0c286c10b5e18cca259241292e1cd440a881707da445c858900505fe476c96a86e3281954de02b8024a483153c92052e3a5c6476a71ec1cf1c7954d631d8f011cc2075427a8e1d1dde11bc926553386f606148455531852a422c2899164aa5f136c81047d38fa620226ccc045013a09f46cc552d818604c280fd01f03bd54ae03c941b026954a62eb8024a9f705eca7d55278886133c23b45f58bea0812a92c14f2591424e1939092a0ef01dc3199076aa4707841d580d9051604daa90c6010409534e35c94d2aa3f0dec52a551d8666520a923c06101e50f5699080d0809f0f547f59321266a013a252c4a5248d546e15a8719069607f48244fc58a960dfc35e817b1f8a1fcca86c7dd2a1a3fa2a8cc6330da945ee26c917aaa2f032c09c482787d6209aa8ac4cd0b91544e2ae85c8aa1f41242c6478787ae4eb23acc6c1030a0bfc3c390c50eb2543aa88d173102a207c07d90c52a1f3f5ca86c5670b7d4b462a592d0a8d3136ca3451fb8a2647eaa85c5b50d9a063492c848b0a7954261b2835714ad541e14c891eaa0b18b42a787d50dba146487e550385b23a4aa80c63b0c5e3c02a7fca5302aa275aa7ec37f170153ee360837b298153e614983aaa9ef0dcc1d554f5a4e2320a567c43d052a2b3aa06c13b281953ce21e82950c5e2b3aa78c3eb0e6953be0c58464a9db35fc6b0810b19d546163679184a9d73fac0db54e98d9a0e5c92c54e78c5e405c5b554d181b2534288cd117223153961f984d3281d538e35886ab0bd9538634e8ff2a233205488c54df815a0a0290cc3f309a2156c90c842f0c121be281ac4bb21fd283e81a8a0ea9bb18bc36a54dba02e1b5aa6cc37f13d5535e32a844c895712ac7fe54d58f6a101a81ac3c32069534e32f9258a9a30a2c09754cf8c5a13a2a66c3090a7941a62aa9068a0b7) (q (ReplayFast.packedGroup 6 0x6fc11d821500aa1c8c373870d055e0dcca5b828d29a643ea157c54f0c6606fc157823a8e873f7c92e8b6a855f0dcc15794b08e47085402a86330802014431d8ee10e1a1b9c36683270e460e5c385865f051a50ca391c21500aa18cc0df870d0dce153c39194af04751c8e31986cd037e153c3ec87dd0fc203ec3ea86db0a3a07741b9870b0cbe0a3236bc5a70196549a1e5c04904150856028870d0dce01543198401042a18ec77083cb065a0e5c366870b0cbe0a3453143cb8e1a1b9c2a784f913a20f2c54186d715090f2e4e8837306f62a14157d0fb051a1ae490d421580a21c3437380550c66100431d8ee1042a0cb43668c19152a0a54261828d271e197c3f4870b0f4653da146c4c3284e4e3a10ac633080218ec770870d064e530c54a953d14f5014602880550796153c3198215037e536411dc2950ea1085602a863300a20f2c41489bc80a305ec02a84010f3a18ec2d083cb0a9e18cc110807722de41dc7708fef0342475435c85190d7e1aec19a83330e7a1d0c07d876d2026102c20484a30b9214a402881bf22ce0dcc8bf82b506460ea410a823a80a317f41668dbb08022e8c15a8ed7055e1e043bc871d0e461e343b486a706de13d41468e6104764d9c02882168f3b1c4c1e5c70d00aa10041e58597866a18ec88843cb8b2e0154200863b079618b47708333072e3bac91489e687970f2c3ec87e10faa1f7407d859500aa165c0df854f0c661d0436d851d21b207722cbc3cb00aa165c55494c31405165e1ad85950e82276a1e5c3cb066a2b3c02a43cb87960154200863b0a9e54741cb82b5224626a47f9817b0d3a41da1e5c05507961e744db85a70b2d306614a915e8b2f165c282874100ee16447f78b9c879701541e58335159f1004534c63b29050f2e02a84010ac216943598ff300aa10042b086b3059a13cc31d862f2a021e741e589b7099e290e2618ef4936f165c3a080770b263fbc5474597a98626ba1e5c597089e0f2a3cec9b9152a01dc7f743cb8a9e130c9c787e10faa1ed436d85190d76101c205802d0795165e20084df1dea50646478ab480ab01544db90e50e1a16847fa855d0b92128c26a879d0b2e16842ae85c91fea1c342ae8a4327620c9c09682951d81290eab181bf18620a54a994829852a20a23cecaaf0c5e2a945678aa680ab01543894759902a1594a3c443f82c238f202ac759087e26dc02a879d286521ee097813909a603f23cec1bf13a252dca984785a9ca039c7fc4759887e298a36bc29529cd10fe3c289b7087e1b5c3ec87dd01f61d643ce87d90fba03ec0df854b0abe02143c181df03ba0a2c06c8179026e04bc0d984a3015a053c402479d9fbe0dfc5c947598fb21f7c3a587dd01f606fc2af8085031a4ec40d9814f06ca4ea405694fd1fe11b5e2a5808518321b5c3ce87590d7a4a7443d8a6907560a2c1b18a432a2e29fc2c985bf0fba1f8485887d51b131c0c33f86da8eb329e43ac8a888f3b0dec1bf8a888daf30642af8085031a06cc0a786d70f3a1af46c4487b8a9621ea6c4ca53211e29823cec54b29f629e456187df0b221a8c90346d79b12450c2a587990f3a1e8440d90b10faa431428e86d70b7e1a742b28593169e476c55c4d8986fe299a60cc0850abe4ec427c8a55253a2b0c5a6c59126f910fe4db878500aa10fc5a68c190fb21f7407d8fdf06ca2dba60cc43f0fb21f7407d87e310061f7c3a581bf010a306488f81b102f214ec0a781dd03b64ea41b980d9015a4964098865f09463f1260cc7d90fba03ec7ef87e310061f843ea81bf0b6a157c0428c1902ce493c0d9817903ba0dcc92c865f23063f142d384bd1711306695a87d90fba03ec7ef87df0e9616540df855f010a1bb460c814f02c2069c16f93a9015a36247f8c78329a2077a6c4c373069e22842c281d126a6416c35c853c98333f7c0df855f0dda38f4a0381b302f207741b988a1209200941b383510492035a5a6c9b700aa1e1421f8b4d0a962a0ea8f829507561e8440d90c5030a2a0a5a6c9b70f0a015421f84f916992d562af8169009d2d36529875914a910fe2af80850dda06349d883970d9a06cc92c814f0cbe11945608175009610fc3ec87df0e964ea43f18803200a0d942ca854b16f6068c7e28455094612cc5bb8b790b4e3fc221fca53087e3f4c530443f8fc21f5421f8a6095831b342788145028e43a4aa54465831a0e5c36683f124b2157c6c485b50dda13ac1e985a5209a11949c290e907ea4124326954b058217b23c2c785177121ee3cc87a1216243149714877831a1b341cb83f124b216d437684eb0b4a15646c4853d209218741ff84910b191e16389878514b61f643ee80fb1fbe2e1a3c2c9b700aa27442cbca5b06ca2dd221fc6a329b90fc60ff81fb06450d061cb86cd24b213ac0c685b50ab214f481c8d89270a16943768341026204dca0e80d504f61be41a583f10d521abc0ff9275191d0fc631d862f1de90d062ac84eb072e542c26f4055936e55845a68c1906b6157c042805527620d5c53a42ab8d824464881405586ee071c04285af10ee21ec54281850d82489c97f95330ea61d5453a828b16aa1f543c284f92a2e0bfc1818ac1156a0d0415584e70a8a165c3d7851f22e610fc21e861100aa0fc260cc55f010a2a5460c8a95037e306ca5881850d823f7ca9983650eaa2fb43ea878509f2) (ReplayFast.packedGroup 6 0x10c4db8bdf288e2eaa5efc54b17ea2fe425c8593078616f48a287e0936f16e40218051136e2f7ca9e8c2297bf26dc01085a50b72010c3a6854b00a212e42c985bd0fc21f542ac840117be546434e90c7219e40f402583e30baa3f2c76c4ac1a48229f24dbc051004216e402187130b4a15640c684eb0a9616d4366853d07d218b44db8a9b0b2a16fc3f084c30db926de2a584b90b2616f43f086dd8ab21b721a0d2df0c6d010e3898a0f00a2008402180851749010e02183408ed3152c2c886a3257e53721a0c051174d010e3a685930a961b9c010805106820cb40d88c290ed231d488f8179030e26dc0df81750b7e010c02587dd0fc64c4425e80fb1006189c0ee81db06e60364385812f0cbe0a2c347476980421d341a0832d0362053c61485930a961b9c02885a50ab206e40bc8769136e06fc2df87dd0fbe1f8c07d874b100607740ed93a906e60364056870b025e04c432f828b09461a3c31394b3262126de2c9854b2a891da69be8c2086831d342c9854b0dce008402881d9031a0d0463a855f1e4a1da456089b702ea197c004800b008616fc3f1880310f60a2c25e95688ed300843a6855f1e4a053c2c9854b00a216bc25e85bd0fba1f7c3a59005220206fc9d4910309ce46bc0d18be708a218bc3d8833d0ed1440e5fc835f1899440625e80210abe3c940a78051220246bc536510180a22a7a63ac54b17e631d463886a30b7a119684694dc868300848808465068144063a6805114b243765b990d986be2e5285dd2310b7938f61c392d49853149c919474d941e1d342a78c290b2a16fc3f087d5248230a42ca874d0a9e16fc3f087b50faa100401084f900a22b3c61184b90c66440471e4acf959e1d3284fc4f51cc12b3e0108327159d30a63a6854f004201446148a9b09724cfc81bc7e1189f1f549204c29989e13e461481b100d6153c2008c710c5a2a6c99f87e10f6a10341e18a9e989f0c9c53e4c29829e2a6c9228a9e8e9b2aa402887ed175a16549be8021010a157c9d8874c98330d8459c4b6b8c5e2daa507c051175925560c3816103651d360288b848b2f199c54e40b589f22a7a010c74d1552014401080b509b640842d38ff5174a2eac0aa863b0c5a01dc7308dbb1ec64d9a282c15509f5008638980210a0a100431d862d12a9141628280211552014436684010ac216d431d862d1a4e313c644807702aa36ec7308fe526cd141655480b5004210042cb85a70d663fcc282495586663b82282c55302f606fc627807703421cf407d94af22cd00860288aa9004205ec507850502e60cd44aa81551cb9283e0bd8a0b261a30a436088fc941732246138a098b2a4df2282c05115521b9c01090bb06e6141405a8ba509b2169c83f89b7039e427c50481550c5e39840b8808122e928263738505136e0144554802121760dcc15a834b0ca202d42d3909f20fe07440bd8c890c5e208c12881d5019638724aacc8925562fe2282c0511552008485d817b1756192ca574021955205ec05a8051174a136459d8b4f029e1acc8e7882301962fec1b48b38801f003c010816e816b014405a85a11fea14145058a09097618b43868a1312aa283426a9021141d255635e854f0c5a12ec21e83eb0cce40dc90487c10dbe1f54480d42f0da514160288ba700a22aa405a85a11fea1c342828ba502f6154c8b7909d253523f62a9862f22d62212282c8fd016a15542d0850491fb02d42d08ff50fdb01445d2474d80a2277205ac051016a2772345c09f01a919160a7880e827b16940a79474816b1c4c0bd8aa900a202d4627862d0aa604f205acc19066e154c0bd8aa9037e01442d790d9220623f44808c7f191218bc2cd8ad302aa25548cf88850d3e1a843a688010e7e1c940eb9005104202d41b681a30db61e3c228845508b21afc3f690dd0c8a1a2a881c17b25561d143f087d50b2a1b9c3258bf926fa49ec613869d0e3215e437c50d98dce154c0bd81bf21b231dc31783d322060cd45fd8ee102a618dc04786cb0c260dcc3855103920616d42a981bf101e05b40a79109011e1c941b9882116d61b6c61486b92976546a86cc7450fc21f5488192ab0b4a43645f986b31fe5306655480511832154c0bd862d189e04f663f916f00ee12ec28c813c989f16543a04c1980a22aa4888855302f606fc2d78c192176446463f8c4f191218bc2cd8155233e22143a6873f03ae401419e81a308a2437288cc17b0c962eaa888c17b25560d7c6274c198aa606fc8888c7717f63064407511182f61d143f087d5174a4364881c14f104543662ab85a5297e433a85dc17b037e459c86687551912437c4425077a19e14342ab8dac9fe316440ab86a328813fbe35c921c98e3130c25e8c709c7b308487f8c2699a70a3ca474c19829e52bc0474aa980a22962541c147009205d24dbc6cd247920a6065812e8f43012c669479d8986153c2d291988f031e84862938e8e87130c2e142af8a4a126a11dc08f2212159ca1842158b721c4a02ac507236a433a028c0550a9e18cc15781bf0476085402a8633055e100431d87130b4201442ae85c909aa128c8728ee10a9e1d0c1bf878109f20c9c61f8c3b186e512c1f587b30d3a053ca9a478186fe0854157836517011da63ee87e101f61f5489781dc8e470d6c5d142af80aa0854319882914cd0a3635e914e842b0154319854f042a))))) (q (q (q (ReplayFast.packedGroup 6 0x87a94dc02f03aa02da94cc2eb28a94a5e04980b8a4e33c64794822d1e1149a60ea8a469c5b09a413982711c75389e716826f04ee389a716cf1f04da38b274bcec104663b82747ce971ca613d474752678c4249aa181c6c506054996329824ea4a70624804502589964092928c593097e1702923c5ab0b26494291ec14502dd48e60c491bb1cf147ae1d38042a2ff1b343854483890a120c28c91ea91eb03b4a0085750af2126c29c81e68f8b0ca488f456b8fc21af40bf837d2981121e25a88f50fba45fc3e241e183c2077c28d851d0ad615b4243910d0e0939e60c481ec8f4b09943d24e699cf20b647344b3d967a2d0a107c20f03924fa259ecb3d0ce6199c7665233a53a1c3c5a1522d82aa023a914c595244b1af49a952238b2a1faa90fd3d7037148762ca85be832f065c18e48f58f7e03ec47a521b85264a5a880c01304a91f162e085c30ac61f122b3d1010fba159a906c54125b932260e78c8897f715045fd52078d9248e282ac54327fd414e2af94068cab1954a3d4315862a0d14829905504a947fe2a79264a3fb152c9bb51ed895249c28eac4eb269d44a62a79128a363154c8fe471584c61c520c9c18f0325464e2a79192a13b151c84e50a9a66642a23dec4a90f7946962228656a3370a5c3188117081603641f48519241a128237fc1c7216203ec37286fea2330dfc33387009e7b187c83d4ca3830a44622b3c0e1096a3cf42e185670ac6143c0ef91ff28cd30e665191e71871466605192468f8b144c3e2517f8ace17023e2c0e10f8a120a8bad1e722e945ee0a787ee9e7b12d42e091010fb91c0607d90b10e021c0c2b68f3ca2eb1f742e0516fa1c206728b5d2ed0df1457e27884ef058d1f4e3e986a4a29f1c0c28c93f0a28b1a743f7511d8e7a437c07d87e1223944ce221944e91f3130c47c512f899249da88ed31d0ace459a3f9c54d02f60e1c36291950fe6159c7f451198d8a3fa2888d25310653f3603b8fcca20717e48d251018f7e03ec07081e103be146c8d84c278a96309a87bc7f302f6152c35e93f32a19186e30d86d09a6b134c69a50d38786466a84fc54b22113ffe22380aa9fb31be435585ed0d621be271ec4ed2531367e26485c29327130c264899299a718743384ca588f211ec22184e2991713bc35b4c89857e5052643c1ff286d320e03e900a9903110c24e4c738d4645ca40dc54b030a0dec40d9142984f1644a1a4c2588f611dc281921097f7164427b437786ee55aa5efc5b322652b3e3df80fb0ada15a49164ac187b2141a554d4870fc129f6070922494870234507c63b0fad282e2a5862d0e86130c3f09525233123d607088f4936f0a44a4748f5a446146c24247ed8886132c92a46dd8c5e334a27dc54b1fb102d63518def223a1b52028c2bf0299010e010804321ca283c27d80b5080218ec3168051065a3b82028c051016a18b4200863b09f6153c02185a7004243940c687ed09462aa42ca85bd0e2634a469387e10d9a1b745d5817716e51b762a7855921a61b723f6c0b50c5a100431d8a428e9b37ec79882271e9513ee010804321ca283c3a6802109f202d42a7804321ca01443f685950b7e1f843ea87b511ea053c2ca854f0b7e1f7c80285a70e261b9c505942f09f523d62a784010c7618b436d86d50a321b0461384c3213e101a3f6c74d004213e405a8051153e16442dd87e10faa2b023a6c0210086439456747358b2a3ffc9d440b58e6a02d402187ed09b200843a688f48e6b02d43f6874d0042010c87280510e6a2fec64486a32a922a8239ac0210fda02142af818d0366053c05a804309b21d34028854b0e6a06fc2ca85bf0fba1f7c07d874b136d1cd65368769153d02d605a80510042553402140b5816a06fc01087ed010a010c26c854b0b2a16fc3ee87df01f61d2c39a814f136f4ea4056813101b2076c3c2c51d26a51cd6042855f12aa13649e79407036637640bc84370862076ca5183d101b254b401240b580421fb4042855f2762010c26c874d21ca01442d780b514fa2a842c881850f0a053c360854509ce18bc5b58735102e0fa4802921e8f0b151443590e5154202142af93b114fa255426c93cf280e37642188b6b07a2207c01290c50f0a4a4c2598a9c91f312cc63948f58abe02141968f25223e14e40c3843107a205d23a6c021008615643f68085169e0f348bd4043804201444db80430a9e1d3463f85a10aba1c342e48c810946135435e8c7b07d6199c96b92668e9b010c5ef802100a232943a685a10aba1c342e48d9f0946135447a926921ed23d6010874d0aba010c38685a10b92128c26a8051194a2f7c3168c8724e2320c47a8c2511f238f2643cd9f0a9e16bc6458c2d190e139c0c294f0994b010c5ef802100a21d342d0855d0e1a172425184d5194a2a6c87bd4f51915329687b862d24e22fdc64193b1212601ac0a78ca4a1ef2ffc6458c87212618cc1f58c7d829e1eca3a6c04317be26dc028874d17f6322454dc6a32895010e02880430b422a6a5fac52f031643da5efc051004226dc2ac85a517be2fd463f870d2042320425184d50d7a541463d87c1105e47b25facbdf00a22fd43899021094613545d89271175131d61fc853c97eb01444db870d17592f7e02885a500862a6e7fa8ba4936f26dc2dc80430e9a01445ef8bf518fa2a6c0bbc1771fa52fd602885b90e9a) (ReplayFast.packedGroup 6 0x399e22586570b1602aa729ce5d05b63b9a04bc643012d347e31d860323160b8434b863725be155c35b4d1d9a3e347429e4e258622419a01ac273006934c62af9184994f0ce419f8eb2993b0254634c643048d0e8e8dd83a284c3098401a4c5f8026002c0444c3d987a396472982251ca930f661e81d51c1d30f60ea8e15044a384261ccc3905ae0b641678e74987330e416882db1e4530e673382d31cd904160828e1498674d8c13b82651c49109e213863a96ab06548bf858b03dd2cb62a8910a9657157c82d802500fa10c2594c123164b07240f348f589aa23d2590c18b01d2079a581c1b524b606c2567c6c5214d12a6254940882bb04ec0ae487b85ce3f2a20ac297052a2572155c015003603da0edc2ab03b621ec95a832b28822d5414d83af069609241258abf082a031c824947c957f002400a817520a50aae43d92b506520caca208b55010a0a6ca8b855f05562afc82981b3030e0b1c2ea85dd0bc64c4481e83e70502002c20a4abf810a0a6c5aa944110f60cac95a82ab0272134c09781db27ea0ca4a8b855f028e3f2c2ea85dd0c6e4ba421a83f71a6205d2155c0c720a22b3a0edc87b03b651045aa8abf018e0aac95a832b075e45f43888af718222fb4607870f2932304a561c4a928150aaea20887b256a2afc567814f05360214a8b8b5503b6031c19483af158645f43888c9f18662c8462f82ab19392b3e042855f20a606cc0c3941a95870ca495a83af22fa1c443878ac3159e4b2c96c8c3d18d24adc6534acf98d60d7c5624abf810a0a6c5aa81db10f60cac194813909ba2df42af8acf157e0a2494c936d207a182c02485dd262206ca567c2c320d605240d94abf90f60cac5678085053604e426984dd0652076c55f4ac3960a2cb45908b29165e1b1496c4abf8e1e0ebc3398ac3160a2c345978383157d2b3e14d8085025e4d9c8614ac3a8ee2afe55f8ac3159e19ec1698fb6959f0b4c7c04ac385a63ed255fcfa31eda19ec7d04ab3828a074a43dc29b010a40240c3944103164ad4a0d812f24a6078c43d41dba8822d54042829b2a2e4ad40ed81790312061c0c5941b15262acc5328aeb0272128c09780d915012ace2a580850536545c5aa9441256a076c0c5818728362a4c09c84d3094604bc06c818d031205e42de87dd0fc21efc3ea8ab326aa03645b58b0316024c04333870f16112ace52a854b16d52a4e2c885930b2a2aca540c1bf238e17020edc0850536157c0d981db14ff031c0248288882b021443d93f504a9078e051828483b7076c0f194470ba6021414d95170abe2d54a7281b3029e447c194832b02ea2a4c14d951714fe2afc5408415156646bc53844158df6164c20a4abf950e2adc55e8a3b070e1b142c9843d097a199c9c34a7f8e1e29fa0edc08516aa447c2af81b30656511c2e981e302ea2a4c38794470ba2447c194832b010a157c0d98b5502ea0054111859503c60a6c0a781db0fae40f421984a3082b18bc55f41dba88e174488f8329065602142af81b316aa05d400a8223028a16540f185d51f960a6ca8b94e5029e076c06c8137025e128c056943116622c8c592843d0fae2b0c9c493790dbe0d4a0edc595010a157ca7281b3029e447c1948415210a06fc0568139094617043ee80fb18722b3c0ed8517030a491c61a4a93828a006c14d930903ce4d9c12a811f28ae0a0a20ac32b0abe2c8c5928b2b087a129c3eb9293285a1f741f4926e83c7447c1958329010a157c0d994470baa0a6ca8b8b5529ca053c313860302ea005400d93c92896105409b813901b202b4a27870f075e4c2c0f18a930b2a42145618abfa59e2afca0c4ac396622c3c5918b25087a4f9a55fd2cf235e4b4a549ca93146e28ec3b48a2a952729fc55f854b1526525c5354abf950e2adc55e83870d8a5022549c54b235e525c5494a7f95862b243b48a7883c750cc8428a7f2ab6078c3ad8835229612cc55f50858e6a144c842544fa7ea03f2a25c55f09e20ca429e870f2689511e88f832b010a157c0d98b550536545c9748211288e0fd421a861902ea13c465a92dea88f447c19580850abe06cc5aa8175065200541118211010a0a6ca1b5311810a18dc9884b5596aa5106042829b03f207ec2f085d9286f18dc3eb4b55a56a2d52a13c6bd1bad2d56042918916aa031c060941b20b60a6c060855f010a414c0b580c7285a1694a8b83d3284e2044a1ac2830df23fcc3758254a59f152c9674a8194be129c52e4a7f9502129c53f5085837e42149d4543395ca129c57154318b2a4ea43a587df0b8150b681e82110c0e10d29aac1bf0a9616549aa4b5585360f4c2d28b5509f208441445427810a157c2188435023e18dc30c9412a20b02148825251a4a204569af81149d2f3a5c7454c0f8a8a152c60754198d7a1b045f2508d8a9618b42dd908d0da5501e0dc81b500ae00f49c8540183f254a410853ff807e4fce3038210a7e315640b4942ca79f062485181e7026e072488d41e3838e06141c081e2a6ef0bbca4853678512012410882850ba64d3e05182549c5b002c07b4e279c5a389a976c5130a36102a027c557009d2cf659c829f052a18bc59e8ec9280618ea919cb3f166a2d049198aca9f3f194c1294f2d9f3e0b3c7964f3f85523cfa971c54b0b854b763df90b109053eee0a78fbaa5af126424e83fb01e54b5681192bf8026)) (q (ReplayFast.packedGroup 6 0x6244e7832b223e0e341c9871117b22e7c5dc8711189e2f5a450c9cf0656062488f838d07220e4c46688a1114e22c44628c4fa296313c41749cf86aa0e341c989cf17462e845b886a314ae056c7448f3f8e222e7a4e7c35507220e4c1b989cf17262e445b786e514aa51646f749cf939e2ede5bf835f14c9273e4e78bb718e71c445be4bb786aa273c529859907261fac5c049cf87260d7c53383550a8a452c88a8c7286ab0ebc81d818921460e341c8839306e607245db854906aa2e345ea8b9d0d8a1b944e7859514c10d560e4818921460e341c885b709d64e142ac81b5037201940b5816320d601e4a0093cf104a2284453889929623cfc154812d06a94f3e454885f06be22725dbd11f116222cc4128bb6a0770624851838d0e2222f44608b9f17a22094531832b176b0d7c5be41f383e6183c81d41c9a79e07240c48bb48393128c0c4839301da079c2c481c90936127429283bd07f24fa42f3866ea79f128ca7288f501da22f446083b1279d53960c4911f0e222ee42578bca976b447c25984c317694c6e98d8210a9b32df41af8a62a58f4b1c12885e3058d534e31784b3259d53462d38bdea98f1d144e64f818966199c7c047898d8a1e248a554c583ce162486a48878c5a0a32241c29906fa120c44354bf82fe1b041be94c6a65f0fac2578667265e47923adc0730c5a131c87e881d103e404c83a875a8d57054c2cc940a85731aac15c54bb8c5a3bfa3e9c505291e17f43e9546fa8de1eda7edc33527460c823c4c78902fe3f6aa59c16b0a15487e1949256a29f0ad4871831d0d9e487a0f0c4b703c1120e85887bf0cce12dc8a741e186fe199c24180e103c1502633392dd0f31499e1bf922ca1e30c94a0445518aa243c281fc0b31c0d3dae99a82129e4340fc93343559e4208947b541bb83760d5243dc69710f5443e8878ed0a183177436782c906393d1686088849e733d141198f38a9630aa47cc535f9d0608cc752534984623a0a99bc30d0ee948b60df854724594bd62a692ae9d7b15345b3c17f16cd069e0d681a70a793ad60c292f505fd3ac610e93e10436177c00484388f9301dc0aa87c896cb056c5b24c2782ae309a5b2c59926912d7e9ac933704152d6e0df808e895b2d6c2568b6496b72d7c2538b5a9d0b11bc8d14e578a7a0c4c9934db38ab2431a016c2652952095c742802d080236cc75a8eb11c2601141378ead1d7a082c1748e569d7b00dc75e5057806e415a6d9d4a91d0a033e12b9028805b52a47428257005a3ae46c58e12805b52a47428257005a012410582e91d6100b60678db329523a1412b90291d6a1014016935f1cae384c75ed0291d6a17e4022946304163af416684f520ae1eac40686a70d2a3ac416e8eae819f033c9afc26f1d59033ea548e8504ae00fc7098127019d021e02c81a9010d033e62f80ce9ad704ec6b54e13a6be384c1328e1ea95f3a141328e949de313d477854a984e6097c75d535f84ee098c75d4d0d84ae034a596c4f5006e057e09d869505aa057a41ac17b0aa618b426380731a1a2cb23add2ed16591d5e0bf916089071d6c41a87570f86038433384828f8f1f1c82a5337809a4cda909d2130b16480a258c3eb096212127c0cf812525486e36293189b3b4d7c90d45638a961af42b48563139d1e063c083aa8dd319ec3428d9c85731ba415c548f82aa068aa45c37f219905f6029817d03391f1e3e387bf0949521e0bd81bf06fe3fa21a4c347069114162cc85048f2b16640aa81d68713001c3ca83888957166c05984aaa8fb16942c6547b80d6402a594c18921462ca488d5479822a1702a3ac157011d519e86f94c4a8b351e43e3526fa4de18da91fc5a7247d515e2478672a1431c348508672a89f181c1a053778c164ddaa25c53d083206e2a23c1ff03f60c62a20c1cd0dde0e641a85433a8663c34117874ca867080411a874ca8631af4381542d8d7a502a8acd1590b7d502e351934aa8130ad41c590e306960bcca03c7f507691ede31787b6a7cf04040ce53d9829e41a29e4c1bf2a654e260ff81fd06a94e1e27782c8a6cf016c9ec53638312079a9aac29912d14cfe14b8994a6230a541478b38a5b3029407b43779c2a04046da437586ee2b6c1ba8adc9a9f16d46a7499b8c62266a67dc18b1b9509d613a85fb19f5017620b805d07fd334e5ca8adf07022e125fac53d0c9a334a244c18717e907960f28488a5a7131c3168f84967f2cf459f52b78c5e522a948c0d924712cf62d08b410e1a1c4459e526f8c2a496e208863aa4a703b49c55247a8562e7a8e8c1cb03cd471e35e9539288539a673482db295146ee16c8f20a3170b4c796510b828e3f2c1c582c8a14f01f40418cd1804a4124a2c424780f202140d4926a800b169c7f9400380061dcc1238001000a3342001c75f0ef6000a712ce2500c942160c493eaa0e31af48465067831a0c72828c59f2a293ede29394069f6b174c31b4fa1a3a217b273ccfa11cf13e8e033821e9f43501c0f44f81a5ba1f727b6c18b00fa40223acc54b0d7a18b484687590da53c8e948870a9d673fac02a4e75818a03340124c19894e4cfc92387dc8fa30edc3e845cd8b9a3a2c1398ee28b9b306472e81d51c2e01142e64c198092173670085d31dc6099413b8eb1253e385a2e5c35b1831090e1208243000200142e585cd20e20812736c7090ce5) (ReplayFast.packedGroup 6 0x14a49ed83bb077a10bc0918434895752a425388b7096652a425580110046007c00c86ab10e620e49e7859124ee2192355d4a9279e12ac3a287e121be1aac4b29215107d1aae3a287e121be16e49e783bf09da4fb497a8011003e0344270914689571aaca5485b9116e00441df84ed0046007c41b84b5094e215494987df27da1eec42980d102e2212c25580b309ea3832355d4a9094e52a446488b7109a429435588e1261e21d2355d0a50a9616442b588650d8212cc968456b82aa1f2a22dc88b2952116c253c5a52075116e81d88af077e13b49f688510b1e235c46488b708b622d446486bd0a9622dc0088023003e0064a2d87dd0f7e129c452913b01b24e642b5886110e515ae944856b109a22e4355889c8ad7157c45944a7916e23242a5945b0fc21f542b5884d0abe4904459445b877e13b49f6854b122e2454441843d094e516c3ee87df0fc21efc3dd90050faa437c6f788d92512238c36092150db6215c2af8d39121a116c33b84a490a3235c464854b0b6e22dc4858851122e2454a2d87df0fc2401486f88831bde236494494a711c6062490a885690a3242c46b88c9116e1af42a585b70022008c00f801910a22354437887328b62184a538865031215ac4254861a512423c43048d591721f643ef90051bde1f8486f88d52512227246ac5b7294e05e40c49331109921462a585b711e621b447d945b0fbe1f8480290df1bde235494494a702f20624998885092170efc27693ec890b23242a58485121642ea46fc7dd0b79235e3778e3d1192152c1df84ed27da1694791886f12221f643ef87e1200a1f546f788d725122dac46f4f238dde0e640e685e50bbe4c043388f22a66305549985301916e23242a5945b0fba1efc25380d92602197c484d0d70a763f72242c8b712164c0424283eb1211243e2d883bf09da168448754b1805a3b2a473c8690166239aa57c14f05f948c625385930a2214642de923121d945de0b89176a953445445451778cce39948bb884c9dff199c3188efe9c1b138470653cf803e006407b913aa22b44544644c1989ce150460c511590be4f3c88a8595116e152c25985bd0fba42c49f4870f11a151662af83bb077a4f6c21753e98dca47e29e7c8c10e22445297ac8df242a244290dc5570b4a0eec00880232436141a91dc189223d246648c91bb178d486e90d90c6a4470eec00880231a5a4eb490dc6b302dd392e77f8e4b0cce038442452179192010c4455115a22a22ba8e5c4ed077a15646a74b5587362d528ddc3bb077e167c26b8472a2ef055445c4f738a82472a769cca71da537ae19f8f72986737ac6194f2da3763cb2888d1112295458691d926ca07f038481f511586b6217a81dc6ed1c7b16dc0e68e3c97731564a594bb78bbe006410f4b4da95252ba554c1bf242e49b2466c5830afa14f2450c5a5218d1e263668712872740242af917686ab16549a9851d1045083e13c8d5083932d343888bb70b4a07241c6839107260dcc10784f906aa53645cf435586aa2e0c5d18a570d8a4d6a1aac355119a16542a584c90b7a1f7485891dd15510d562a58354841f0dcc5dc820f0f12276a107c3732076083c450503b92b63f3c3f08b8302fe4a3c88a8b96841f477481d820e97732e3c5cf8bd912ce279c372817f251e476c5dc882f222b155c8b04bb7969a1c440e4838d07220e4c5d08bd712d22e445ed914b106643147e789e909f22eda5a6c71103920e441c98b4d172625ac5ec8bd5099215045ed954325252d365a6911503920e341c8922324362e42911c4c912d1486e90d914b1741486e41990c525262f4a892c361166944565a690b38e222f5a81dd0b31f9d2d36388906b071a0e4481d8b83173e2d345ce506b8a9615145e8503b86e6477441990c50e22072481d8bd11b3e259281dc37323ba20bc3ea81c9072240ec5b58958a0770dcc8ee8833218a20bc3ea8711072240ec949906b0b32298a81dc4c9207541ae1b991dd1066431441787d50e220e442de903b96d62e3a81bc35f16fd3cfe0818da29d13296c52e83c314c138b60ba80091c593576038807513bd313e0b59124939f1b944e74aa99162299a4e7d1db21664d0a466c35f12ad1e264ec878913d522861b98b9314ce2f6c46283af11411e264d4922313d1083e4ac8931244625a20e4c20f07260724153c71117b10726107838d1e7e1b940e4820f06e61c445eb855325c9072610781c90e22279a107c2a703920e3410789db13ae0d7c0e489a9041f0a9c107838d072623345298393071a083c15388cd14ce0e4c1c6820f054e23341b9878914ad23363a288c50fc2331c86f92f516e123165d188b186be2e02153c3af054d22860bf87451552208a153c38d041e07241c98373054e27a45d08bdb198e2992153c6c1054e4d6c53342a78a9622c4450814f02fe0a9c41787e122961d1452b48b18a96228417e8a5706ab0d5453348a193b627ac1aac6e525c9083e1c88b9103920e444ec839317260e345c186e506e6476c41990c50e8a29520e4c38d07220e4c1b98355139e0cac0e488a111622e0c5c98b91114a1b9435e8545041e15746ae8b8e9163273c19581c90312447c1aa838d07260dcc45885910a822314627921b119a2e82627c37307260e340c489cf0656447c0e488b106aa16442a088c517b6233681b9292918b2ef490d8b969163))) (q (q (ReplayFast.packedGroup 6 0x1c9c6a08771060a21241658ce7066e4b0a130ccf105ba33da120c4570ff60a0412d8095059a00c42e5826119ee0b8414b8d070bfe08143ae87630ee21cac12080b684c300c412d8095059a242c170829725361ca43af8261040a17fc6d0490b812a0b3482381d51af62124675810304ea361a2e5c201047e0a2ca6f42418ff6096c04a84ef09e2090419b82cb03aa172c1928cf6903300c40178cf088af115c67f86871a05115e0ea825b015a15cc11f828b050a160423b8a470ff6160c22b82e10df1115e6c384571afd1fee40c8d148c93363427a8d7c850320643fd8d151a5e0754017825b012a08fc14580ad09d619243bb872b017a113c14082dd05ca48dc6c6890b1af90a061408a3e8ff7206412d8095059a33d46828cf70c920b74170877319e2341c3af87fa922317fc1024819867e33bc166825b012a090440c877705264f1a487c22d1a8d24363b9877b05a9242e27a84eb03aa2982483c4010c750dae1b5877c91a3160c2b98d809193160c2b986f891730c349ea48b5807613b427880992a6d098e131827704ca38c2131ce3b04c63d6214ec257053922ce6d69377218d22be10482f2915317442e9866e8033006400f80f2914b16cc29584930b19222e8c58f2c90bf180c35b484d9fda0e72364c6c920b920ee0a381708fb70a4c4b345d79c1638da2e2c1cd24fd00462e2870d0021171600885c50e2222ba2e2c01111ca008c1de83bf0bca177c33784990032007c47380f310be171481d87da8023008c008883b01da175c90b483b8022175c45788c1077e008c1de849b0946128432f940511661d0c3f1880312191f6e1ad88a88baf00444608023077e175c44587db09a650146b780d9109a15340bd91c910bd1f6e2eb888b0022177c2f288c100460efc1de88b309861524387866f11ce234424c80d9024a133c45a8593232a4a1c45288a90716217c1da8907065205ec42645d78022008c076883a8023004445c81c90bbe175c2f288c10fb622cc3a187e121be1f5400f88c90c6a18b448593f51dd60954454833b1d71242e4599151109922e6008801f003203cc41dc70f11cd1f6e41d829711920044460883b09924b8c3f4873310be1c3c01185e50bbe19bc47387ed01b23f8445a40119182232442f85950fb622cc008884d24364a9c45c47db918220ec26488af11924b8c3f188031216008c1df83bd0c5a1a3c32f84a101b21f6a008c85f1192242c41d80230022007ca2c84cb116a03449ed82a3016618bc71c490d9f8a2322485c8af053220ea1bac37519a509d6018827483c702640f149078b2a2a0245bc4bb116d15ae2a0856a9207154c96048fb8bfa2cb2479c547291d23c62c98f7284bb097404b42d585aa35aa476c11b293d14162a38504806b0b5c01a48eb8bfa415a434c6f110d1239e7a7802291cb3c4401148e3807e4a62470c27f1b15237605494d691b3169c7ec48d7a88e37c246ac5a12431234e2d28c24916f1514869489d896e29f22d5c545281914562d5851490eb13044db423b8a9a08ea439c185159d21be0e894388e8715243a1486d8a9a4422434c6c91c0912c637e910d096121962ca916090c312fc92847db9b3a1f6a42bc9f702aa29e242ac6f1240d214e32188518f5a1fe432e484f80920ba4105484b873e07241d248498e12515a423cf29108b08bc78448438b462b0241fc83f10863c6c1168f30908708a41128f84907f3d2c79d82331e1920e641f883924e120fe79c8f08907308941148f76906f249449384c114311f2e0fe800b003e028c21c47c1841a082c2e9800b04a507ae9fb81ea8bd33bdc22c8eec8acf4dec2b3867b0cfe3bf22b3cecb0cee3b220f5c1eb039609321e8c47709c60f4423c445b832a526a1ddd30b00920eec2bc923d02ea06b481e9299218d0eee024930b22aa05ba1bdc40107fd05661c680ed262502be0ba80250316209204dc599015e05640eb4023a952008c38783bb0136232445b804306f6240c43688450a96121c07091c90cbe0614a7488dc86f752a4011870f0776026c46485e5008622dc2ef883b096e19c4a7488c10ace0dec4524023916e232404d83bb0bca177c336885f11a2230433380110046152c90e84870fba1efc858932f107622cc95a921b22ed0eee2f285df0e1a19b41dd809b03b2232445b801f00321c444838667008603d442280e11c990eee04d88c9116e0eec1d388830086078441c43bb81360e9c2f285df0cda16e40ec88c9116e004400f8019008603d41dd91bb01a2116c424903f1231116e0f0883a87770e9c02194a51c9618b448681e1108d026e04d91150776213c434845b11da488c47581550022008c0b888b70e1a23c42f285df0cda199c73243bb8bd2222c0e6890e8137222c2db818901360eec2f4855d214a529a2f4c45b11810eee44591790137222c22d911511da1c342d088b7222a23c433385e50bbe19b446481890b6e1574a1085e90da20eec2e487c1013621a4696909311d6234c2cc815b28591f060c485b70aba508400f801903d2079c18780f7024648ba04dc09b11ca5294a5d44858f8220bc997409b9fea1f94421809b11ce388222dc88b08b6445424293f51151121688a848511511aae86382ef0a0d12ae17182e50a191216255838d2626036425388b7077e13b49f6870f1526390424244aba95212ac1c6931321d6) (ReplayFast.packedGroup 6 0x2fe66128ce891b32e345048bd2837b29840de8b9c8cd73ce45ea41bd9e463c6c79d86ed1e46279478d85b917822fe43a287dd01f61c4ca7483970e324ccc85f81bd0ca22b9c0bd8bd30022010c46c89650cd649e45e44bf99e4627947a28bf9260e2c4a7a2c36516f53cee9448b7b06ca2eaa79ccbab29162b9a3c2c78527f53cc625992dc9e5b1f7c90e4f2393ca3c6c5e08f23173a4a245bd87450fc2437c3ea815317a63c7c8d84f23973a1d143f087d507163c8c19290e70d3a49ec5e94f2395ce4c1c5bd4f1f8d3a0012152c0c305493c6e5c68a6113ca1d143f087d50a9a2dac5e94f1788de0a22789c56523f13c466cf8f09a16a53e2459cf09116537461148dd09e1b363c7134f099b5a1aaa641c1c922f930fe8528c8291674cd4459945520ed30ee0b480ae95132a246188c3b186e1ef461f4ee78aba06240d94ed38b3e2f7a75dc0630a56163445292d89d5f01149f94e658a9a4562729c57906a5393636092ce90cb29dc6028c1115f215244324e4b8ab206ac759468b8ab213ac990868a848f06bc12340d58012004c06a4e418a4a149c3124e3d8dda0d4a71dc3bd077e12640114e399c7238ec12c826f1e2d38ee78f82651e2538e613482731f3938de15d90429c6b1bb49324b47813a2d1a5b4c09d04a52d8e47192991abe04ba5aec5532aa112b62568b6916c612e45ae4e31a25627ca716c1bf02f63d143ca4e21a8a62ba2131c26304b209bc1368e34968f00ec06a4b4589d651f2566cb47169629045a29149159938360168ee29c17511c9298e05804645f26f8c5591b21117e25d83c308bd37260168eba9b5353fc5bd4da1814e079a6cec54b0b7936462d291971ed62282286c5a50a1936363ec8c1a9af718846bbd2df107135be00593509ad700f40b74d5b8c164a126acc52f0a5a0c726a5c70f14cd351633685669a830bac9ac4d3d84663b0a681c61927ae340a69dce9f1dc208a47454d399b5e08a46d84d3380d64d723cbc6310f2d34be26492951f9d045626481151f9d341e857818d229d34162cf95129a070634804863a832f0c6430f819699ff484c9d181ec99fb13243484cf582d606c2679c62127ad33c66758cf119d2394c006939699e333ac885887b0baa524465f4cad99d632b465f906d198932b66568ceb9da2443c16882d31cba4ddc7734ce99ca651546624ce781de3722670c5dd2089334e1a591bd06a1331674582d71cb932fe77382d91d1532c62c481cf209611e20cbc21d043e1b340cb4cad9956394c487d011001a243a655c0492902329e2ea8210994b3b4c653833b1d5d320e985819503da116c8608dfc984b01fc0d84bb38316320a596c5a719492b3e7bb82311e512b062d1925e85570aac7164a81a3da2b9253ec36516fd292e1af8b78943f055480188848f071f643f188030b2a0a549a98fc51fde1e0a50ec565265126de1b28b70916f553c45b48518bf221440894925924a0d941ab8a96924b29dc1ad8bee923319e43408eca907705cc41d82f2922f1694a5c4915a75a42dc83445c587321712487c2e528a9044e2fc8033078d0426084810b022636a2084cdb50212391a485cec71b72043470d48d180120f9a40cc5a708ed1fee2d18bde80a3412441580508f8b181c31b47278e4e130c5d94727897212fc4af45e98bd2386a324ca1f143a15042a38a208bff39a4a40888a8b97155499544ed8012480222bc00b23c10ea6310832286d7130c7e643159c4a0c8a149c6050c06431a140c00d011109d60c687c484d70a4c4ab426189e24e1a120c4cd088647d48b841f7864e06da05cc41f23a5014e13680530456089414580ad0b0213ac2b980b919e20a046588d4b272611e46a28459051249a205cc053045a02b42c0857311a233dc6c38d8303aa09d423c84571af9014e0298d5904c219ec6ad405380a602e4166826d03ee18640ea824127aa0bec18a8d3d060e0c3469d826b1a810c5617d82331b060c1c1868d771b2209ae19c83a906d50906120823304623312120ccb1046e351a0fbc0530172090468793d7043a075413581f7061a0c54178426b875209ac52c83251a7909ae1188cbb064a29620fbcd41046232fa029c2411a1e09ac05c81fd00a6232417592bf03ee32ea22bc45914b907de27684f1007e4eda029c23711920754136802f015a0b941758d731b0607dc09d87fd04ea33ac6be809300a6413c1db902c84eb16042758573246e1cec20e847684d71864130828b1b36186413086e881730b3405c85830ae6360467b40b989d62064678826b046608c46808cad0ffa4e4c6708cfd0126040c30082050ec61cac22b80b884c3098413a8cf1044a08c467993bf195909d61208d0f04c209d48ef828b015a0a22140c225121d09d613081d5050209d46738ce90462187c9eb8caa84eb09841208d0f051602b4166809302060a242e58d3304ea3562140c2610482343c32881fd044a243c2c1857305021be22e5c61f25a9098646882411a1e07f432885cb1b0633dc27784ed04da075451f820904c217b22e5c4ef09da184c30385ec88af340c22c8cfc850313bc276928c848308fc14580ad050a0902130c61f04b708b46a9424184b61fec120826108ae0a0416684eb0b9634f482381d505ca35ec52588490c9233ac91b873b0206136449745cb84b6025416684ef09e20b7414b929b208e)) (q (ReplayFast.packedGroup 6 0x42140e680e9275e34ca09fc35b17420b3439e813f13d134ce0c490a311ea008c699413f827e2e448528aea9faf13348fb4fd1a14a0cbc72e4d33a23600940b38ee692a7529c01248af832e4ee22b7c56f05e5208e15a90bf063251b46ac824b0c424f2a39fc6b1115d04fe1ad813e8e7b065c5ed45ad897243fa181c2b306410c0625f8d3285ff0044012413f8b5a151c273895302fe4854362837d10461cf439f90df0f9e0edc2fe9117216240141818301027e0bfa7e6cc1306be31b27d1c35b16e13d168ca8b829c0b0e9c1be93df15b536862ba92109b2b1b147e8480986ca2b623e9c35b136d1de61b289d68c23032c91f413f8c2204fa397c35b06ca2fc2382c18b00f206e2120c59f0481191e260854300ea18c41e1935d0e5e10322b7d0c905e10ace29e86211f4504fe34a85470b5a166427387d30d4a1b8c40487050ef2191c159813f0add360641d82f89adf0df4a33921499ff056c42b4c6586fa2762442c17f2139065e1b2819687b7169c1ed8472832f2dfc0cb888506b6319224ac18d064e0e6c67f849498cb27445d048858e1a22125aac6310819118e27a846292130d9c59e4885910a16645eb85410b7e1f7407d8b911fbe2baa442cfef22f2065e38681968b8b167c2669170832f065c4f48aeb261a2f5a0cbc3a709e622142e2819712120a8c0ca839b0d9a0fc414f8b55040e0af60768e04832f17141d382a30b8a221490982bd032e35bc9d180ed024a0d6c6358c65096648d26b7c885073606540f64d4d8d3a15aa2e2c885242606541cd86cd09e617144848b5527460c8c16e849496ab06541cd81ef0af2162c6c0819507361b3418e901d0df1242615e89248b8b221490982bd0b8922165aa82bda14a0e9c19982bc90471664442909711e50af61d382bd05460af41cc8197104604947708ee30d063b7a411d1e302f227a40aa882317ad0af685283a706660e649f14197874e0af4373890916aa0e6c9018613066a41640cb84951ade0b22484d0a5074e0af419789091a9a1f1630987c49a9b13cc0b98e5d198a10860aa89f4857b108415e83a71a9a2d541cd81950c760a8c81680ed264643526a6c613074e18ec151902d20de43542ba8ff2857b0af4210d21312122d5215ec4210ece40b430382bd0b8b2d540ca8da11f991256366839b1a990af6334859907323f748528221288205e429780d901de125412893ed0b8a4f8c15e927d051202b46ca8a2112520a6441b94789b2b055432587db1cb1108621086070ece18dc90986cb21ae2d561ad8c1d140a4dd463544218c762d54076842121aa15d4309906f1fe619547e64b55a05a484c5aa902d12120e9c1998d9496ab2d54816890927ee3f325aac3a7205a2d541998fd71e8a365682c8d9526ca176c8374fd79fae435a816c613257a1d9a801c6e70e153fbe1ad8ba09faf0e6429d91e29f9b510471c828322a53d161ad836716ad3c4674d8ec9045e36d26d0c67527563682238c46908e21632674c2831d5e0a125eac015030e49aa5e8c28329560a123cfc4f30f3d2b0e2ee8ac29793053c8a24b8d8b0a079a5bdc57903cd2b9e096847a93db0d6c1b289ec9587178c33849e586b6276a4b2c35b173d1e7e0ad8da88e630d6c56e40f1a4e603c4012459b8d8a12a20decbd3037a3cec5d5859b0aba27945bd8ac312ca2f44573923901b22f545c68ce929f2120c3cf8bc90e6241447f18bc097a31c342cd4ac38aba2b0c26a8b9d8b421722561cb7b0e1a43945e08bd517922b9c674929115852dee021896505324f245c649e58b362eac4f2870d2ac62f522cdc59b17a216549be8b8c8b37166c5d589e5973a4294573466b81d201a22cdcbab037a06fc5ce8bd10b2a1f643ee80fb1e8a063415a832721224d4a110c399262506f64f28bd304422eac0de859b0e1a1b040bf8bd506fa52fca608299105e2594a1888f51f99166e57381bf1fad08864f28bd317563fbc1108b8d25123d12110cbab037a1c345ea822115cd06f65e9866b037a166c9be8bd08cd727945e98bab1fde3cec0de8bd10cd61c4c5c6896506ca2dec25e94e90cbe3c441b9859b26660ae415a91231fe61a7435892d12462004493a8bc88cd72f440de8fef0cd62e3489d80d901da400c32f94e91f99400e3a287dd0f7e4c0c5e4466b9e762f440de84bd1fde19ac5d586ed0f053fbe5d58b9d86b62e725d5cf3b17553fb699c82829fc3059c6124fd98d7a4ada7e6cbd50cce2f2279dc7111e753e76059886089c350ec2704b67a1be2d9a7b9c5870b120d3a79dcbd10e1e2f4c79d8bc10b2648945ea4f5985363d3a683c32b0716341a7a7c391064a0ed2258c66709613cee3888f3a9e9707241da4b378c5e2cda79dc44f037b2f440de8a609e23152c7884f39a4863fe2288c6ff0fba367c2898511227d35be00a821e97f3165495848d989924442414c06b105106f60de88d90e1e16545ea922517a523661ad8baa837b29845ce81bd11b22fe46b74f23852251e278dc0cd288935be10a917915cd33a61be8b8c97f323640de8bf9175616e47a289d10e252fe65d58b8d1fbe03ec3ee87d917a50e261c491da91b32f040de88d906520e2c68388d917f21c3c5ea4bf98b2a2fe44b284c90b821f843ea8bd30a961af44494bf996f60ca41c583b505361bb42d38ceb057e2fe48b58d6f268e32fc89e8cb1274d) (q (ReplayFast.packedGroup 6 0x42aca18856d0ad219dc2319134890304fc2a286bd06fa35bc90a89f50e4a20bc4108d8888af51bc951434d82aa09ae84c851d269501760de800f86ca017400784f91f45023e386896a80bb04fc047956300b90796333868f0ffe1efc858932e83c31c34576408f801e13e423a405d801e13e440486ed001e13e42aa859d09d616c42538189039a4294841908522f24fc42c6902106e6036442481e5014a10ec251805d28d2113475d87e508ce14f4450869d0d524d1435c813f0ace0a2c1d594db0f32143c2a787bf09020d94600405d89d6176c2f385e30da214f4031805d2a8d003e1a6845706b6023c1358add04d604fc2ce8555001e54440a7834d08ae166c1ad922309d616c40f083d3170606548c288a722ba44da0f0c34d08ae1bec09f8553001e54440b686b3244618f448a85d903c245f481083730ea60a2c7a041e184d604fc1a6845706b61af40f0463d84d604fc1a6845706b61af4a9781e08b371af42a994bf06fa1d5c960882f0e4a1c0c410867f284913b61ad8c5a88af1c341358722869b2794135c00f0d6616747f9400f86ca0d341b2800f24461de47d1813f0b3a3fd41e9855509d616c40e686ed04d6255c14c94bf12124ebc5b78195072a21a48c292bb06a1003e0078365069b1de423a808f15b1003e09f83650ef2003c22b84750d7a0d6c1a6875b21fa25bc3ea88f5090a2faa23ac36504d5115e09f826b0d7a115c47a90a516f22dd45bb855116dd115e5ba813f065f1d6c4ab426b8e1a2e020f0c95b0eb62e5a0ddc48513c5003e91185550b3a13ac2d881bb09ae0f4c59d8b4f079a473c22b84ed001e1aa42399321004a11140a181e083770cbc38681bb244604fc3bc836504d6166c5c0835b011e2bc431e888d0dda22bc23a848515e9166e4a3808f12f111ae38689ea865f1c3409f859d037654bc48f84eb06ca25c44bc862d06b622bc4b78485039a1bb45ef897283771f940dd41e18bda0fd496f842e837715540dd90510e1a04fc0f0836504d620d43ad86bd15f509ae579808f180d06ee135813f0e1a0cbc0dd859a869b0d6c5f4432f93da09ac0ddc19501fe488c2aa859d09d616c40e686ed22760e5443493ed27120d340dd426b8aaa0e9c197826b0e1a41440f0846b204204fc002869d06ca2bbca0c912d029e0754696846f1c2d07861b289c313e207844fb426b827e1c3413589ed0b371cbc35e835b06ca1d6c5f4446b8e5e0d6c1b28beb09062f72135c3a7065e488c2aa859d09d616c40e686ed27da111c3bc8909000a1aa4357826b275e166c234932108d6468428392df10f638f413d900e84d7385c09f85530e1a03fc002869d18ea4a0c41083650f4609ac1d5837d16dd31d609f836503aa506495c8be4981b38ec9924c098b4e11e25e9c32b1fc12eee1718caa8227116408948f38b3223ca54fcf3b153d1b0e2ac86c296f7011c7424aa98fb204fa53ec4f32a6927d60bf94c087770ba41dd4925a666429a2a3c55f289514d62a39474891314d424441e58b6607922e6c2570b99231e0fd8eb0918701aca19478782ae502a1bbd2b306ee041c79f46f1a0b610da356c09f07a9172e37886ac811f04fc2a981bf23d20dfc34e93d9011d0ea6a7e8ad8837716742aa85b109d64cb42e588550f0e073c0c881bb0d9e0ea20fbc18d03ed1026316854f081122be3ea92c91f761b5231ac2930c6920360b18c8888eb136c2ce84eb08863b4c97981cf054a11d4824413f827e2f4c1ad8365174255645bf47c78b661b3c63a43d78bda1abc1eb8db2869b3aec22286af06990c761af8c14862b0c5418e47b983123f523d5d13703791d5681b8ba08de70a644b541bb8de606ec2f64753a75a135426e84db122a468c2e885d31a891cf60028b768e5b195c8d285752196433a370c0ad1e1d1b0e0b488428d4b0d2c97d83508d274124326462b86b6256a2fed0790c99166e3798fa08aa30df490744618936008a210c35f17c9090629481e6832f2dec2e4413f94fa3fbc09f8421064e0ad42cd88af032e1cf4484873f0dda15441bf81bf09e607841208bcd08c202cc260901f0c8e03645dd8ff70ece2352230c73d032e04fc457859b121210840f084f3178a090619382b50e7e07641208bcc88432e442cd81970e7a0dfc0df86c51b2a479c0c2872d0e921ee47f4809b0dc21b8c2b4865f06fe22bc2cc84f303c2198c5e688c3118e10845e280b309823f8c554845d08c2037406d81512205166e2cd8fee8483001422184cd0842090440c92811ff223b4850459b95d622bc0cb8551027e157407f85b1074e06243159085039a168437685c9054634442c681e5014a03dc02b8ee703720b7c1768e3d000a23722a8c0ff26a9108600287ed0d62090209fc2cd027e27a439e837f037e065c2cc81550e9e05ec97b8aa90ea61d543a5900521be026c47985510bfa0f1c3d5880d0d4a1a4c3619486832f25a40cb873d115e1664210855d21ca166c1b28c090b423fd42e48c05094613541e18c0d2232199c3dc87c703aa3ff22cdc8af21ca1cf41b2892518122be447a90a5210a18ac6068be301b20dcc2cd4421832e1cf427983a702e610841b2892513ea3f449338af88843056c210419792d222bc39e8197205a15742d08ff50b9218ec26a867317763bfc5e6502da05a27a4933873ca05b22bc1ad813f17421bb45758d33887e) (ReplayFast.packedGroup 6 0x5fe14a834d00ba04fc0078b8f0d8205fcaaa88fd03790a5602e8199001e04fc1b28b7d16de2dc417e930f1b521a74aab405d869a017414a835b0dce2aa43f087d5027e53743c1869d097a45045cc405d80ba115c14c8327031a003c1d391210e250a6614a8aa90fba03ec14c8fdf0fc21f5409f835b17061bb4a6e95630d3a2e4c1b3847485330d6c14c8add052a04fc2ca922508ae0a6402e84ed052a04fc2ca829915da4df4377829515521f843ea8299027e53743c1869d097a001458044ed93a22bb222bc7d306ca115c276829515521f8c40187e10faa04fcab18b8129d2197c7e294dd097a1a7439e44ed86ca0a5455487dd01f6115c7ef8b6e88af0d9414c8ad886cf12f43c14295874e0a5437d800f0e250a561b3835b00ba003c14a837d13a22e7a14ac45706ca01740078b7d09f2003c09f94b7037e06f42a2829522c9134634986708953003c5744457801e2ba414cc29908ad120e1b289571e122aa2240c02301da239a15bc161056e46b2231c62f0169034e06985a323a9115e02e84570902120c1ad8463092a26da253c6750df20b94141446388c62e0a241c723090301748bc834c88eb00145c44463941204fa1cac39508c511ae96f8293852618da1cac1cd072a41fc1be445788ae118e007896488af0174007917917b10df61b2800f16f90d9e0078bd8869b003c9dc4341a3e22df2197c9df0573155c996405d80ba0a6600786fb277106ee3338f3080bb27944f586ef027e003c02e91eb13ce247c264878280bb27041d3839900ba4a240ca913b0d9a3f6ca74405d827e01742ca808fa6fa276202ec9e7001f0e9c02e813f0086003c09f956300b9003e3868723011e0cbc484847505720ad43868299027e003c0de854500ba06fc2d881bb13d60634193873f104618bc1b98750865f1c3402e829927922e4a0ddc05d1c5a1d3c059869d000a2f1a02ec05d03761cc41a6855d027e01740dd85a1065e3fd487285c909aa2b845408ae2865f24241b3834d068210fc02e813f0dda003c0de859903760e9c4a2829900222b84444832f15c60df456d832705463b02197c5a109ae0cba1b3c341069a01740dd813f0d7a16c487e836710422cf43d1894529f20dcc702818d056a0c9c15c873f10450d3602e81bb0e6201740dd89c10b42003c0de94e104d50d0602e81bb10110cbe2a291410d3a4a0c40b900509ee0f04239847b088e033459541bb8df61684007813f037615742e481bd065e0d047fa88f511ca43941a6835b09463154a798c52869b1514316834d0dca0de4146434da1ca23d435e90fd0faa12144748c5d165216ac0a78ee686830cbc315835b065e06ec2d0813f068215742e484a3172e500c3f28b9b29e62e621a0c29906b60cbc00781bb037a16842ae85c9094604fc0f28b9b20a2191c5cc432f801e06ec0de85a10aba04fc35e8365074e420c852908506e603641978ff511ea439423187b9029e2ddc2d584a918010cbe1a0832f0376421406c908306e616842ae85c90946257ca0191432812258a1a0c1bb21060dcc09f800f037a15141d3862d082a4062197c1bb21060dcc00781bd027e151414c813f0d7a168425341bb837616841ad832f1fea0d345cb432f869a003c0de813f065e09ac34e835b02aa06ec37d85a10b622e5c4ad855b09022e0c0ca845709a20d0437c44579736199c25b8456869b003c0de832f04d61a742d08ff2865f06ec2d0832f1fea277a197c9e52a0e1bb40dd813f001e06f42a2836513be275c48f928913b2319424185692032278c34e8627000a23520ddc32f11ea04fc00781bd03760d6c1a6862d233e12145cd434d801e06f409f81bb04d61a740aa832f11ea18b42d5919f090a00145df41bb865e23d409f86bd21fa1f540dd432f801e06f409f86bd0b420cbc0aa835b04d61a741a6846b0c5a43f42d5919f102e262424290052282262c47985871fad11ae1a6832f001e06f409f826b0d3a055400285ab12c10d3609f832f0d7a1d6a0f2c62d03c90cbe4f2832f2512003c0de813f0a8a541c632862d20310cbe3bc813f0d7a0d94197405d8b420d94007813f00ba06f42a2834d0aba3fd487285c90e1a128c26a8bc708d62bec58f8b270c5a0f0c1f587b3080e053c8099093103a2dac584446b8e1a16847fa836508d6301c23184ec88d7003c2d090e5027e0d940de870d178e23942ae85c90c5a2e04231835b09aa128c4778c6716520fac63e8ee688c71bb4699434d8e1a2bb41ad870d00ba23d42d08ff5001e06f409f834d08c6281c62d8c670c5a1ef42578c6309b65322231d28900ba23d42d08ff5001e06f42318bc713d62a244428bbc88c7003c0de89eb1e3e09aa1a6c365001e0e9c5f8817310ae3f4202ec70d00ba1c8a1a0c5830b0e1bac8c2866f24a909ae2cc834d027d017602e870d0de5078682c934480bb0d9409f81e10e1a01748528afb12120c9c15a818d0aba16c41d3873f054618bc6b083411eed01760f0870d00ba16642d0813f04d64a2423189ca84d71c3402e85990dda16841b2813f13ee215ca17826a83c311ac287837321060782287c70d0a1d15a636094da8a1f01745c9813f0a8a168436084a7a9c2536a235c05d0b32168409f846b08c70554a70826a83e707cc3b543abaa5604da1bec0b306fa166409f85450d7a536c80c83ab0f321e6c858874b0f76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23a0acc14f101e30c208cd37d183d04561d98ec880df1d143f090df0b2a01bc08a811912d61e145ed4119a45216544b48b25032a072414b80711a5e03640f7858b226e456c6a68f3a822b16547ac815880df07243a287e121be16dc4e6806f16862bbc5d19289039a1bb45c98351242a4a2c5a28f3a80df07243a287e90e661f8486f87df0e961f74858854d0b6e07640078b23164e2ca458a81cd0dda0d449458b451e7648540aa8b3512b2228c44f80b1052213243ca8115023215b40e081c302fa01bc1c44b158e8a1f8486f854d0b2a2c545c1928f120648545cb814f101e3cea594ccc722492c9e2ca8969164b44bc5c84b238b2a4a249128ba106c22d024e6c595164a05660ac8b9326fa2f6a0acc7450fba16545918cc702b24df45d041598392056498980d913992c963a287dd0b2a4a249c5925301b227345d189df86c22d0a4e6c1bb244a2f3237ec4a3097a04d40658a1a811f27a404786fd139a2cac59246fd85222c9c48f408f93d627a42ca8b29011e27a435e8b2b123e2fe43ee90b103924a240ca89db0dca4fa437e89e30cbe2fe43f487330fc21f54264854b13be18bc06c86d303de2f7634e915a965716547ac808e965327a42ca89cd06c2276c944808e964f27ac35e854b0b2a18bc59389d916d6205496790b10966452c4f1815913b52c9e944836113b52c9614b891e964748945c84b1592b62c044ac49df9f3a045c4f087ed1ab915ae2b58f3a8a3b157c4ef43dd87ba1432203c62d0a821654936938d0a3a101c27a908c96272c4c2618c46962712cc25e8c4b21f23122580d1c522952bd61c1838516092bce0c48e7895e307ec41c4a37a296477451b4a89804603dc0308a8895df0d845334aa9962a003c51c4a89a88e3edc1904a81a4a6297a52ec391064e2f4c7054a37960e45245434a1f95aa45245274a1d9ce63e0c27a8f9493eb13d476249f183fa4a94409476f8ede20824d8cb4f136114162828f3a93db1b048f849e58ba24bba4efc327031a059c04181b693a3328450d8b23241631824aec00f12b9270e33385530d7a1e1c3518a1c936f003c52b498b801e294a4c3cb13001e28da4b9c987001e24da4b8c54f227125be2ae92568d1b199c346496595922a5c1c28a3a87530ea45d849639b6a3b2411a8e8692c31b944afc38325c9251e92e8b6a922b153c4434751801e1d42484c00f14b923f60078a6486ff0dfc5144879955a01dc4dd47d3801e296a3cfc4bd13291cfe0bd854d2391105e1888416877f0efc43c43a39b521e7c0ab89a8873f07f421c83a30fa60e7a230cc8f0e7d0efe00788fe831f063c59243bd877a0efc23042c3801a0b0a47ac05b03520ca40d7932691df181c81848e98ba2174c6b1821e91cb027413e92a891ab1004272476b8c261daa45bc95d001e24c2457c0591b9518e601f9454824700fc31c842b09c602240919132911340f43599236910b083410585d325891c862bb872090df15dc902486d8af2492242bcbad001e298a327c6130ce619bc454864f23b237fa424c443273d20d610e821b0ba2002470048098436087400992f0896b2efc4b084b517851f6e009800b01151f4e12491a08f7b46840f747b9807e32e239ec73d145102fe022804d08f102ee05d8001017d021e02d803b0252021a3d9c40107c51ea607f80f28f37025413380bc8f3319443c1c27b253d048e02b81228c7310ac31c4779883a36b220bc3130a79021e0438089082e10a472b44558066044422a87a9017d048e09180888c73184c31c40b79bba02da3b5c48f19a91d6e01d94648b2f165c551475394b21d4652b837914cd1d3e329934e8e7f324464a84bb193518f631e8bd88e7b24c40708a5e8e6341e42c6472f8e22298a391c65520811c0e7048e1909ea388a379c2571fe61be47cf8e388d5b05bc91e8fa88d2704ac810463d8cce2f2a315d3f9041601240d845ab87220ed22ced3a10565166e2ac91971ed636ca2b4c0d31c4d15160a393468a1f22dc82a44f7a936430410f44ed86520a6c24144b1870e328a254c4eb0d59120e1c583b488af05a4824440b890a18b4a6a43a98cce2ea21cac1c929950df61c694ca86cf0d7c4c741e58c5a153c26386bd096212141f581e50f6a041c20543658d7a18b48ff848486b7056c351862d0db10d3659d808884d7003c5b9417f801e2eba09fc9d706be276a039c00f13b901760a7880f163d003e0078aa90fc2437c09f807300ba09ac1ad930d10da06f40a785a5101e0d340bf8a0b172d09ae1a6817f06ce1cc20bfc17f00e6003c22b915b0e31003e02e836502f606fc039800f074e04fc021837d297a52b43738967226e06f41358a1f0d3a00145e1437d86ca04fc1d3800f00ba010c0bd81bf0fb6422a1b2c367095101ce1d38367027e0d94039804315b101ce1b2837d15521f8486f87dd01f605fc1ca86cd00ba04fc1d481bf06b605ec98690cd10da2dc483e81bd06e6053c0088957113201cc27585a524f22dd4437804f16f220aca2643a986ca0d9c56c4395827e0e9c1b38395008620221cac36506fa0d9c1d4848286cf0d34276813f072a1b9c02e913706cd0e561ca817e89db05fc1a683a7242601740cc87d3032a0e6c36684759fb644ea0bfc35b02fd115e02e82958d3a1acc2b581bc82ff017409f8295069a05fcaaa8367a54e06f214cc3332ab9) (ReplayFast.packedGroup 6 0x254a1ddc2ab00e606240f6813d035a231c02b863b011200fc69d4367a0b24d142a342ab85560ecc1558073027a0b2c0d68189037240240d885590c760d9c1d8930b118e05d49b880491d250d9e317899a855707247a58073027a0b2c0d691550b0a15e40c482ab118e06249fa863b0fae0eec0d985591e7613a44ab89ed06cd13a64c1846312d90bd68aa85850af2062417a863b0557157c15581b285eb455446387690fad02be0048015015d06b6039813d035a0e5417a81ad00e60b2c09e85b90392076c31d829b0902137e0c49155261607b446385790b1203a407687d703f240f4a0d813908f2137a0d6c073027a13a417a84e907660724274807303120b2c09e85b722aa4c2c46385790b0a1da43d581ad0fae18ec82c92df05261b449a392e102711eae03990c3141d1da62c5857926b21be2274c07303123d2c2748121076207b2274c2cb00e613a40d8814f031206e42ac8f3b17021da45ed44e980e606240dc85591e760b2c0d8814f039207b406c80ed1f022de43b48bcc85970b2c039813d03120cac6278f3b12d64fd42a0895b12b225844b442cb80e60cac5e984810312313c79d813d0b2a0b2c27481f9190517ae33b8f8889d30cac91d863b00f2086c24084e9076220e2165c32b0312313c79d832b0362058491d8bd309020624851863b059607e4177802522b62c82165c32b0362058424093f509d20ec43eb854127c2087409b85dd09460b2c2de90070add13a6195923b17a615040c4915503da0ed48be85790b1203b4092811d03fe11dc2b78c8f237d116e3eb92df28ba18da1f6c5b727c22e3403242aba6160e340f685b7118e1f5c31d905925be0a4c36890e905550e369bb903d00924d3217ac1c9048f01fc24081890b6e45540f6917d0b0a03b42f085eb0da2091a15cc83d06be210209ec073027a0e449fa83292616116c0c490c11bfa07b209ec5b900e604f415c813f83120e4484081ed2172059c09f42b9827a42e40c48391210207b49858329288e2a2400880f0827f162419481b5249606c4292855f064250fc02b93bf151202249ca8041165904f61c8832914ba30fa039c00f027a04fc0398745057215343e542b9827a429409f800f21b101ce09e8072827f1eac09ec70f027e1d143f090df0a9a13a4957815307da0e340e686ed069e210c17a813d11be169495190df0faa260c8d892c90c5a1a7415c897e91bf1d143f090df0a9a4abc79d8ff1172113a609f87450fc21f5409e88df16fe18bc27448df908604f45b74843a14a0fb617a813f07da16541af8843118b1d143f090df02a64a8a421c98f244a26423fdc5a507ba013c42185ed0c76390223ac36116e10fb61f6813f027a11d228dc785182911d62ca87450fc2437c3c28b7e87df01c414b8d2e87db0bd409e8956865f0d7c4bc42fd89d61fea09fc70f027e0e340e6813d0dda0d3c1f682fd13ee280451289ed0a964b343ec8f3b0fc216943ea91730d3a4cb42ab90fb142d0bf617e83ed027e0e340e686ed069e04f49738bf90fbe1f8480287d513d2275c6f78f3b0b4a152c4ec917321f61a7419743ed93d60bf409f81cd227603644f483ed0fb21f7c8028def1e76169437684eb0b2a0fbc5ef89e1052e3e7217ec91f05eb237c46282f5001e11d4478815306be4aac17e81791fba305a23ac8c5027a0bd4373819507361b34901847505ea1b9c901865f0d9a065446f88c5001e23c40a9874506be1f743ef87e118a21efc80287d521be4aac61391b10a36313434e84eb0b4a2c4c5058c47169e155c8748c4921da312a478c8c500e5237e09e826b118b1c3c17a47eb9656308a3e5c7e121be1f2a3d5c13d04d50fb609e89d685eb1eac1f687450fc2437c2a682f5027a003c5b987cba55e2e123d5d0a5027a0bd4220c00f21b90fb600789dd05eb1eac09e844105ea23143a287e121be15341f6835f255e2e0a3d5c13d088204fc17ac1cd071a4c2466987cb05ea0cc4a65445d898618b49674441827a42949c5925301b2110446287450fba06ec5258b9a88834e2c06c92530b2a27ac1f7c9e313d212cc0dd854b11bd0fb65b78cc716e104fe09e813e85eb4b1c669413d827a2c8caac81bd26ea04f459186ed25122bbc3d58155164904f6577800f027a2e5214cc33305e904f61f686e716461d143f090df07de2bbc2208b27037a1acc8a0813d1206053c14c413d87da2bbc1f78b23164e06f435986e722820ccc09e8b2488830fb43738b2307de2bbc22086b32282003c6158333295e5572220c00f18564dd40de43ed87de2bbc22087450fc2437c3ea800f07da30b464694cf242a240c63c86450379110657783ef0b2a003c50889fb0fd6284a1f7cb2316520a541cd819522b607a21f6c00f198e2e121e1c595248a0f0c25c88f107da0fbc0a8845d0d3e1a842204b2ba48a3082594caef04292c9e0aa82fd164b003c1aa8c2a96472bbc03944aba05212aa25fc4bf26b92c563f090df0f0927e64fc937d14092bbe387806e874713cc1d145438a8640d20c9c3bd03252736007951e87bb1abc1ee49879e76261a3adc11b0eb5214e27c8df0815f02bc0b7472d8ba61cb2428c2cd19e1203e2bc8cb087770ebc1dd4647852e191a2fec4f117a915b66818d748ad7099c429438984c217f20e1c45910a107061668cac82331a74359856a811f0464637406f80de)) (q (ReplayFast.packedGroup 6 0x2baa0efcbdb02fb4ff45c84119892a2824049811902fa3cec0ef8958892b04644b441df83be15042ca909b0929077e0ef8fd30fc2437c28e870f1309147690a891e83bf15042ca81dd200a3cb20bec11901263cec2a0859502fa3f4c9fe87df200a077c4ac849586560ad41c590af21c642f4956818d1ab215bc31093d71fe60bbc0fb41df9fa61f7c802854127fa16544b481dd254e24820eec2b507160c9487181dd217d046608c8093055a16549be81df08a31c3c5c942ad8e1e2f6a0efc38b064a438c85f8f3b0a823f4c3ef90050b2a0ad40eed4070add046604983371e7604642288495087e3f4c3ee854127fa00445c885950fbe4014195840717a61f8c40187e10f6a42c43df862f03ba0a2c14d8b3503be44147b6814f004a1cd469a82770d1a2e2a0efcb910c5e2e1c31d84c3265e143c77a8b8b099e2e220eecfd30fba15049fe8b910d7a1f843ea862f0da61a8434f869d1146227c2ca87df200a0cac2038bd301f606fc16683b506e6425438081dd03be1b8c32f86630cce05e40c080d90b9e2e2c88f871d181a18ec1568a7d1d2e0b8c76b449582323cec2a093fd17224a9c4ec44518126046479d80730b2a114421f8adb17a62bac19586c50df615045b5862f102e11749679005094612cc25e840705562b945718f3915c1114679d8093023201cc4e093750785046679d854107160c946838fd30fc21f54873869d02324a0c4f4440783fe07e42b743c380e62b6a15ed3770c7206c2049c70f012505060398ad88127024c5d1809324522e82049cf3b012605048a488b08283050403983bb057a2bec4a7815b13da46bc58484c304ea2c7a15ec3bb02820af4039894500e609d49758a37105a40146f78ad8857b0eec039859515c241c43518ad882830af48a4835f19fe27dc1aa8c148127024c0a083c3229225aa1e1cf3b1fa61f7407d92270fc21ed43ef900522920cac0e283c3188a0d845a9829b03b60ed461883730c5a130c28781df24da4bb461b80d910510f0e79d83c31fa61f843da87dd01f6452419581c50a82114414d83b506e6077c93680d9092a18b4261840725da1b8439a449584ea2ef2228d14913bd0f0e8a48bda828305040398aec8283024c79d814102fb01cc4a2414186561504039817d074a532c0a043bb80e62baa0bec6e5065601cc2ca827502820a6c1da837315d61af498c9383096612f458c86d7162d050603983611595024e1dd914912d60eec79d83c31fa61f8486f87df200a1d2c3ee80fb229207142a084e70b2a16a40aa90cd02f647343ca88f302320cf419c814106c205f40198093076e0f043d88451252e1ca400389130c2222521e2c3c50d422fea1e1d14913d50eee79d807307762cc495389ca877701cc2ca922515d50d9e1af8afa857b01cc1af8ad8842b1324791407380e608548bc80ee856f056c92242ab8bbe17943378e3a83df01d45aa40ef801e045c0778b9482ff0f0c2a140ef801e045c1b3807301de053c0bf84f9037a0aac24a8401022e07bc2a581c5001e0d845fc84c9215a1fbc40291c10fc61a7405683c1100648fc99f862f077507be15582bc81df05fc15581170b2a003c07781ef0c5e2fe43f087d50a96045c007953b0db507be9be897c81df05fc317800f00e6045c0bf849505560adc28e83271766321c07787d90fc6200c19b85b903de1c4a253c297097d0af608b895c81df128c26484b3057a51644cb802501de3fe21ddc3bb0f6d0af6264879e855701cc24a8117001e430c91d816702c20c9c0c482ab00460214851855f07da22ac15e449580e6003c2ca811702fe129c0a7816b037a18bc24a85470d3a483436c90050d821f7c2dd8c208a8f16e431787130dce450463892cf0d821faa24ac073022e16e424a8712894f16540bf854b001e045c2a389930b7a1f843ea821500e616e431d862f09f21b9c0de866b2282139473d8fc109ea07547dc924d1c8507be0c4839b0d9a484c193908706424e8c0f785790396197c373868f0516129c9884547842a05fc2a5811700e606242ca800f0c7618bc27c81bd0a8e16f43f08ef50faa29f4335c69d0da9151e25188f901da07b40f3870909d3162424e4215822e08520bfc11702fd116e03a926087771a4431f81c286cf0d7c5b942cb9fda0a2215ec02520b619aa15cc5bb098618c4aaf42ab81da531208bc70f022d04f60c481ed17a60af208bc1c9022e0ecc039811706560ae49858189210207b402b83670b6e45542c288f5027a06bca5381ab055603fc0f6805721024c2c61e8951007627c414142b98392045c1d982ab022e0ae4039813d22aa161407f81890b6e0b2c17a82971e210bd631d855f289d0b2e8aa858506564fd40c485b70fae18ec17a855f08b50ae609e88c6822f072409e8073031216dc8aa930b03da42042c281170572015c16588c71a760d9e01f940085970d9c31d42b9822e01cc0c4930b027a06e40d890090ab218ec0ba8049118e34ea08bc073031207b406c82ab189e0ed479d828b1fa61fa439982b900d6132408b42b980e606246278f3b22aa06c40a78bdd0fdd0aae03993f5027a0b2c0d682b9031216dc15583bb035e529c0e481ab031216dc8aa930b03da42042c28057004a23d401d803f076630f21ddcf4b07620aac03993f5027a0b2c0d682b9031216dc98581ed2102015c1dd80830abe) (ReplayFast.packedGroup 6 0x3ca370c21d0436177436ec015058d1b464e58b09225e253a2a3c9bd0a8e250a361c06b0eb604a41e186c306321bf2361c4c316391afe01e86ac8d6b020403d882b004a0afc191466b8a9212f46494663897a2ada330c65b17ad007e00f866088a31564228445b845a36c2228c45b08a11986009800b00360eea1a6c6c3069a1f5ca2a8450869b1b0c2ac84eb035633ec1a6465b81262992323ce8f0463258c11982311b7518a654289b928e624fa2f2ca6316ca2df22e5d08f14a516fe25984c9127916f62c893528adf054c1aa454780e20c6229bc9c726b6269228fc55708bd142e34e8758897f4b2ca3542e78b2a1f6417385c088bf4cb4821932a88b740f49bb94550a0e00349cb912288a3156481e8db30a16448c0b48ca71f9510ee7f38db3207a0a0a00cc01911cd101e163888a878b18bc3188c0487873bd4751822d1d8d0eee9998cd087730ef4a0d4371944a4df450043198a9a05ec3a3931c86034a2c81184a085cf12f450d416d8a9a05ec8b7931c82cb0ad418c8bb7217e092c12482b50b960b9c17882f302da059435a88d685cf42fc12490bd2666081c104882b10450a56039821586be2be20f7c59513f107762d18a0a82ff155c59d83cd169e13640a7817e833b053c1aa417f833a0b9c035853682a345245d041418e1e2bb208cc5bf0fba046437f91e7183904665878b01160d02ce37f8ba0816330548a48bee81271c3c79d85410b2a16fc3ef9005016207746f78b8101263cec2a085950b7e1f7c3a580b103ba05040df809b200a37bc3ee85470232054437687e90e661f843da87bb0f7e03ec35e889d112e275c44d8b79031a0ca40f78b77016642b40bf814f16ea0dc480541ef8a8216542df87df200a37bc3f087d522821a7484686d317f62dd431383c10abe40920a0c5410b2a16fc3ef90051bde05020eecf3b012602c40a886ed0a820eec0df8b7f02b61fbc856869d22822f120a8c5410b2a16fc3ef900500e61d546f780e18bca2b62058c0b11e7615042ca85bf052a07bc38787df200a07743f087d5066e077c0708b6b1726024c2648f3b0a8216542df87df0fc6200c3f087d5200a0b3400786bd1146227c5c483c506da1e443db862f0cc61984a4686d281c33cec2a08595012607bc38785bf0fbe40140ee82950fba077c0df80fb01c246540c286c1239249e400280d9179e1a747fc908d1779038679d85410b2a07bc38785bf0fbe40140ee829503be1f843ea80050d3a4a0c22840b181263cec2a085950b7e1f7c14a81ef0e1e40140ee854101621cd40a88595042a036c06e80e101b216fc26481bf0fbe1d2c04d87e310061eec3f084e70b52077c18083b9232a061436088cb119e2f1c28f871710ea196c22f85bc87731b745c443018b7e1f843ea86ed0b52169c1809195030a1b0446588cf0a3e240438b86290c5a0ee2180c5a717262e2c1808ff9170d0a5603981ef1e7615042ca85bf0fbe40140ee82948603538483842958fc21f545758b6b078507be0498f3b0a8216542df87df200a10ec0df81ef0fde1cd40d190ad0d3a02b41e08295015a48fc5cc4295a2921c3c91f8bc683df3cec049843b03de1c3c14a832b174615042ca85bf0fba1efc07d86fb113a12545d08b9b031a13240a785410b2a16fc3f188030fd21ccc3f087b50faa0a5c3db84070cbe2e5c3f6900b06022e62203c541098a44a4319845a83df10ec14a80931e7615042ca85bf0fba03ec91387df0e960d848a481bf01361c3c0f7437180d6129a0f7c14f1e7615042ca80930b7e1f8c40187e90e661f843da87d50fbe40141958b93031a07bc5e382970c8e12fca3d8bbc83df2d0c5ed85410656101c22788cb0992150414b87b70c5e33f431f81ef17f644a436985f90d7e1aec3e841ef831a0dc4008814f0d3a13d417c914103de08242c1915d1a622ef221dc07315ba1c3c1dd80730ade10ec576417f8c5a05fa21dc093038a3cec2a085950b7e1f7485880ff09ce01cc2dc85a90dca4fa457187b123ca2b94059843b0cbe50ec06c829710c115be38783bb0126071479d85410b2a139c0398aed099216fc3f487330fc21ed43ee90b10b521b949f487b123ca2b9421d865f0fda15bc570429581263cec2a085950e1e16fc3ee87df0fc203ec3a5900521be19ac0aa8295023223cc1e080730b2a1b440e281d7215a02b491f878513a11b664e78ad68da31e14587466b8e1e19aa346c9d30fe22752335c07305822702140c015050117965b891491701173e16988728b7b18a41dc456f80ea466a24acf4517450b064f5914913b504663f090df0fbe1d2c3ee80fb037e05540bd91cd27ce1e52049cf3b012604640bb89688233024c08c8956812712540498f3b0a821654160856f02b605dc3f783690d3a4c3438786ed0b7a173c8ca8b6d2282076c65082b71931173e5a8914103b630d415b8c2e8b7b27fc8ca8a248adf15bc08c82c11e763f4c3f087d50a822dac5b742c19e76125404982c102ee0da498689e909da2d02160c0931e76125408c85410b7a13b413a83290c560b0439a863b16fe18bc749827116650b061c5832904ea063479d814f036230940da924b287e51b419082c127ae17441f286b703aa1c0a2dec11913ae12549868f3a8adf04645bf4051818e0304028941a8a8f2e0428ed3fd16dd125608c81411e76056c03987ef0d46))) (q (q (ReplayFast.packedGroup 6 0x52246da402794ae0e0c533401f8e2202d438780270d3a03440b790a5064a08c40f086af0d5216941c5829b0dda055417682e717a2092c999869d0512031c356801f13ce2ba40bd80fd00d604a415585ed00a2086403d883f1d6614fc0d08725104249ec64f84bb192d0b9e0aa859517a2092c999869d0512031c356801f05ce15343a280fd0fc201ac3ea90df06320c8c0d0815323f62be2173c59501fa0b9c09487e105561f542f68051043201eca6e86c285db0bb40aad4ab253200fc0aa812f027218eca2b856685db2f4412593330d3a0a2406386ad003e298c4d480fd00d604a415585ed00a21b3c10c83fd00f6189441f865f0cc647f43a083191461007e00f93330c764f6c837861727a61b241e8882b196a41320f0cf3b03c2298c1d187ee83c3024c0f0834c85c3416442f4231804e05bc85280b505361b5c0658b63051107868958ae882df034419880b505c21acc17582ed004e0a6c376870f075e1c441a781cd05fa4f546ba80fd92c608c46d782371d2503461d780270e220ca419593f5016a1a7414d86ed0e1e007c068845129564a6401f8f3b001204bc09c86fd01fa128c2678a6525f2298c54992d081a302d4013829b0dee0ca4999871103b60cac34e870f0512032c068821d0eea086c9f0900d0dc2177c00a81e10755034631d832906561f5c7258f3b0dfa2994531862f01a102d61d780b481f3126c24e83f920f502d607c80b5060e078a0aac081025e04e42698d5e816b555c07c8329064a009c852829b0e221c3c79d817302de024c1a681551caa39641168bd7016a2df21a6c9f308c628820b7c6490dda45045318a93074e0d340b781390946299494987df200a309c529416f94c601ac98e87df0fc240143ea816f063228ea1e8c3d10046134c15543d180f6020400f933310561ad41dd9049061605321a6c6ed2282298c549864902e6007c99980c7069a0f54473813707a20144415941687ab1bb48a083a72666036408f82ab00a203ac1ea8abd1f022b221eac6ed22b60d4413e8dc107aa1af453343d58db61e1c40a8a79037629ca1e8c0c711ce01444159410874f26ac4dd89bd13661a8ca13434d94c605cc3ad834d11ce01ec028434d8c76192454989a9263a1f7c3f090050faa1b0c0b7c62f184e1b6c35e8a7881f3009c14d93330dda1c3c0b78e3701f207349898481069e03a416e941b051103e6376816f226e03e2191c5951cc903e6376816f004e0a6c38891410e1e078c1958f3b05ba0b7c17e821d27aa35d410d85d101f10bf63248f3b05fa024c61e80ad13ce38b457442fd94ca4be437d889282df009c38886ed22821c3c19881db2aae05ba0f0cf7327b905be79d86fd14ca294c31792f90d461794068ca931d1246ca013c3b30e22009a027c2e920ed009e1d7804f004e0b84359869d064a0cac376870f069e073479d866101a2024c4f38155097e2ba2013c3af0dda013c89b8f3b009e1bb48a082cd066e095c1d38ff322460b7c16e82890596011c0138e8f0cc20db43c7875f040a1a843008ef281f3234432340d1926226a43148a2d2301013e1d9804e80bf39541168e60809f03445e8824b0e1e017c85280190e220ca437b869d0dda0e2c00f933301f20784a14816f0d5e1aa42f686cf009e0c441838f3d27a6188c7b9834f09c212842bf904d08c23be477a82818cfe3b1a027c28129564ddc01f8377009e18ec27283c30e4e259a140c2891486155c1ea416f9e760a04049843b17862f5c56989e681f303445e8824b0e1e017c85280190dee1c441c5933306521bb407c86af0d5217b40b7830723323cf431182191ee60d3c2509049019a0f420b7c6a917a2092c99986af0bda1b3c376801f05fa0d3c19181cf0a5220ac99a816e85fb1aa45e8824b0dda0afc1a382fd0ce605bc94c93770ff505be1448a43019a05bc59d40f98652429434e838b1e7605cc1a6809301f210ee7188af6869b05cc852869d069a03e607c8f731cb610a681e94ab08f10d365158a7712663ec44d540f98d2e1adc45486030acd03ce14b893081a3017c85280f928521bb48a080f300c21c44aab86ed00be0e2c00f80d106524294387834d04224fcc184c8a90acd03e602f838b01f2078e8918ff281f31c4402f8329214a215437691410716007c3878309060e3fcc2b985750b4a3f9c79d8281012610ec33988a920f61d9c30e87c709361b8c2b0842903c603e221dd43b17962f5c5be8bd91386279a1a6c173187a0a0679d828113722b1455a8ad314e90a0679d865b152616f435e85471479078e02293050fad017e1d9805e83c34a6416540f986ee259a02fc05f27ea0cc202fc28103c64f8407980f9293a018c02f85b30e1e0ebc38883310b9613ac2ac84510a7a07843eb4281875e1bb438783310e220a041a586a50d2e10ec2e5428186621c3c3768281274a1dd467088a90c3641ec3b3861d0e02448c7f986b70ab211441a684a905111c068af82c7001a061c108853d035e1f5a140c6ed05020d3c2c2857f06621c042ac84512246092c999870f11ce456c14486af0d524c842f6848925be159a37ec0930dfa2f5a140c3310dda007c38084510b4a156414486f907aa21ec8328b3b05024622380c7110e1e172e79d86610dfa4be42e58a628dfb024c1a0d2cb06811bee40f90c51fa6298a371c6b70422450416540f383c6) (ReplayFast.packedGroup 6 0x3db4a428ff880df14445c94051961a31ac50185532aa21c3ca3b401f8e2201bc00f8bd6804f0d7c608401f80de1c3c0288027003e02c40478bb5064a04644f38b37171d046603780ef8e1e2f62058c32b065212040e480ee803f01bc3878027003e02c408c8159064a06845978b05166e271a0d0c01f023205641929477034250ac4f341a19446310c2a989471aad05660e283d106be51fa08ccc6d161a280c35e862f02f6154c36d881f043241d4192819f02a62fb2058c06f0e1e009c028832b0652076c04781c506be1b9457a89151805023e1a6806f804e024c028870f01fe06b400f806f011e02c41928119052a452418e411997de2c3c9838a0481630cc405881a102322cc466389c8823316548a4837106d6436c3228c98816331bc5878a050fe63072047c051004e1c3c037809301fe06b400f808f064a0c8c058922906cd02c6317854b0b4a452490e87e10faa537434e80b1029e1e74867850d0aae40f431d8e6b180d02c68a4835506be27da047c5950662023c50480b1244a2c22058c595229228043a0815906a9023e2ca9225011d01be07f81ad003e0cac19481db00de02c408c41a1988a452458340b1842a0d7c058411998de2c3c62c93cd183901be0378595141204645848aff0d7a117208cd149084101be3178a09183e08c457e402794c60144387802700de299c532938b01b2152c35e862f0db620540dd8a8080df1c3c0138329064a046400f805100de07bc228824714ee28ec4b281c7250e05ec88e823b0a6a164c0d0814f1e762adc59d8878848f1af431786db292e205440f90b1218a4fa499e8a350dae28ca0f7c9a5137605562a59498823329e451e8ac9137a3fc479d85a514162abc2ab8119103e537434e932d114240f476c41198a96431483a933d213e4d0455c406f953226bc54b84510d7a18bc36d8815103e42c4862933d151e1b5c5488f1329a5009e387801f004e0cac0378a95150a2b1c4dc8b37158901be52a80510e1e009c195829b003e046452b806f08a205540e4914b1066431459b933d10fe21f455b8f1b22f90556028829b1102220c5648b6b103e431499e8ab91e360ebc8be4119823201bc22881550fe62cdc51d4155947a2b240e38381128e459a013c02714a90466028801f145e2a641c386c50fe626bc0ed8a97151a152c22e8565110d009e3878051003e009c240884b066203be0ed863b0536091c26f4027804e295c5338a53055228a2068c2c3263501be21d89bc80a31c441978051064a0cac00f870f05ce07bc03780d101de03cc620807102aa452c29f8649105e169435990df22c6433a079c55302aa2e3a077c325003e03bc2ca854d022a0462068c0d1133e2cdc4c040d181de452417e406f85da1af4037816f01a101be17680f300de26320f7c32506564b9c1d181ef0dca0e9c4fe8a210706452c317828d105a14fc324854f0b4a1acc50a90c7219e54fc1e0814f106e47cc50c43a781de452429b89c883df07bc50143a39246248449489270dca0fe2173c01f00a20cbc387832506560e8c1738071074e03bc2ca83190da10e9e654947118850b9e4d082e713450e8e5128a2312560e8c500432f80a2007c192832b0e1e0cbc1f7843b074e11440aa8a8707aa2a12228c54d0aa62b1221dc6e5137226ec4d683f98a96257a1f7cac712862b241ead2f902dd0e9e4a08b3712690aa636282a91d690d3600f8b9e865f2a5449b89af14f6153475e90e11b3d01461d98050864748a419141158d7a05ba028c711022a0144387801f065e0ca41a6831d06be30444bb80ef0a222be21a6ca0517de263c4628c6a865f0bb41af8c1112ee2f8c60a859511b10bb66378c1d131e31ac26480ef0b2a45d458741158e220454028870f003e0bb40398bb50646280c4c68bed0d7a18bc038855302a6455c36d42ed822a0144387801f074e0cbc91483d1069a0d7c17689f2865f07142ca87d90fc2437c197835f0a3627da1d3c3230d7a48a45018b0d256e2632191cbf118da15bc503411580a21c3c00f8711022907161af8c12822b0ca41d781150b6e01cc0c491550af216140e2835f17c2304ca3083830dca18bc1468f7f0a7e11ac60741c580e62e7a08ac11506461af41d381c502de0f461af8af6838b1b940e2914909620eae1af8be0874f1b94317834d0a964524146838312910d361af897486470c8c1a68b09165e0e8e360816e869b108436092ff02de304a191c9a105cf4b6c9ad411581e6045435e82e702de2c32173c62f0463086435e86d50db6152c60d85cf17d9086640a881f23ce43146c6411598da165404740f3931a26444bd929d1295014638880f30e1e04541988195072207b406c805112822b141f789ba80a3298c02886bd126205be2a5862f229a367a08ac70f01e6007c0b783af022a25941738940822b045451c893f13720bb4563411580a2078428889a5046201c46da84c90c5e0234763842b0229078648d942b125901464a189bd03c201420b7c0f306621c3c00f89af152a24dc10c8391032a07b406c83ee81e71c3c00f8329075e03cc0b78ec282ab05548a542fd9292247459b894c85db482c0bd945085cf0a5c7614231852e24b210cca97135e24dc54c8fd9145d078614b894282df009c52a40d181a231aa0aacb67105d0346a4a8a02816b2c547e740518c5e132403881151d8e)) (q (ReplayFast.packedGroup 6 0x62424090a301622092094c3ab183503ce388805d17ae038400c801f0e22017414d88c1025103860478f3b00ba1c3c3888340811f1cbc02ec05d00320a6c00f81650b562bac047805d01c2054415640e194ca01760799229003e006414d813f011e059438785ab01e6024c0be80e100ba05fc079870f02fa060a0bfc0f300320a6c00f81650b561c3c0be813f011e024c070817f00bb272c2ca83550e8201720bfc0f300320a6c00f81650b561c3c0be813f011e03844f587d90032007c3f090df01261c3c0bf819d2ab905fe0bd83730a9605fc0ee8bbc82fb03cc04985a500320a6c00f81db09f215640c088b30c763a5a079c17d1a961af407980190536007c0b285ab011e068451789a523ba20bc3ea806e834305f46a580f30032152c04790f7135e510c37f88310fba1f0c99e89b30dae26d431784b30cce471c2b192930d3a11fc4d88f3a82fb352c00c829b003e05942d5808f023707149da8a2e81e7006414d801f02ca16ac387808f03b60ed41b9811b09f23cec53386bd0b22152c0798a2f035a28c2079c4f90a9603cc0658a570c5e0a248e3873b0d3a18420b2c0190536007c1da81c90032007c387829b076a023c1d240f38b22152c07987dd0fbe1f8485890050f6a510c546850f151d03ce2dd933d1549023e09f801f01e6024c0d0808f071605945bf408f81e203cc04781a10e1e071c4f4854d02fa2baa0e3cb31144a15340ef41a181e6024c00f81a10716059409f870f01e6024c0d087d90fc21f541c58595011e48942d286ed13ee1d0493d8c070d3a147a0d0c0f324521c3c04780f30126169409f801f0fb21f840d086b3000a469c0a787d90fc2437c4f58903172506864fb8be514161d5c2ab8c0681e7006414d801f090603ca08dc13f14a503ce6a580f1011e03ca078c019003e0df2047c70f027e16e400c829b003e4fd427683b506e6076c07880930b2a169427c85592aae1c1434e86a90236023c02a8163221606840e382150a3a144c2a5866b10c90856446888f0049071e60a8c0728324232078ca65038e006400f81db05360ed41b9813f042a3cec2c880f0842b13e4aab850b14dd03c600c81db09da03c20e3c019003e076c276870f027e29e45648aaf09f24be42618f3b0b224a4c84687df0fc21a7480287b5000a143c55c413f803e04fc0e041ad89864c620d0c1d1049238f20c1d0cd13d5060600c829b0b4a032c04d82888237006400f829b023505be35e85bc8283006400f870f0536512209fc019003e0a6c2418851076904a637685a52aae156404d8bd10512023c0fe82490912209208dc0cb000a0af414440b183f202c208ac4bb0c621f22079c9a901e628a207dc12902360ee2079c7f314a903c652a86c108ba296a077ca7f0d59009e0138c6a81b7160c2be92df22b902d64dc8a0306be27ca059c59917da0d6c62b409b8ab240f499a94551b65023e99a9321051101c634e86b30a0901be2a988928033006404790b280330064047806f003e026c0598391032a07b43888a6313ce01c40d640b38e2202cc04d8019011e01bc35e862f13ce154c36d881f20ea02d40798b9e816b43ac0bc93fa81671c3c04782a68137006400f871101660e44a238c3f0022026a059c0190e221c3c047801f01664fd431788bd0022212c5c78b9f15e60684372853f051902ce38880ee8033023c00c871115d1026e0ca8391210207b498580b32171023e047811714ca026c08a806e81672a2409f80f08137023c08b8d4a811f023c0378019022a2baa047c019028101be38889670032251408b89308033023c859808f0e1e026c00c806f17b602cc3ee8bf880df2a5c2888ac88033026c047801f0e1e0764037801907161bb4532809309d616940b28bdb16fe2fe49838ceb0fba27a415f80fb0f7e06348938559113a4fc492b838d179a0eec492805b1a761f1c31a409b92d2023e0b780b5011e01bc38781c70e22514c5ec801f173e510c416878b0d7a1f9c06d918f0306060428b85130dfe1d24a1589e70dca22ec45f81bf05f616bc12b862f0382471c5be84f91e76166404d869f0f5e1c7c3bb877f05620d0a0e3c08f0e5d05be037838b0dda007c38880b5011e1c3c0ec80190c5e2f647ec89e7031a341c5be8ceb1dc20afc31d8925201102d6047871112cd023e387806f011e071c05a854b003e14446cf87e121be295c0b78093058213e40e08b70816b1c3c0e38a6701261654387801f016a07044f584f91701071e08a86ed038e1a7487886f90b4a3cec04986a314f1071e2a584651b3d023e00f870f042a25ac2a581d904321f7490e933d0e864b8c9a181c7127624e425185bf0b1e023a10cc6ff12b5023e0479170842b01bc10a86bd26b624c210ac01f07161c3c4a180930fb216940b287e112ae1f5498394dd19d624ac34e82bf224e15641c68cbe82df05ec9fd406f8e220854387806f172229940b7838717b505be0df918d01f61f745fc8bd680df007c10c823102de2e3c2a580930b2a1f6403785a5092a1f843ea918282df0764360816f0762046476d4231852e3b0210cd2f902de298a10ac7110e1e25644b38969253a25aa0f7c72304a9078617c814705e5071e49b894303c225020e2c38514ad06ee6b38d65056506b66db94650eb600f470b81d51cb906865ec8383173d04665ec838715d102c6a518af0811f) (q (ReplayFast.packedGroup 6 0x1b3c2ce40d782a2214c367818d0ab213ac19480d70c42186418683070afa15fc1a787931a8606ec1198d9281af0ca49d9832902a2214c367818d0ab21694275918525be14f41f481530d3a055471380d70fae01ac0d585070782293c5229519202a10220aac15109d615640c692df02a61bd40388151065213ac2ac818d25be1b3c29e83fd10a61f1c2f085df0bb6169404f868b004a20340b182530a0e38e423780d7167a292441f84b31499054e429850903561f5a0a8c019276601c42758559031a1b3c29e83fd0bc2177c2ed815105120a0c04e8025101a4e020a8c4f90b4a026a0a0c1411f0a3e3433c8f8e82830504341867d1f2505062f58f86827f3ef434086871f8d046e33f86891f8504669d99184822f1564275818d0f8e237436785e10bbe461429e858d00aa0ff4053913081e3176c143825529d21c4a070c8c30e9a37542f740718b4a06349f8406f89d61e24159805d853e1f5a013c02704e609c470f40279c1e09dc74a401f804e0ca4192805d003216e4387806f003e01cc2ca8acd02364c1c1af8ad0803f007c037c05d004e0c94387806f00e2295a013c02700ba0e440ca8117003207b40f58c3f1e9e0a8451f811d1c2501c61ae8a52804f009c02e8a6514ae009c51480270e1e05545334027804e1c3c02e801900e20dcc2e6859502362d0407090cd0db101c601380930b4a1654387805d003216e42e694c7023603843ef835f01e2401456680710232067417c406f8b2a0da40374129a96209646e4411b8d1a26fa078ca1f16d903865ab922516b101be1b08bf1244a2fba013c0930b4a1c3c02e801909f2166c013827501c20ec431d85b903822b341e280b4804f024c2d2818d004e13e400c859b0e1e01742dc806f076207040788acc81c30634893855902c61c1427b405d8e1e0172058c09314a501761c5801900ba02c41928d07215e42fc87192ad01c2439c35881f11c0102c602e838b00324d647f988851fcd017602e8325056a0bc4179814f0d3a1acc3f78f3a80bb006409480b100ba165452040b1825202c419490a50716006409f80931e76046c527413f8dda16940a0813f14a2289c4d38a4f0d7a13ec5058dd7029e291459d8a4682831a7422f85570c762d84a81412981620ecc059c0b304d209cc76540b39d0e09bc74a40b1816204a40498f3b02e616440598fd30fc21f54734869d0fde055ca6e89ba825302c4376838b003204a40a08b32827f531c2328150825300642e68a530dda33ac5a68d0b25160d1c5a240b181623cec0498a53198a2f2465f40b1871602c41da8275031a4ccc376801909d615642d293850e0a487c090812d024e0ef482483512516163431d8ccd16c234a2069c3c51a5102c6387838b01620c9415a90bf21c643c41da869d0d661fd479d917b05e102c609480b100324294069892f14a2289c4d38fd9149d034e00c82a1016204a4852813f0032080c8cb9359041608341e5804507ba3cec069870304ee4c7a09fca79126629dc5158fd91355034e4a0816f128502c61c580d3027e0064a6387e10faa024c2d286ed0b2a2d7c02e814102a2537434e845f076602c20a8c07313a64c1c56a41419d16331465f86bf1b6e08d41138ee11d3e1864837413f81a600641508019012616945af813f0163155c058413f8dda364487a856881a7024c2dc813f011e0ca400c838b031a169442986ed0ab213ac9d080d31af60a4c41c821f0b3a37f4679801300ce0c5c0db8f7306960d3c83d83011fe6140c407922109c212b45b08acf1bf5009e2ac8026827f024c00c82a10032214c1948559031a04fc0db816901e104fe2d288530ab23fac078412986520e2c037411b9fe2269a08cc0e1095651b207dc11b14cd03ce27585a30192543a078ce2720e638e2077cf0d1c71038681486aa816b38ac6c7936a816729dc9128a78816318ec04680fc811f0064150406f80320c6a02ecb49244a2d2a028d367063d009e0b494ea803f28fc00cc71100ba2f5c02e87110e1e01440138019003e2f64037839515d101be92389e6804f006414d801f09061c4402e8bd700a2009c037801f01e21c3c047871100ba16943598005234e053c05889e715d2154c5ad406f80ba1c4404780f100a23cec03780f10e1e1c4402e80b182322e3a037cae9245a279a028c71100ba2f5c00c801f03b629a2013c71100ba2f5c01380190536007c02885ab0e1e023c388805d02b201bc05a8b0d17da38845ae406f8e2201745be80b10b4a13ac00c829b003e01441c586ed004e16ac387808f0e220174059855302a6038459786bd00de18bc40f9075033e066c0bc807716360f4c2ab80ef0a0e33e49378e7681c3009c05880b3011e054c2a991090e4a20842d294e124f502ce388805d13cd02c6013871100ba3cec5be808f0e2201740ad8def0d461f348028725102e46c44f3402780320144387808f0e2201740ed84ed01623cec05980268163006400f829b0b4a1564893870524ae058c058809b01f60a22059cfcd0d7a2ed40594051811e1c4402e80f3004e03cc070808f0e22017438780b51f9a04a40288b3717d90146047871100ba006400f835f072a0142079c71100ba2f5c02e871101e22ba402e871101c22df402e870f0e2203c40478b8f02322d744f340e1811e1c4402e80f3027e0384013413f8032007c387829b0282) (ReplayFast.packedGroup 6 0x7c4048885013a09442e985db286d02d6008801900ba07f4442928b010a01e431d83c51c5602d404e8b470dda094487a85a701e652820aad06d29021a6437c411b96fa1684388855d0e1a43942e48ff509aa05640078a7914ee29bc53991ed14e102be0088013015d03c600c835d00b9038622c8bc0814b098c142805c80e309f41a5406f850e30cc02eca3f00ba28fc0378b3d00e1028627c809280e3003c9198b3880df28fc0078b39003e2cfa02ec073167d0156145811b027d009620984230a79008e366818d0e1e008c1f883970736009443e886b10ce530c42c4025801e22aa011c70f00a213e42d284eb0ab2353c366818d0046513401283970736015402e8ab30a0e4fbc792405d80aa009438486cd031a008ca2691cb00a21c34387941d0142029c0378b4f00ba13ac2ac8d4f004616948e5805100aa029c0128709014250740378db3081e16d4366818d08221c3c0388ef91dea0a8c140407189d615646a780230b4a472c0288055014e009438480a1283a01bc6d9840f0d9a0634a2693ef026101560128709072e1b340c68023289a0f4c2ac91cb00a21b9c03885a509d6353c2da8b450caa015482d941d014a112c03785ed1b661a6c9f7830524ad018e63f800f1569017642b84b3097a2efa02ac0510b4a06342ac8163029a141c18293ef036d009636685b5004653bc0c6944d2396014437380710b4a13ac8bf84d10d9a008c0c6944d0dce45fc02884f90b4a16d4338838901c1008e2ac91cb0dce01c427c85a509d6353c2da818d00460fec43b8063004a1c2424584910b1a038402a814b00b901562da84eb0dce16942c684f902c62acca0e9011290236cc2ea8055216d038638784f90d9a16d40c6855909d60c5202ac5a508ed00962d291cb00a2008c0c684eb0ab2353c03883fb00c6038402a8163004a50742da86e70892163405386f900df1abc3548e670bd90156011818d239613ac2ac8d4f00e21c3c028870d07f6018c07085a50c6a13e42da850700aa026c64084cf08de0224151828900dd038603884eb0ab2353c1fd88770dce01442d291cb092e123424988a52722028496b8509122e015435486d70bda093432b4063a4260e6c81c88128047014427585591a9e06341ff806300460e6c0f6405da0221422011c6cd0ab216d42758d4f00a20ffc7f2818d1e42169431a870f09f20384078802301360172070c4eb0ab2353c02883ff002616d436685fd23961b9c2d281d3168a19548d480e1089a0f5c373816481c316d437386cd0ab213ac6a7805107fe3f940c68f210bfa169431a91cb0e1a1c3c03884f90bc60b24396831f2532038403740f18d9a06342da855909d60e5c18140e189f2169404d828306520a8c07880e109f2169404d832900e245f41cd87130d260a1a070c05101e2046401184f90b4a026c19480710ab213ac0aa8293276638940b285ed050e055c09380c1019604ac08e816315661bc43268c0d02de03820b2c5a50d521be20aac329054504662d294b481e313e42d2809b065201440c6855905060a1c07881550a661e2427c85a501360ca402880710ab20a4c2f381fb002e408409584a920a21f943368089023105560118329031a0fc41d081550d260eb20aac28b02aa23fc039886a82ab003c433887d21122202078c1fb0b4a1b3438683f10526369c1d68127025603840788dcc8233373408c800f10e2199c4404119920a199c47b402389f2169404d8023050621a437680510b4a0044a5a8118804721a4376832900a216940aa81fd04961be415186af0bda008c8e582ab09aa1c4a0aac6ed031a156406b857f02fe508403886ed01ae0554824818d09d615642bf817f0a7a0fec033886900a216242d286f90d5e17b432b84f901360a1c0e88293101a0ca40b28169001e05f407086f102f205bc55380cb098e24f20bfc30f06160d2a033c067082d05f6194855909d63f94810878882f311f40b780cb054505be810846082d315fc194818d0ab213ac0b4847d20421e2429e94ef1fca019c15180e1019611820b4c57f065240840c6855909d61e24389853d29de3f94334806701c223e464241658b4a13e404d8287065204ac151415997e62ffc5fb836517f905562d284f901364ccc1d6815502560a1a0aac32926660e5c8108712823307f495d40d786a20c1471e405180a2035c08c8275011d04662758559031a046402840f18cfa19e47998f4d044e380a028c05101e20a8c06b415180e6294a028c0f10d9e1774038818d0ab213e4194815502a2487c0288b0282ab0ca427c85a5013603c42ac84eb031a1b3c03883210c421864a1e8cbc82a3442c58140f1831a035c2ac84eb0f8e1b3c2ee84f90b4a026c07880190e1e0ca4388801f243e449c0938151063e442c19041518ce61884665863d19bd03c627c85a5013617842ef80d70ab213ac03880f100aa055c0ac83fd02a2055440c8025101a0a7c32a828682b343946a7871282af049c792411786d20d741b18a8a81e3058c27c85a501361b3c0c6855909d6056408b90e501964ecc29e81570c3a140c56080f0822f01c42e884f90b4a026c36785e10bbe06342ac84eb07c636cc37a93b3022e14f414383fd2835056614f80d682af475c37c41558186054e223881882a304b46ec40d7831a1564275815110a6035c0a98d77031a13ac2ac8ce502a7))))) (q (q (q (ReplayFast.packedGroup 6 0x18604c806105fd0a7e0b4835281b7184c06d4117822e0a7c1b0835914d909c670d82711d210aae7bb86771ef5022e200808a85530c1c37042a7959e0a9c11a8f18854f08dc56741039d8e386c0818e48854b12f4260899882f305e400782888543003c4de429f94d6003c5f3429b86de003c1b64295a04e1972149cf951f161a0c7c8428d8bf2417a144c289157612bc5554289898612cc55341418d224dbc2e1413f8376079a02ac14100aa1a1409f428785d20b748d6428587820a0e84d8bfa8503034c37c425784ae38d2038c25726ad0176038805c839f073c02e427f8596017213ecf1700b9006600c805c84f7095c4a8427984ae37e213ac2571011071e0e3805c84d733a402e426997a2017206ac25701a9098e12b8d5a84a7095c954425184ae363a127c2572621093612b884e835b06b402e424ba86a0172124c2572515084e12b8212833b067402e424784ae355211dc2571b1508ce12b93f884631cdc02e421984ae3f22103c20700b9085613e805c841b09fc02e40cd819a0172105c27900b9082613d805c8407092c02e40c5818a01720f8c2571c0107b612b829e83d70a2402e41e384120172060c0c100b9031e063805c83bf092402e40cb819601720eed1d105fd076e2d086f883a738541378e1e8093012400c860b1bf2076c02e8e1704ee3b8a024c1db0032456c0248df90ba6074c1d881dd0dda45049bc835083bb006402e8b691c19074e00c805d009237e42e981d316d204a20e8c1dd03a23e320eec25904de3d9a0e9c01900ba1bb48a08165a6f204a2024c1dd014a1c4438780192052077c0248e010ba6181c4748251014602a40e98c09115250ec2708165078507768ad81dd003240a41d881df05c64bf400c805d19b6384a0efc01900ba143479d870304ee3c147788e6283bb006402e935703ba1f0470941dd8032082c006800b041a17542e9915b0dda0774163838b274d077637680192789076e00c9029109e35040ee935703b5077600c8d4105ba07741d781e283bb006442790291a82077402281db8a1a006402e83b303b5077600c884f20523504286805d1c02174c1d9812916d2076e79d870304da287413b85d683a7006c00b812f02e20f4c3ed41d184ca3d5a06dc6510125004600880da839f004473a41c980224cea0e3c011073d071600887bc83830044a7141bb802246820d6c011124906860088488833b0044a0d4181802220aa0b4c011209104f6008843881f7004493a40d380224572050c0110d8d024e00885ec80ff33ac65f887b198901e61398df5044e3d1a00bc07901a6006400b8bd3065633d40d8816100fe18eca51856d0abe447c7b6853901f64a8400c805d030202840498da481f7004409582a5281d028600c805d0302024c71482271c5d024e00c805d04e23caa03fc017065601e400c805d012601fc05080ef846a3a2a050c0ef1b8901fe0498079002e0cac67a8019205240ac388807e8127005c1958bd300f2034c00c805d01264dcc70085d31f5a09dc1328e3f0f063d7a049c0d3076201e400b832b036230a400c805d0126028440480fa814301e400b832b01a60ec47d281fb027a25bc683870f014103ee07d8f3304be3d9a07dc27304ca3c52049c2e320ce20d200bc0fb012601e4069801900ba05a41d9819f00f206c4815839309b2204400b41698032017481483cb1bb246740cf40fb81f618ec13a8cc320b2034c00c90ef00f201741d983b103623f2c619824f04a2074471a834e802f32fc00b40fb9986034c00c90ef0f0605f2049c07901a6006402e83b30c56024c077c2731bc9024e06983b3003218ac74940798e2201e203fc19d012618c43178c9680f3006402e80d3024e009c00880d300323544305902927f22ee409380ef076201fc0fc917d0242021403c812d01f6336c824801919b64a2c79d902900ba1c3c71a80f91a9211840b48e7c81f7006402e8e330e1e02847f38ff28143388405080fa81df049c57340d38032034c077832b034243bc02e8e27013a330c12841a181a603bc1958019110a03bc195801900ba03f4042819f034209a41398f8c83433ccc1378f1c833f0f141b4819d8c5e18c455640d3803203bc19580d3015d066e38488a881df006402e80ef0251060e1328f5281df03bc00c862b17a6380430385d3076a093c1c7830881df0ed400c805d015e389c04e82510ba6176c31b8839043a0e2c00c80ef00b9060613982771c5105fe588800f146505f600c8b4d00b905e647c8c77095e32120b7c2610e6105a613b8e1a82cb267425a4163801e2162078c0f102b3003c42d40f181e222aa0abc00f10c502be14180ae81e303c41d8801900ba07f40fc8e3881e303c40fe81ff0696229a078c0f11131046e2e892bc81e715dc98a40b5802207f495240b184d6294a00bc0190162005c05a80d38416011405240b5803202be71c805c802f004405a86ed0162046c1d8933306a207440e783b32236294c00b81b108ae024a00bc01700f202bc0d840b594a6006423a805c8163046c00c805d2516221405a8e3501e6021403c807f024e034c058824c81a7004400c8e35251607f48248a5301262d1431d80d281e7004405a811b03fa03cc529809323120ecc61d81b081e7006402e811b1c6a2214945809d0163029c6668b45016102d600c811b110a017405a8e270032) (ReplayFast.packedGroup 6 0xe1e00c8f24870b006469f4383803215c21c0c01927650dfe00c93de86fb00648b6437180321c1a196c01906590dbe00c88ac86db0064455436b803222421b4c01911b50d9e00c8c7a86c7006463f4361803226521aec01915390d6e00c8a0c86b3006464243558032284a1a8c01915410d3600c8aa2866b006419a434380320e821a0c019174d0cce00c8bac866300644ee432f80322b7a195c01913890ca600c8332864b00645d842998032524c006821125320b748db9415053103569b4823501a90ace0fd806503020aca191c0191751001e27580070e750c860428302863f10cc181431d8032008c389431b91fa0c5218bc7e50605010e00c8042862b00645d7430f803226dc5ca4221803222da0e6c399039a1bbca688443044214b427884ef2006072407d848f07b50c2634e81da86071f4c00c8ba486033b3c4fa8e588277006409d403b807600fc0f54223860e1b7411142858d3a0a12179c019170906360c68187058d06de0c38161036d05e600c817885df006442b42bb80321c4a153c01914b107d600c839c83c307840fa8de883c309941378dda83a7074c0f0402d969a00b2151c7512785014627c8051065901fe196807e805b01bc065802d015d0a76212863a852b095405090d6802f005c151428d88021e82144c2dd055109e611d821484ef180c0ff427591160bca0f6c01703d905c6153817084e74dcc1398dd11b8909ce11a884681df3b840778db6816f025401480b7193909b60dd93ea82fb1a5c0be4123814e048a131c5dd0baa034c8a0425d8a4a14ac712425b8296163212cc2bb05fd094e753826f1d3509466cd86e91ad219dc6b842498d521abc049420784ca3d520e9c26f04ca39ba024c1d3009107d612c8de083c339c412c8e72809301247ca41d384de09647b4404984ca3d7200cc01700320124059419d833a3b2c1368e1e833b09dc0e9419985c62a0a0bfd2370fca1cea0bec23104a905c66f98de31b8905762758c8a82772eb40398a58824741e412a411f955212f40bf4033806617e422c902e8227098c052410b814e406a028c6af0d52014404940df9fe60552048c0df0121041e1968079080e02c206fc0df1e92089c6fb40df846a042a048c0911e5d037627a8bc081ab08bc74140919e1608bc6e3406985da02c2030c2c30ca202ba01bc6430bf200cc22c82950f35001e0038d1909d613bc9b6400789d6001c91b85832281001e06a800705de2322003c8c90c16001c13c80071a5609dc6644007800e035446482eb006e343c1058d60806f0354464800705d600dca318d60806f10046678d7d1b0e00ae2fc84590ad6044a003c0d511920bac17282cd03f216142c184f1051601840348d0f06a6041c45a82530246001c21580d51a1e0bac172802b067e35ca015c0d50516160c2c282e506a60bac0158d7d1afe53b46c384531311001e145825319ee001c12d8d82800f07e445a803f09e2016c3dc82ff0332360c00386851af1001e00c852b0a5a14bc290833f12e635f467683b7006e04ec048801903ea4b0c3b9877b0e72001c3be815d01ba037c17d800f1616312c8d58ce6820f0354464805305d6333a034c06101aa014c464860b02e23364277852b0a4201a421780db0cf63372034c42b0d0a335a030c0d500a62324175806102e2333a030c0d511920bac0298ccf01aa343c12c820711920bac278806900c232ec1158d5280d3035446485210a5610d421882e51a1e09640348d0f04b200642c1858506a6338c6578d15020e0cfc4b9406983f213c4295852f033a047c477806882e300ac9bc412380f6067206ac0d50c72232206ac5210a5610d430384ef09d61adc464402d80320a8a015c5810ae611e40f0802b09b200b2015c5810ae611e40fc84eb09e2073c01590531eda0ba455f402b842a343c00c81e109ae1364227840109d613c4aa080d51a5634846778caf0bf200ac1e387ad0ff20a3206acd21089e07e427584f1007e048c0b88d2719de17cc01b83c70f4e1dc406a817d11ca083445a8d2b1a1e344412e8ce282fb16042b9847881ab03540be41e18b0215cc239419f931627ba0beccc904da0a7468840d584e600b6472802d1a55023e25e84c9127501e600f81e1028e222c0584027860e330200fc2f90601005e387808f0e22005c02483b30032009c093812b023a05f412482570f3209443c180f90ba6178c661830301aa169c239914100f209d400f863d033e3d8c8b486b6833f44dc2818b3b0512067c7df40d581aa0062181ccc30bb6006410f807882fb01240be40278032012401342739a5609cc68443019cd202c2179c2f301610a261448369060212bc2618c0a8603300c2598c0084bf3adc12f8e9085fb3a441398ef682a3262c53640b1816231cc17e815115b10bf65bf870f17024a7400f8b6e83e707cc10b42f18a9216b206bc6ed01ad0bb616685fe85cf03fc39e42cb85622962161d381015d0b0601c952080c307ec03040db83fa036a0ffc1ff0d2e024a0e3c019038d092e379824a83d7389c0f542bf8aee394a15ec0ff01190ad6687825384b209946b6410b8452374a082c09f04a502d602b80b48207040c0828e070222391a082c10b020904260848ec71c92041c6dc42b1801e0dfc53342ad9d8e3b2c2298ec480f34dcc156807910890ab603c8dc4813336c46da82251b5d)) (q (ReplayFast.packedGroup 6 0xa9607f88d4844303fc15240f581fe03d207bc0ff01ed005e07f8016827304e411041318262088209bc137044108ce11982208427084c11040818102088203dc07b04410c0e19082208197032c11042f989b6088217bc4cf044104b626a8220824b0494110412b8256088208ec11d0441049e09682208243049c11040e981d20882075c0eb044103b6076822081cb039411040c181820882063c0c70441039e0738220811f048411040438086023a14ac1fd0529035603580d4816f099c05b407f859a01fa163c54107650976298825c804301cc01042bd808e0efa091c34702450ad61338c9c8557181ca49408988020222152c40109c50a8620083de852310041f2427f88020f8213dc437060509d6217830284af132c181424f883a0c0a126c41f060508ee1e6830284671364181421389a60c0a040c0810605081e209830283e3103c18141e1879e0c0a0e9c419060507462168302835b109418141a788560c0a0d2c41b060501ee03d830280fb01f4181408381060c0a0c1c557060505e61fb830282eb0fd41814165876a0caa0b1c35b001e26d20acc2a106a9055e0ab8368826b058c1b5413382b20db208bc36f001e2172089c1a706690086010800f05e603ee504831a8043044c01085b905750086376811910d2003c1cb94e900464ccc32f80fb062a0c8c01084870441044e007832e821f0c0c7fa8220820f0c0c26e8220820b1af41f5862d0a9e121490487d50dbe0c2207cc69d01a7169caa940cf89ae0c0a04fc889013701343068f070df2026c3bc86e7013d032634386791ef5026e444809a8167517c155867b0d0a3eba04dd237009a18347838dad0136006c05940b982660882059c1f90aae1be437380d320c60aec26e831b073e48aa04dd2371b5a155c026860d1e0e07e400d88890df21b9c069809b0ef2027e1d482ba8137418c15d84dd002d023652b808586ae0a9a034c5b50d9614f2027cebf05a63b3a012c3811689006e020804f0036183491b8f0709f2026a00dc04f0082006c8da8049010a09fc042801680372324027801b00d213e405c802500f31684a8940698352069417c4025809e010400d84f907c20214211807d01720e0c9bf80250706023c1c493272469006e078804f008201a400d808d010a01f498282ff00de13c404f86f91e0e17549e0810700f206ac644409fa2b615dc2be86ed03dd023602791d30b4a392c04f850880d3013c020841f01720f8c2d28e4b0baa3fcc034401b809e4dfc020801b057a021405180a907c6474c08c90210dce03e40bc401b98be010400d804f011a05d40d585a5013f037c13a408d8092010400d804f0a120f9c2ea80b11cd230e416482c7060a1bb40d6404f809e4dfc038c33529060c6a027c04f008201c41f191d302321bb402083e30ba61f6c0468255057901c61c1804f0082108c20980710ae616942d08f070bb21ac46c0832901860bdc9b08181071214f2038c04f0082027c1f380b30652010402784230826027c1f380b30d621be437385830706030c17b80711ec6461a061c30b299902ce3588d80813f108c20f91370dce172415d404f9b5a104c91b80410c1a3c1c9ce937f1112084437c804f0b0e1b9c18d80710442519424d862f054a3e9a038cff50575012603881ed009207ac01d81f103da01240f5860b03da0324024c049013a01c4061827a809307b415a8071018605941c080490dce027a024c1ed015e01c415d8e0d11c608cc16e80cf049e093402490690306074c27a81bd11f63dc41328f50813f027c13d407180e202ca079cdb51216043c70a40718786030c68680710706044c06181ed02ca0ad407986f5020903ce06182210522059437c86e7022e0c0c06780f309ae0aea08bc11303da030c110811708de131c1034117822607b40f08183080a08ec0e8411381862392064c257014902ce0f680b2818707b409483c3018607b41de40c3878607b406180c90166044c09a82eb075a3b02089c1ed025103261e181ed0192030c08982130269044e0f68165015e044c7f981168427084c05943c383da06721dfc46f07cd095e0b282570df10ede25783b086cf07e40fe802c854b12dc26083b7001e0d9a0b2c1ed02ca0672047c221054a1304007808f00c50ef69bc80b2874b10cc1d241658166169c0b24207840e3d921ddd00305750ee62af8302876f130425b8ab0876b003c4d2411f9dee3be433d8ec68087010c08f437f86fe0c921d9c59123850ec652f800f06450e4e317831a86ef4f94007839286b310d4181421986b2003c55d41358b4e086437c404f85d6013a081c13502060882097c12f06ee08821d7c63306350eb61378ee28307060c7c141dd831e07720bcc3030c6205e477a43ab85b224421d4d02102fd0e9e0f6820d1c390e9620283028747444c8dc436387e60c0a184c3090da50d862ad8302854b0a941b184c906c10e864848340857b02bc093806e80a3100415e401980320142151c019054501fe00c807e84bb006412e411f8032047a1cfc01908290e7600c8440833f00640cf41078032041a0a8c01902a1045e00c81168737006455442a580320a92127c019049d0e6600c83be80c7006403142cb80320b2a1cac0190b2d008600c8020872700641d44391803236121c7c0190ea50e3600c8da686eb00641ba438b803221321c4c0190f11) (ReplayFast.packedGroup 6 0x11c1d783e7030600fc0008ee91cda0d8c1d64001806200ac12f8e911d6e0cec000403f80563a4416c82d71df6204472f400185361e3c3c6875f0ee200042fa4037806200ac12f8e911d6e182477d82d903363ba419d829b0f1e1e343af8771075600060008c6880570124013820d006e00ac77a829d08f617a41d0402b804e3bdc1068e1b00623adc01f8eed0c6200aa01fc03f1dbd00de76f80271dee083470d80311d6e00fc77680350556397c0ea8036807f009c0188eb71dee190c1068e1b009a183481e949305ba397c38a8ed4806b3bd46dc83a51dd900c60278e91007e00c46dc8e1b006a392402dc227046a3a8c3fe8ef480af089c751403581b204040984031809e00fc0f58ef71c363a440188271002e023c72480350ec61cac02b9296806b013c74885fb007e386c0188271040a00d4166803d859e397c76a8edf007a035a02bc44f003617a2027c0490416009a01fc0270f323be41048ef705fa238433b8ef480773adc19f8ed4804f00ec02d8087004e08ac0278ea2804f021c013805b00ae019c035803f00be022c7578099061d021e013805b00ae019c01f8129010e022c187826b01330bac16e82bf1fe5022e01f8ead00ce016c02b833701a24c5a043c05b007608ac753803b004e016c02b80670556395401f8e99025209ac05282cd05d60b745bd8eab1d3a3a842fb84f5067e1a54353903305a9019e02d803b1d8208ac74f405b807e02bc02d80270f8a522408f89191d9a1a1c781405b9b6a00ec013805b0c0e36f433d87671b7d018e35d81f2807f00ec013803f00b609e409780631b6a36f4033876b0cf636fa033cda31b6a04e40888db880c700fc013803b00b609e409780631d36384408681391d4e1dac33d8ea880c708ac024803f004e00ec02d8279025e017c3b58ecd1c2a3b2c31f8907049e070c762405f81e604e202dc09900af015c113822b1d0d015e01d93491d3500fe01f8049004e015c02d948900be3a1c0318907035a3b1401c860105821d8c3d682ad078d018e16682d7066a06ac72c405f804e00fc02b9489044a3a443438e9480b7441c7454059813a4eea02bc03b004e015ca448ea280af00ec74d804f8d0e3a9a01fc04f00ae346401f4057804e241c0e8403f804e09e401f93ff009e181c1c1805700b2014c05a948902050166013808b00b2016a02bc02727fe0e0c13c803f034e040c05a80570286513a02bc027009e09e40d381ad048e3b047718edd1cba385c76f85f903aa1152029c161030e06d2027c02727fe00fc13c86070556013c029806300be074c0d3810300ae02d4051828706520a64181843f0b1203d49d5849880bf00fc02f81a900b2022a031c1af0651017e9ff83830c0e016e96f8dce80a734440298cc8809f009ca44802727fe0b74155803f253209e408180b50322456c0a6403b804e23bc0278ec1009e344468980270c321ff46ba93d7043e00ec2138066809f02bc02780270c323ed4161404f804e1ff430c8d7527ae00ec14b804f29d23fec4838212809f009c81886030dda076c15d403b821204da013c3b3009e009c07e805f26be22e418983070076016c0fd80af03d6027417f84f106fa021a02fc22d044a3a4a022c14703560b7c6b5402f86fe0cba013c02f004e0ecc02285670c3e4cdc9d1834f042a4f5c0974045851e013a017c04f008a00bc1378253045a3bf2022c3b3009e009c03188e301ba017c0228ed680bf08b474e804585a602c2017c3b3009e009c03188e301ba0ba40f1805f008a3bf476b802f042a3ae419f890d0f4900be77e85f7007e387401781d511f6057c77784f31e0e027c14886f9049a1c82013c04f07660a2403188e3004e0376755822d1e01009e1d982dd009e009c154869d05ba40f4031803f008a3bf470e8eef08b248fc06b8e610a1a037206bc1471b85011611686851d4d009e1d982dd009e011410885d1004e035c031c063046e116a06bc5d50ba2088a031cea5045636ea013c04f0766018c013805f05b602c2031c1ab20c1013e1d98ec9061a3c4474d82291d0e018c09488e31d9e17c406b8ebf009e4c5c34a829b0c5e202a06bc0631d5a034416e88e322b6035c19640d185ba0c3c068833b060a3b0a031c8e3007e3664765819d1c2a018c0ca82dd177640f428683011d8a48fc0704195861e3b2c8ad81f91a22344c75f83391d86067c37c81ef0dce1d3c0098343038e06540ee419f8b4e169491b8ec508b20e82031c8e31d9e3b2c0358ff3000a163c2d085a5246e3b1422c806317820c0427a819905d206ac732804f033d0c366888d1307660c1c75f83b5061a0d3c7618339061e448c1de80fd00b6021e12281eb010e01521decd99077a04bc4718ff2877b4e8c2b343b58eea159a183c3b3060e0a249ea80fc87673b0477186851dc10d3e652834b061d0c4e7758d3d1d190c461898307061a0c444668d1d06fa105c2c28d15069e0eca1bec37d1a2e0ece19c830e875b09d400d827a86c30d8406785c88643060419043a9888603fa1cfc049019611ea103c0f90fdd0226457853d0112081a1b7c3630426127a1b6c3eb095e153c205436b85f2468a1b4c2f91a090d6e02480cb10310d5607681dc865703940ee43238c120a42190c1790a790c2e1dc830303650b1e3f782c70d3a0f0491f4309830608ec28340ff86c6126a044c0ff0111))) (q (q (ReplayFast.packedGroup 6 0x1c23c408b802a1bd4039800d009211a404180252039020e06680c501e216142bf814b272e073c1c4832080e700542d380730b12052c8088347085200b2039c0150dea01cc23380250105021e81e81ea8107005430486970d6d01ce0418015001a128c2d380730a0e21ec18e808680e7020c00a8697001a169c039817320da21ec2a28199031a0e2423c802d0b0215ec221834517ea1c2c15d4073801e054400a8697001a01241c0831b227a279480e862d04ee00b4118808b00e60e2403f408b9a020b5c6a34083802a1a5c00684a301061adc2ac808786361a7431686d5103e431400789a923720bba042c00f0cbe209c52f4083802a003437a85270a46148434b80490ba2174c305802d046201cc0a58347202101ce2d394d1057607bc3388063868a400a00ac00f00230544002808c801b003c2d380f10b621c3406784cd00c6098c002914101be0b2483485c7075e00340a88011247e0a440bf860500cd004600781510592052400680150dd60b1413080df009200442e8866d06f6030c176820d0c0e02ca008c00f02a203c4008821100cf39ac74082d71e6d018e2d885a700c6019c0aa90111a5a052c23386f51689019e00780630aaa13ac34e84cd05f21c342d3831b00ce34b443d90a500e600b41a2867306ee0b9c16593bd1c9d01ce99a945480cf033c1d784cd0e1a16c425185a7078211bc233919306922004052828b06ee1a3a031c69700c6182435b4063a03a16c42d38049005a018c22286eb040605ba031c00f005a1a5c26680cf0e1a01244f282770cda018c43783af02fa0d141bb90a905963eca031c5b10b4e0124234820904a20d2437a825b2021017e0e787f705fd00be041802e80b7032c17c88d32a21013e3398054807f199c082403989760002010c44306b5003e010800f007a012401f80390b3e032c1b0847b0e1a17141e0832507620db418d4039801e0d0401e803f0042168401c8021001e544c0878115066100fe01e802109460be4083812d0042003c1a0870d076210f4010800f064a0ddc082831a8073008481081bc806f17242ba80ed093614e40cb403184764eb2017c07d05fd0086018800f066604ec1978331005e2eac010830f22920c9427c802301620bcc97f8314805f003c01783410666165401883311fa61f843da803700d600e41dc82bb062a03e4261908d0a3225c201cc00f066604ec19781bf005e0d0401f80b100620cc401c814f009e424c179404f9fa61f843ea8541001e4ff419280d30d3a45cc18a40399fa61f7c3a58595007100fe7e987df0e9616540ad803983ae02b41634037801e04ec1998fd30fbe40143ee802f068200c4198832f006e00e419291e705e64ec40588def062900e618d8fd30fc21f542a0800f02ee03e405893b122e60bca01bc00f006e0ccc7e987e10f6a1f54017834100620cc41dc82bb098a0c5407c9128806f003c09d83331fa61f843ea87dd0a82139c01783410b5200c4198832f006e0ee418a817701620aec07c8283007e00e417940458092032a01fc1850d82100c3e74039840e053c19381b0806f003c1998031066200bc1a080371fa61f843ea804901960b1c0a7815b016207dc1799241063500de11980490b4e0e7c0658721050a1be201ac4b3076100be0078333097a00dc035800f0666165409d85c10fc21ed419781bf00620cc4013828b006a0ae4318865f00722eac92282b70a86053c058938d249e06c4193837306ea49640174035801e04ec000803d006e0ccc2ca85c10fba0cbc0df80310662084c1d8843d24c6038c013828b00d616542e087df0e96003c01c8bab007e06c40a7803503ad00fe00082130762003c01c8bab183215041dc8027051601ac2278045007e013c6ba900d043a086c1ac80578ba22342027c32704ba0c42022c3b10b2a17043f18803022e003c11781410d1e190432c8665062a4df40319352807f009c000812b051638440ea8034807b005c0134037801e0ccc2ca85c10fd21ccc253803680770a2c01340378002003c1998595027617043f087b50fbe1d2c0188331065e00e401b8bab275215040ad814f016203ec17990930f2e0ee201cc02109f20e7201bc1d5001e009c14581271b5600d45d5802102d60e7201ac5950b821f8c40187df200a15040d1845907261a42018c00f05de01cc2ca8027065e012400b8031068212f40008127025600d40b681d51b4500d61778073001e0cbc0248027002e00c41a084bd000205ec03b8213076200d43258baa806b0bbc03987450fba003c1978049004e005c0188341097a43341b981bf0b2a008418782a306ea0cf436685150cbe400a018c00f00e60cbc39f80d9019600c40358077046604c2018c00f00e60cbc2ca8318805f0ac4017402b86be0212000cedf006e1d8c3d687610f2200d40158e9100023bb4018825f063618bc77a890700723bec16c88eb0536397c022803a807300ac74880011dda00e401b87630f5a180448383c909e61d743b8803104be3adc6918d251a3e0b8401d8ed5059a090a01bc03500563a440008eed0062097c16082cd05ae00f201ac02b1d22000477680390062097c75b8db9006a089c02d8ea31c9218648378ef71df60eac3ae8771012d0006018802b005a0004302802b1d224dfc6dc903100ad0006015803100de00c4015802d1dee3bd433b8ef9006e) (ReplayFast.packedGroup 6 0xe1c1803d004e00140658053000e082c187800322b645040f381250e41000e17582e5063618bc7b080031ebd001e003925a80a714ec029812510da0dc40f4405383f201341b8813c809f004c195402f869e0b74a11402983f200a4029807d060608ec027802f039e183402680630706001c0c380890d7201ac1008297063641ac317823d0ede1b6a017c5a70052014c126802f0e421be2017c02900a6169c12688e30fee00ba027c60d009a013c18b40298b4e1834026806300f60da404180870052033c13d817900d207e40db805e8053183402680630051021e483804d0706001c0fc80cf05ea062c0d0818702a60bfa041c07b010611bc682408380f60da4306804d00c6020c014c29100ea00a46db40838b0e033c40c407b804a0bac9bb81b080d34a648a040538c1a0134027402f8c1a01340318053005d013e27c8290805f1834026806303f20bfc0c5804f005e0a440148c4e809f06cca4981b8800b009c00b804f0dda0134306800500ab020c1194029a532524c86840058196001401480b8800b032c376820b10da0012027c04f024a009a027c0870052032c376804f000b0d4c1728004809f082c09c40298052023c01340298dda00a4065804f00d20a74026860d03f201ec045820f03be015417f87091c6d022e14f8fff04b101ee026860d00f6020e89b829080d3032c43640298052013e09380268053021c14e81f9000e013437680690b46020c014804e810f16241ad408385ee2f7c221900102d101a6376804d0c1a001c0fc8291272608cc03d8169005253440274029819607e4047820b070a3ffc13640038052385c13286431b6e04ac10680691f323c9c19f8227046a17ec16780031e863e9c17d8d7480d3047409580830cf21a0c77280691dc1020e11f808680d31c243274033872e0c3a014c0331b6e020c11f80ad00de0b9404a826700520ad419b890e80530b9401487770e5601a422c903d1db9020e11f80ad014a36dc768833f002e020a043c34b061e0cfc19d8f968067190c04a8267006608fc056806f1b6e00a404387770e5601a4227809b1db9021e133939a801f003c68d4083801e02da019c00f006501fe00782ca80e7003c1c74069801e02f2030c00f017501760078a548063003c4d4402d801e299a00cc00f14c100560078a28801b003c006804901e2054418d8011052e005400c805525a600c4034805d005a07ac0308cd520f603141d481cd11da1ea442487d68063003c18d800501a60a4c18782bb0d460d5c0188a9e80d3003400a801900aa187418d8011052e4b4c2d389e504760c2427f827480bb003400a801900aa004414b85a7009203c403f860b00d216e4264838d1efa01cc34b8ac31ede45c419c805d061d01ce078800d002a006402a807f0636004414b92d30b4e024c03986b680ff169c06988a9050101a6006831b0022005414b801925a6169c0788069049201ce11d91ee80d3003c0068015003201540a885a7009244f480e86710cde45c43868709042a0d441a595088033005c0084015802200342d38049002e241c1358019018a3664125860305c241bc1c0928102ba0c2430b86150226005200cc00d010e11ea00acf7901923eac7ba4011801a0e7c1ad8da10b4e0124065917100220aec1bb867306d20c6c19a862f1f5e0b84483823a8023003c006839f06b63684304869d078211142d38049019645c418d870d002a01ac00c828b207a0a9c31794dd005a004440e89e5202608ec204854f07d610342618218803318e40f54015801a01240658139001e03c4006839f06b6368430484450142111c2bd8581051640f4153802d0022279411d84fd07b2241c159827300320cd2008c31b0d3a537441087a30caa07fca7b8f72801b004400a807f0c724ddc0068069019d00460088049002a1a7403f8215063653742d39455017e110c00580090c72082c251808300e608ca041c0f7025d01fe03f8083002e07aa041c01100920824013407f81060054008800d0b4e012417c823301960a3423c86551ee6003c0a882bb072e01fa041c00d001e396c0a84073903e43142a785c305dd018e1dc855905210056012800f22821b7c002830f01a60be406784cd063605441ab80628023003c00a801080db003c1534063801e0d340f2835c802b0054016800d0946169c024844f26ee52ac31c903d04d211e422180690442003c318815105164ddc34e82010636241ca8c83a700c6207405d832d0eda200c39482fb047a08e4347871b00da183c10b4069801e18c40a885c7070e241c19a80639cee0b447cd402581a60aea00ac02d001a169c00a80051c7a16242144015861e095c119800d002a034c8a08da10dd6003c0a885a7005a02fc0248211207a0a5c2e88c090cda08341ab83951bd63d6a00ac23300920054066801701490056a2a802c801b01cc12b80150d2e00342d38049004a148429185270576060c0d286b7203a00b4118806908f216240f7811b00c501a600a8073004a060c80e802d0a46148437a812308e1009600a86f500e6095c006804900d200b40458469010600941c0847122be09841c48697068a0aec35b811b0e15022e03481eb00e6005c1194069812e022c04680150c1601cc34b800d0b4e03c42338445088e024c0ba82bb203a01a499a8507030221ea04bc0150b4e10a2046c5a70b02)) (q (ReplayFast.packedGroup 6 0xbbc006831b009a0aec02e803b0c5e01140198024800f007401882bb000e149c18d86e70002128c01e82130076004401c865f0e160dcc02582ee80230004251803d0426201c8628012800f0c6c01e800104260bbc0108011006a008c00c8037008e053c0034035809a017200ec03d0082157400e803480830104386803d173a04b418d83b106ca00b201fc01f00861efc3ff8038806b010400f870d063605640b18035007d00760968000802300740084053874601b2028c2f10021013e008855100d9013640d806c80971e040364049aac601b2023ca9b00210116a61806c8087129400840399f8a01b201bd245002100d621e80108043164c008401f8976004200dc37900d9000601e8000802f16942ac831b002212eca824001802200e400d800101fe15d408784490b120dbc00b80210172020400f40218036000407f8575021e11242c4836f0092031c00fc38d0266071200dc01f0029005e00b800181da006c00040178022006c01a80168037007c0178014802f004400d8131003e0e6c1cc80170072020200dc01100920a2c09080c7006e01e400d859300420ae4021865f09d24d8a010c28b06c60dbc1dc865f0041010e008801f026a164c1d782b9283e197c3f0849f181a1ed41f4918905e2261a00dc01f00360e6a01bc01f006e006c1cd81650b42043c48380428037012406380c1005e063c1cc82ff003604fa021c01109760ebc021401f802200e400f404380ee37ea00fc04103b2000618d801f0001010601e85a1021d00de0088035897a0002010c011097a164c18d8d9d0fc6008440186270d1d00be076802f0b1204b41578036805f04b40768241006d000e001800080571b9448a400b80160624027402986e6009697187e310061f843ea854b0d1e1b6c32f86b90775000e00193d08043000c1d6401f8006010a00ec54b00d60c0ca0f84b90fc218cc3da90f3259d005e0c9801703ce006e2c4801c802f064c0ee401180060e82004c02b016100168bc830e800700f4004800305f20bdc11984a3009200441b385a70196001423c923f088a1a740e0831b05761b2c00b828b00da537440a88210f7e1e8c04294f72005005e0f582eb0765002600189070465000e010801700060114227847b003607b4318801100120b3419b83b71c8601843b2829a8037241c0014017808a012400b4003808a012400b8003011e0c5c1d48001001b00d41774003862e0aec024800d008a11ec0f0806d008a000c037886d05160d6c0088da10012111c22287190d3a0c6c14a801b202e5372006c049008a008400f831f000604c49d1800c803f046c56180db003e11ea00bc01708f5007e001806e803b0fec075849a802f000c0f5400980920d6c001865500dd001e0fb80b0800b001400481070b62093c0f8824d034a000c14b80170fae001c0b8401b939a0052007d0a5061d00260048005049e0934001800f0012005c0018005049a093c6598171001207c40d28297000f001c6b48d37046a32da007c0170fad00260048005049a093c001800da6d2035469c4009800a093c126800301de001400484eb042607c40d280070b6e16d49d2837700fe0e446cb4009801200340028233049a0694001801f00964ba441d85d124ae0872006c005046607c40d283110436015c10e4009800a08cc0018609001a0f9c15e80090016091410f821b00de176c12a94e90575003600282331022093c12681a500061acc1c3831b01620cd43178e7705ae3ca2003c41700c9001600d8007001e00143d9827f0ba609543768118800b003c002800c801f0c6c316800509460f0400780250d3a464c3f08013a71e0bba007c04100120c6c316800f000a000c483801d00ce02c415d86e7226e004a00ec9070c120a8427e80410d660e1c038401b800e000c00d804700dd006e057806f025611bc9dd40138542174410f9368800f0014001800b000e030403780a9014e0e0415d800d0dce2d1413f4007802e001a006c2bb001a034a007c00f000a0a34012400f8036003c00e801300960014001827f0f66468c27585d1054a4f4406085b30892039c0f5806f024e077c085821f0dce22a403984a1012214e41aa83428037012c236850104fd003e1468ff30006012c002800f054a11bc03781fd04aa19d42e98653052213ac1108bdf028a2acc17f81c92265001e001827d000d003e0258003001e11bc09587b3278202ba007c28d000601bc0fe82550ba6176c14040058006003c13e801b000e07ac057812d018e0dac002400d8c120c8c3d986b30019003e00b800f0e1a168400182f9025a04ac093836b0f6619cc1bb806f1b9a17442e98609043e3fcc880400f8e1a000c023804b002e0be409681250ce60ddc318890707423f1c7288e451e6a39fc32c82d7001d001e0f580af008e0162002c7d71ff6159a001d03d013e000c18b89070c1a013414886b30c1a0134148800300520014187906905c618c4003829700a201d46f68de7067e082c6ef400780061834026805b0521000e01e80cb000a009c105800300a60c3c1c1831b0c5e00bc1c580071d723b8419f82dd1dad014e02681f900a606042238055015604941ad4055809a18342c5805510d9014e18781f5005d000e013820b007a032c02681f9000606ec0e580e51ffd000e013803d019601340fc804f0006049c047886d027d) (q (ReplayFast.packedGroup 3 0x4386802d000600f4000831b005e043c002800f00ba013c1d84005803600aa001c5a10003009c145831b000618bc00082ef0052014a000c4a300020032001c031000e00f400185a10e1a544c09683b1007a1684a89812d0636043c1bb803e8007000c00a80050575000e004800b05de00f400180ed26c61d0c3f087d522b61a748c8831a8007007c001400b80120e6c3a187e10016005c4c3400b8e861f843da8021075e014428c845d063500260048015007a00440068303077206249d8895506160c6c0b3862f07da004c005839902ae0084726400b80160bfa009c30302f203a4a09401184260002003c01d000e) (ReplayFast.packedGroup 0 0x1005a000c00a80490635000638680008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31882 : (runProg 6 (evenMask 217) (s31882,get4 s31882 0) p31882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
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
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h23 h28 h30 h56 h64 h78 h80 h84 h87 h118 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s31882 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3828,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5001,Z883,Z883⟩,⟨Z1837,Z5618,Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6872,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,(R Z4186 u78 78),Z180,Z180⟩,⟨(R Z1142 u94 94),(R Z5131 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2018,Z5767,Z2018,Z2018⟩,⟨(R u56 Z2850 56),Z7285,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z354,Z4571,Z354,Z354⟩,⟨(R Z1384 u28 28),Z5250,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2199,Z6214,Z2199,Z2199⟩,⟨(R Z3235 u64 64),(R (R Z7390 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4844,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1584,(R (R Z5520 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2322 109),(R Z6548 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3561,Z7665,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),(R Z5048 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1877,Z5663,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R (R Z6929 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4374 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z5152 u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2048,(R Z5836 u124 124),Z2048,Z2048⟩,⟨Z2960,(R (R Z7313 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z385,Z4739,Z385,Z385⟩,⟨Z1411,Z5287,Z1411,Z1411⟩,⟨(R u107 Z2226 107),(R (R Z6266 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3326,(R Z7434 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4897,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1622 u87 87),(R (R (R Z5539 u23 23) u87 87) u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6694 u118 118),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3618,(R Z7708 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4006,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1063 u23 23),(R Z5089 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u45 Z1899 45),(R Z5699 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2686 49),(R Z7012 u118 118),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z276,(R (R Z4404 u23 23) u87 87),Z276,Z276⟩,⟨Z1293,(R Z5178 u78 78),Z1293,Z1293⟩,⟨(R u56 Z2065 56),Z6000,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u43 Z3009 43),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z429,(R (R Z4765 u78 78) u124 124),Z429,Z429⟩,⟨(R u30 Z1473 30),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u43 Z2243 43),Z6318,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3434,(R Z7523 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u45 Z625 45),(R (R Z4923 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,(R (R Z5560 u23 23) u87 87),Z1731,Z1731⟩,⟨(R (R Z2459 u16 16) u64 64),Z6779,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3683,Z7835,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4140 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1102,Z1102⟩,⟨Z1967,(R Z5729 u124 124),Z1967,Z1967⟩,⟨(R u56 Z2789 56),(R (R Z7183 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z309,Z4492,Z309,Z309⟩,⟨Z1337,(R (R Z5226 u23 23) u87 87),Z1337,Z1337⟩,⟨(R Z2099 u120 120),Z6102,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u45 Z3117 45),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z488,(R (R Z4818 u23 23) u87 87),Z488,Z488⟩,⟨(R u30 Z1527 30),(R Z5478 u124 124),(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R Z2294 u124 124),(R Z6454 u28 28),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3493,(R (R Z7593 u28 28) u118 118),Z3493,Z3493⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4971 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1779,Z5593,Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z6814 u118 118),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3842,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5012,Z927,Z927⟩,⟨Z1861,(R Z5629 u124 124),Z1861,Z1861⟩,⟨(R u113 Z2556 113),(R (R Z6901 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4198 u23 23) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1147 u94 94) u118 118),(R Z5137 u78 78),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z2026,Z5774,Z2026,Z2026⟩,⟨(R u56 Z2859 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,Z4592,Z360,Z360⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨Z2204,(R (R Z6234 u16 16) u80 80),Z2204,Z2204⟩,⟨(R u128 Z3246 128),(R Z7401 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4851,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1593 u23 23),(R (R Z5524 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2326 109),(R (R Z6556 u28 28) u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3579,Z7675,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z993 20),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1881,Z5667,Z1881,Z1881⟩,⟨(R u56 Z2633 56),(R Z6936 u28 28),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4380 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,(R Z5159 u78 78),Z1255,Z1255⟩,⟨(R u56 Z2052 56),(R Z5867 u124 124),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2978 126),(R (R Z7317 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z392,(R Z4748 u124 124),Z392,Z392⟩,⟨Z1445,Z5298,Z1445,Z1445⟩,⟨(R u107 Z2230 107),(R (R Z6276 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3375,(R Z7448 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z599,(R (R (R Z4907 u23 23) u78 78) u87 87),Z599,Z599⟩,⟨(R u30 Z1627 30),(R (R Z5544 u23 23) u87 87),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6732 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3635,(R (R Z7755 u28 28) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4048,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5095 u78 78),Z1076,Z1076⟩,⟨(R u109 Z1931 109),Z5709,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z286,(R (R (R Z4412 u23 23) u87 87) u124 124),Z286,Z286⟩,⟨Z1305,(R (R Z5191 u78 78) u124 124),Z1305,Z1305⟩,⟨(R u56 Z2069 56),(R (R Z6038 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u107 Z3041 107),(R (R Z7338 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R Z5440 u124 124),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z6332,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3451,Z7541,Z3451,Z3451⟩⟩,⟨⟨(R u109 Z657 109),(R Z4934 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,(R (R Z5566 u23 23) u87 87),Z1755,Z1755⟩,⟨(R Z2483 u80 80),Z6787,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3708⟩⟩,⟨⟨⟨Z139,(R Z4148 u78 78),Z139,Z139⟩,⟨(R u30 Z1106 30),(R Z5115 u78 78),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1973,Z5738,Z1973,Z1973⟩,⟨Z2827,(R Z7192 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z331,Z4526,Z331,Z331⟩,⟨Z1347,(R (R Z5230 u23 23) u87 87),Z1347,Z1347⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6114,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7371 u16 16) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z500,(R (R (R Z4823 u23 23) u87 87) u124 124),Z500,Z500⟩,⟨(R u30 Z1536 30),Z5489,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2309 45),Z6474,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3503,(R Z7628 u118 118),Z3503,Z3503⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4976 u23 23) u87 87) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1784,Z5599,Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z6825 u118 118),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3849,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z933 u84 84),(R Z5018 u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1866,(R Z5644 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2591 49),(R (R Z6918 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R u56 Z1217 56),(R Z5141 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2034,Z5791,Z2034,Z2034⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z369,Z4628,Z369,Z369⟩,⟨Z1394,Z5269,Z1394,Z1394⟩,⟨(R u43 Z2213 43),(R (R Z6246 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u128 (R u126 Z3306 126) 128),Z7408,(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4858,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1604,(R (R (R Z5529 u23 23) u87 87) u124 124),Z1604,Z1604⟩,⟨(R u45 Z2330 45),Z6610,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3602,Z7680,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1001 20),(R Z5064 u78 78),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1885,Z5679,Z1885,Z1885⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6959,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z261,(R (R Z4386 u23 23) u87 87),Z261,Z261⟩,⟨Z1278,(R Z5165 u78 78),Z1278,Z1278⟩,⟨Z2056,Z5970,Z2056,Z2056⟩,⟨(R u126 Z2990 126),(R (R (R Z7322 u16 16) u28 28) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5311 u124 124),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u107 Z2235 107),(R (R Z6284 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3395,Z7474,Z3395,Z3395⟩⟩,⟨⟨(R Z612 u80 80),(R Z4912 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u128 Z1660 128),(R (R Z5550 u23 23) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6765 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3649,(R (R Z7763 u28 28) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨(R Z1091 u87 87),(R Z5101 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1950,(R Z5714 u124 124),Z1950,Z1950⟩,⟨(R u113 Z2720 113),Z7164,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4420 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1313 30),Z5211,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2080,(R Z6064 u28 28),Z2080,Z2080⟩,⟨(R Z3047 u124 124),(R (R (R Z7343 u16 16) u28 28) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z466,(R (R Z4799 u23 23) u87 87),Z466,Z466⟩,⟨(R Z1516 u94 94),(R Z5451 u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2251 43),Z6356,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3460,Z7567,Z3460,Z3460⟩⟩,⟨⟨(R u109 Z664 109),Z4961,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R (R Z5572 u23 23) u87 87),Z1770,Z1770⟩,⟨(R u113 Z2506 113),(R Z6796 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4162 u78 78),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u30 Z1112 30),(R Z5119 u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1984,Z5753,Z1984,Z1984⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7223 u118 118),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z344,Z4552,Z344,Z344⟩,⟨(R Z1354 u94 94),Z5236,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6174,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3150 109),(R (R (R Z7379 u16 16) u80 80) u118 118),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z507 u78 78),Z4829,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5510 u23 23) u87 87),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2313 109),Z6482,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3517,(R Z7639 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4984,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1807,Z5607,Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R Z6842 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5031,Z982,Z982⟩,⟨Z1873,Z5655,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4370 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1221 56),(R Z5147 u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2043,(R Z5815 u124 124),Z2043,Z2043⟩,⟨(R u113 Z2937 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z379 u16 16),Z4708,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1407,Z5278,Z1407,Z1407⟩,⟨(R u43 Z2222 43),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3321,(R Z7424 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z565,Z4863,Z565,Z565⟩,⟨Z1614,(R (R Z5534 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u45 Z2336 45),Z6624,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3614,(R Z7691 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3980 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u20 Z1011 20) u28 28),(R Z5068 u78 78),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1889,(R Z5690 u124 124),Z1889,Z1889⟩,⟨(R (R Z2677 u84 84) u120 120),Z6977,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z270,(R (R Z4400 u23 23) u87 87),Z270,Z270⟩,⟨Z1284,(R Z5171 u78 78),Z1284,Z1284⟩,⟨Z2060,Z5984,Z2060,Z2060⟩,⟨Z2999,(R (R Z7327 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z405 u80 80),(R Z4759 u78 78),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u30 Z1467 30),(R (R Z5421 u23 23) u87 87),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2239 107),Z6304,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3415,(R Z7502 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z616 u80 80),(R Z4916 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5554 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,(R (R Z6773 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3671,Z7818,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4122 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u30 Z1097 30),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1962,(R Z5722 u124 124),Z1962,Z1962⟩,⟨(R u56 Z2746 56),(R (R Z7176 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z300,Z4468,Z300,Z300⟩,⟨(R u30 Z1325 30),(R (R Z5222 u23 23) u87 87),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2088,(R Z6086 u118 118),Z2088,Z2088⟩,⟨(R Z3076 u28 28),(R (R Z7351 u16 16) u80 80),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z477,(R (R Z4814 u23 23) u87 87),Z477,Z477⟩,⟨(R u30 Z1521 30),Z5463,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2272 107),(R Z6386 u118 118),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3465,(R Z7574 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z724,(R (R Z4967 u23 23) u87 87),Z724,Z724⟩,⟨Z1775,(R (R Z5580 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u113 Z2510 113),Z6803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3737⟩⟩,⟨⟨⟨Z172,(R Z4170 u78 78),Z172,Z172⟩,⟨Z1122,(R Z5126 u78 78),Z1122,Z1122⟩,⟨(R Z1994 u118 118),Z5760,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R u56 Z2843 56),(R Z7255 u28 28),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z350 u87 87),Z4563,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1359 u94 94),(R Z5244 u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2177,(R Z6196 u28 28),Z2177,Z2177⟩,⟨(R u126 (R (R Z3209 u94 94) u118 118) 126),(R (R Z7385 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u118 118) 126),(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩⟩,⟨⟨Z512,Z4837,Z512,Z512⟩,⟨Z1576,(R (R Z5514 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u109 Z2317 109),(R Z6518 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3553,(R (R Z7648 u28 28) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4991,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1827 107),Z5611,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),Z6863,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z894 20),Z5007,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1840,Z5620,Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R Z6874 u118 118),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,(R Z4188 u78 78),Z182,Z182⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z5132 u78 78),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z2020,Z5768,Z2020,Z2020⟩,⟨(R u56 Z2852 56),(R (R Z7293 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z356,Z4572,Z356,Z356⟩,⟨(R Z1385 u28 28),Z5251,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2201,(R Z6218 u118 118),Z2201,Z2201⟩,⟨(R Z3236 u64 64),(R (R (R Z7392 u16 16) u80 80) u118 118),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4846 u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1585,(R (R Z5521 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2323 109),(R Z6550 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3572,(R Z7669 u118 118),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),Z5050,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z5664,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4375 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5156 u78 78),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2049,(R Z5851 u124 124),Z2049,Z2049⟩,⟨Z2962,(R (R Z7314 u16 16) u80 80),Z2962,Z2962⟩⟩,⟨⟨Z386,Z4740,Z386,Z386⟩,⟨Z1412,(R Z5289 u124 124),Z1412,Z1412⟩,⟨(R u107 Z2227 107),(R (R Z6270 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3328,Z7442,Z3328,Z3328⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4902 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1623 u87 87),(R (R Z5541 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2360 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3619,Z7709,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4008,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1064 u23 23),(R Z5090 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u109 Z1918 109),Z5701,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z7022,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,(R (R (R Z4409 u23 23) u87 87) u124 124),Z277,Z277⟩,⟨Z1301,(R Z5182 u78 78),Z1301,Z1301⟩,⟨(R u56 Z2066 56),Z6006,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u43 Z3011 43),(R (R Z7335 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4767 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R Z5430 u23 23) u87 87),Z1492,Z1492⟩,⟨(R u43 Z2244 43),Z6320,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3436,(R Z7525 u28 28),Z3436,Z3436⟩⟩,⟨⟨(R u45 Z627 45),Z4924,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1742,(R (R Z5561 u23 23) u87 87),Z1742,Z1742⟩,⟨(R (R Z2460 u16 16) u64 64),Z6781,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3684,(R Z7837 u118 118),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4142 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u30 Z1103 30),(R (R (R Z5110 u23 23) u78 78) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1968,Z5731,Z1968,Z1968⟩,⟨(R u56 Z2792 56),(R (R (R Z7184 u16 16) u80 80) u118 118),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z318,Z4512,Z318,Z318⟩,⟨Z1341,(R (R Z5227 u23 23) u87 87),Z1341,Z1341⟩,⟨(R Z2100 u120 120),(R (R Z6106 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u45 Z3119 45),(R (R (R (R Z7358 u16 16) u28 28) u80 80) u118 118),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z489,(R (R Z4819 u23 23) u87 87),Z489,Z489⟩,⟨(R u30 Z1530 30),Z5481,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2299 45),(R Z6456 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3495,(R Z7608 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z750,(R (R Z4972 u23 23) u87 87),Z750,Z750⟩,⟨Z1780,(R Z5595 u124 124),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z6819 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3845,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z930 u84 84),Z5013,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1862,Z5633,Z1862,Z1862⟩,⟨(R u113 Z2557 113),Z6905,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4200 u23 23) u87 87),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1201,(R Z5138 u78 78),Z1201,Z1201⟩,⟨Z2028,Z5778,Z2028,Z2028⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z363,Z4596,Z363,Z363⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨Z2205,(R (R Z6236 u16 16) u80 80),Z2205,Z2205⟩,⟨Z3263,Z7403,Z3263,Z3263⟩⟩,⟨⟨(R u107 Z547 107),Z4852,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1599,(R (R Z5525 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2327 109),(R Z6560 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3591,Z7676,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z995 20),(R Z5060 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1882,(R Z5669 u124 124),Z1882,Z1882⟩,⟨(R u20 Z2637 20),Z6941,(R u20 Z2637 20),(R u20 Z2637 20)⟩⟩,⟨⟨Z244,(R (R Z4382 u23 23) u87 87),Z244,Z244⟩,⟨Z1267,(R Z5160 u78 78),Z1267,Z1267⟩,⟨Z2053,Z5958,Z2053,Z2053⟩,⟨(R u126 Z2979 126),(R (R Z7318 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z395,Z4750,Z395,Z395⟩,⟨Z1451,(R Z5300 u124 124),Z1451,Z1451⟩,⟨(R u107 Z2232 107),(R (R (R Z6278 u16 16) u80 80) u118 118),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3378,(R (R Z7449 u28 28) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z605,(R Z4908 u78 78),Z605,Z605⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5545 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6748 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3637,(R Z7756 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4052 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5096 u78 78),Z1077,Z1077⟩,⟨(R u109 Z1936 109),Z5710,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2700 49),(R (R Z7063 u16 16) u80 80),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z289,(R (R Z4417 u23 23) u87 87),Z289,Z289⟩,⟨Z1306,(R (R Z5208 u23 23) u87 87),Z1306,Z1306⟩,⟨Z2076,(R (R Z6040 u16 16) u80 80),Z2076,Z2076⟩,⟨(R u107 Z3042 107),(R (R (R Z7339 u16 16) u80 80) u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1513 u94 94),Z5442,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2248 43),(R Z6334 u118 118),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3452,Z7552,Z3452,Z3452⟩⟩,⟨⟨(R u109 Z659 109),Z4936,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,(R (R Z5567 u23 23) u87 87),Z1756,Z1756⟩,⟨(R u49 Z2491 49),Z6788,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3712⟩⟩,⟨⟨⟨Z141,(R Z4150 u78 78),Z141,Z141⟩,⟨Z1107,(R Z5116 u78 78),Z1107,Z1107⟩,⟨Z1976,(R Z5744 u124 124),Z1976,Z1976⟩,⟨Z2830,Z7197,Z2830,Z2830⟩⟩,⟨⟨Z333,Z4532,Z333,Z333⟩,⟨Z1348,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6130 u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7372 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z501,(R (R Z4825 u23 23) u87 87),Z501,Z501⟩,⟨(R u30 Z1540 30),(R Z5491 u124 124),(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2310 45),Z6476,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3506,(R Z7633 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4978 u23 23) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u43 Z1789 43),Z5601,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z934,Z5020,Z934,Z934⟩,⟨Z1867,Z5646,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4314 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1218 20),(R Z5142 u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2035,(R Z5793 u124 124),Z2035,Z2035⟩,⟨(R u49 Z2898 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z372,Z4645,Z372,Z372⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨(R u43 Z2214 43),(R (R Z6248 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7411,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R (R Z5531 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z6612,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3603,(R Z7682 u118 118),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1002 20),(R Z5065 u78 78),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1886,Z5682,Z1886,Z1886⟩,⟨(R u20 Z2648 20),Z6963,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨Z262,(R (R Z4388 u23 23) u87 87),Z262,Z262⟩,⟨Z1279,(R Z5166 u78 78),Z1279,Z1279⟩,⟨(R u56 Z2057 56),Z5972,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u126 Z2991 126),(R (R Z7324 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z402,(R Z4755 u78 78),Z402,Z402⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5418 u23 23) u87 87),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2236 107),Z6294,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3399,(R Z7479 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z613 u80 80),(R Z4913 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u128 Z1669 128),(R (R Z5551 u23 23) u87 87),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6766 u16 16) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3653,Z7809,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4092,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1093,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1093,Z1093⟩,⟨Z1955,Z5717,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4428,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1314 30),Z5217,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2082,Z6070,Z2082,Z2082⟩,⟨(R Z3073 u64 64),(R (R Z7345 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z471,(R Z4810 u124 124),Z471,Z471⟩,⟨(R Z1517 u94 94),Z5453,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2252 43),(R Z6362 u28 28),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3462,Z7571,Z3462,Z3462⟩⟩,⟨⟨(R Z665 u78 78),(R Z4963 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R (R (R Z5574 u23 23) u87 87) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3722⟩⟩,⟨⟨⟨Z159,(R Z4166 u78 78),Z159,Z159⟩,⟨(R u30 Z1113 30),(R Z5120 u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z1990 u118 118),Z5754,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7234 u118 118),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4560,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1355 u94 94),Z5238,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2155,Z6178,Z2155,Z2155⟩,⟨(R u109 Z3151 109),(R (R Z7381 u16 16) u80 80),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z508 u78 78),Z4831,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1572,(R (R Z5511 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u109 Z2314 109),(R Z6494 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3521,Z7640,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4986,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1815 107),Z5608,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6843 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R Z5033 u124 124),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1874,Z5658,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4371 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1241,(R Z5149 u78 78),Z1241,Z1241⟩,⟨Z2044,Z5818,Z2044,Z2044⟩,⟨Z2942,(R (R Z7308 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z380,(R Z4733 u78 78),Z380,Z380⟩,⟨Z1408,Z5280,Z1408,Z1408⟩,⟨(R u43 Z2223 43),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4873 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1617,(R (R Z5535 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2338 45),(R Z6674 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3615,(R Z7692 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3996 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u20 Z1014 20) u28 28),(R (R Z5070 u78 78) u124 124),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1890,Z5692,Z1890,Z1890⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z6978 u118 118),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z271,(R (R Z4401 u23 23) u87 87),Z271,Z271⟩,⟨Z1286,(R Z5173 u78 78),Z1286,Z1286⟩,⟨(R u56 Z2061 56),(R Z5990 u28 28),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u43 Z3002 43),(R (R (R Z7328 u16 16) u80 80) u118 118),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4760 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1468 30),(R (R Z5422 u23 23) u87 87),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2240 107),Z6306,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3418,Z7506,Z3418,Z3418⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4918 u78 78) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5556 u23 23) u87 87) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z6774 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3672,(R Z7819 u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1098,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1098,Z1098⟩,⟨Z1964,Z5724,Z1964,Z1964⟩,⟨(R u56 Z2750 56),(R (R Z7177 u16 16) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z302,Z4474,Z302,Z302⟩,⟨(R u30 Z1326 30),(R (R Z5223 u23 23) u87 87),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2090,(R Z6088 u118 118),Z2090,Z2090⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7354 u16 16) u28 28) u80 80),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z478,(R (R Z4815 u23 23) u87 87),Z478,Z478⟩,⟨(R u30 Z1522 30),Z5473,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2273 107),Z6390,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3467,Z7575,Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4968 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1776,(R (R (R Z5585 u23 23) u87 87) u124 124),Z1776,Z1776⟩,⟨(R u113 Z2511 113),Z6806,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩⟩,⟨⟨⟨Z174,(R Z4171 u78 78),Z174,Z174⟩,⟨Z1124,(R Z5127 u78 78),Z1124,Z1124⟩,⟨(R Z1995 u118 118),Z5761,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R u56 Z2844 56),Z7278,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z351 u87 87),Z4568,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1360,Z5246,Z1360,Z1360⟩,⟨Z2178,Z6204,Z2178,Z2178⟩,⟨Z3211,(R (R Z7386 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u43 Z519 43),Z4838,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1578,(R (R Z5515 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u109 Z2319 109),(R Z6538 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3557,(R Z7649 u28 28),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4992,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1828 107),Z5612,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),Z6869,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z908,(R Z5009 u124 124),Z908,Z908⟩,⟨Z1853,(R Z5622 u124 124),Z1853,Z1853⟩,⟨(R u113 Z2551 113),Z6875,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z4193,Z185,Z185⟩,⟨(R (R Z1145 u94 94) u118 118),(R Z5133 u78 78),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z2021,Z5769,Z2021,Z2021⟩,⟨(R u56 Z2853 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z357,Z4586,Z357,Z357⟩,⟨Z1387,Z5253,Z1387,Z1387⟩,⟨Z2202,Z6222,Z2202,Z2202⟩,⟨Z3237,(R (R (R Z7393 u16 16) u80 80) u118 118),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z531 43),Z4848,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1588,(R (R Z5522 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R Z6552 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3575,Z7673,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z990 20),(R Z5055 u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨Z2626,Z6933,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4376 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5157 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2050,(R Z5854 u124 124),Z2050,Z2050⟩,⟨(R Z2968 u62 62),(R (R Z7315 u16 16) u80 80),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z389,Z4743,Z389,Z389⟩,⟨Z1440,(R Z5295 u124 124),Z1440,Z1440⟩,⟨(R u107 Z2228 107),(R (R Z6272 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3339,(R Z7445 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z593,(R Z4904 u78 78),Z593,Z593⟩,⟨(R Z1624 u87 87),(R (R Z5542 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6721 u28 28),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3620,(R Z7743 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4012,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1065 u23 23),(R Z5093 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5706 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2692 49),Z7028,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z283,(R (R (R Z4410 u23 23) u87 87) u124 124),Z283,Z283⟩,⟨Z1302,(R (R Z5184 u78 78) u124 124),Z1302,Z1302⟩,⟨Z2067,Z6010,Z2067,Z2067⟩,⟨(R u43 Z3018 43),(R (R Z7336 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4770 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1503,Z5432,Z1503,Z1503⟩,⟨(R u43 Z2245 43),Z6322,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3437,(R Z7526 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u45 Z628 45),Z4927,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1748,(R (R (R Z5563 u23 23) u87 87) u124 124),Z1748,Z1748⟩,⟨(R u128 Z2475 128),(R Z6783 u28 28),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3688,(R Z7838 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4144 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u30 Z1104 30),(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1969,(R Z5735 u124 124),Z1969,Z1969⟩,⟨(R u56 Z2793 56),(R (R Z7185 u16 16) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z328,Z4520,Z328,Z328⟩,⟨Z1342,(R (R Z5228 u23 23) u87 87),Z1342,Z1342⟩,⟨(R Z2101 u120 120),(R (R Z6108 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3121 45),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z495,(R (R Z4820 u23 23) u87 87),Z495,Z495⟩,⟨(R u30 Z1531 30),Z5483,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2300 45),Z6462,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3496,(R Z7619 u118 118),Z3496,Z3496⟩⟩,⟨⟨Z764,(R (R Z4973 u23 23) u87 87),Z764,Z764⟩,⟨Z1781,Z5597,Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z6823,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z931 u84 84),Z5014,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1863,(R Z5635 u124 124),Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z6911,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4202,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z1212 20),(R Z5139 u78 78),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2029,(R Z5787 u124 124),Z2029,Z2029⟩,⟨(R (R u56 Z2862 56) u64 64),(R (R Z7299 u16 16) u80 80),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z365,Z4620,Z365,Z365⟩,⟨Z1391,Z5263,Z1391,Z1391⟩,⟨Z2206,(R (R Z6240 u16 16) u80 80),Z2206,Z2206⟩,⟨(R u128 (R u126 Z3293 126) 128),Z7405,(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4854,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1601,(R (R Z5526 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z6562 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3598,(R Z7678 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z996 20),(R Z5061 u78 78),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1883,Z5671,Z1883,Z1883⟩,⟨(R u56 Z2645 56),(R Z6942 u118 118),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z247,(R (R Z4383 u23 23) u87 87),Z247,Z247⟩,⟨Z1275,(R (R Z5162 u78 78) u124 124),Z1275,Z1275⟩,⟨Z2054,Z5962,Z2054,Z2054⟩,⟨Z2982,(R (R Z7320 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z398,(R Z4751 u78 78),Z398,Z398⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5304 u124 124),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u107 Z2233 107),(R (R (R Z6280 u16 16) u80 80) u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3392,(R Z7451 u28 28),Z3392,Z3392⟩⟩,⟨⟨Z607,(R Z4909 u78 78),Z607,Z607⟩,⟨Z1656,(R (R Z5546 u23 23) u87 87),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6758,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3639,(R (R Z7759 u28 28) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4068 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1089 u87 87),(R Z5097 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1939,Z5711,Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z7065 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z292,(R (R Z4418 u23 23) u87 87),Z292,Z292⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨Z2077,Z6044,Z2077,Z2077⟩,⟨(R u107 Z3044 107),(R (R Z7340 u16 16) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z455,(R Z4781 u124 124),Z455,Z455⟩,⟨(R Z1514 u94 94),Z5443,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2249 43),(R Z6336 u118 118),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3454,(R Z7557 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4952 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1768,(R (R (R Z5569 u23 23) u87 87) u124 124),Z1768,Z1768⟩,⟨(R u49 Z2499 49),Z6790,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u20 Z151 20),(R Z4152 u78 78),(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u30 Z1109 30),(R Z5117 u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1980,Z5746,Z1980,Z1980⟩,⟨(R Z2834 u120 120),Z7200,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z335,Z4536,Z335,Z335⟩,⟨Z1349,(R (R Z5234 u23 23) u87 87),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6132 u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7377 u16 16) u80 80),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z505,Z4826,Z505,Z505⟩,⟨(R (R u30 Z1541 30) u62 62),(R Z5507 u124 124),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2311 45),(R Z6478 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3512,Z7635,Z3512,Z3512⟩⟩,⟨⟨(R Z775 u80 80),Z4980,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1792 43),Z5603,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),Z6834,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z936,Z5024,Z936,Z936⟩,⟨Z1869,(R Z5651 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4365,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u20 Z1219 20) 56),(R Z5143 u78 78),(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2038,Z5797,Z2038,Z2038⟩,⟨(R u49 Z2902 49),(R (R (R Z7303 u16 16) u80 80) u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4648,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1397,Z5272,Z1397,Z1397⟩,⟨(R u43 Z2216 43),(R (R Z6250 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3318,Z7418,Z3318,Z3318⟩⟩,⟨⟨(R u107 Z557 107),Z4860,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1610,(R (R Z5532 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2333 45),(R Z6616 u118 118),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3609,(R Z7683 u118 118),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1005 20),(R Z5066 u78 78),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1887,(R Z5684 u124 124),Z1887,Z1887⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6967 u118 118),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z267,(R (R Z4392 u23 23) u87 87),Z267,Z267⟩,⟨Z1281,(R Z5167 u78 78),Z1281,Z1281⟩,⟨Z2058,Z5976,Z2058,Z2058⟩,⟨Z2992,(R (R Z7325 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R Z403 u80 80),(R Z4756 u78 78),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1465 u84 84) u124 124),(R (R Z5419 u23 23) u87 87),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3401,Z7480,Z3401,Z3401⟩⟩,⟨⟨(R Z614 u80 80),(R Z4914 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5552 u23 23) u87 87),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6767 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3654,(R Z7813 u118 118),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1094 u87 87),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1956,Z5718,Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4432,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1317,(R Z5219 u124 124),Z1317,Z1317⟩,⟨Z2084,Z6072,Z2084,Z2084⟩,⟨(R (R Z3074 u28 28) u64 64),(R (R Z7347 u16 16) u80 80),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z472,Z4812,Z472,Z472⟩,⟨Z1518,Z5459,Z1518,Z1518⟩,⟨(R u107 Z2269 107),(R Z6364 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3463,Z7572,Z3463,Z3463⟩⟩,⟨⟨(R u30 Z688 30),Z4965,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1772,(R (R Z5576 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4168 u78 78),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1114,(R Z5122 u78 78),Z1114,Z1114⟩,⟨Z1991,Z5755,Z1991,Z1991⟩,⟨(R (R Z2838 u87 87) u120 120),Z7246,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z348,Z4561,Z348,Z348⟩,⟨(R Z1356 u94 94),Z5240,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2175,Z6190,Z2175,Z2175⟩,⟨(R u128 (R u126 Z3185 126) 128),(R (R Z7383 u16 16) u80 80),(R u128 (R u126 Z3185 126) 128),(R u128 (R u126 Z3185 126) 128)⟩⟩,⟨⟨(R Z510 u78 78),Z4833,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1573,(R (R Z5512 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z6504,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3522,(R Z7646 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4988 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1818 107),Z5609,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R Z6844 u28 28) u118 118),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z984 u84 84) u87 87),Z5042,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1875,(R Z5660 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4372 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1248 u84 84) u87 87),(R Z5150 u78 78),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z2046,Z5823,Z2046,Z2046⟩,⟨Z2946,(R (R Z7309 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z382,Z4734,Z382,Z382⟩,⟨Z1409,(R Z5282 u124 124),Z1409,Z1409⟩,⟨(R u43 Z2224 43),(R (R Z6262 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3324,Z7429,Z3324,Z3324⟩⟩,⟨⟨(R Z587 u16 16),Z4884,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1619 u87 87),(R (R Z5536 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),Z6678,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3616,(R (R Z7693 u28 28) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z5072 u78 78),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R u45 Z1892 45),Z5693,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6980,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z272,(R (R Z4402 u23 23) u87 87),Z272,Z272⟩,⟨Z1287,(R (R Z5175 u78 78) u124 124),Z1287,Z1287⟩,⟨(R u56 Z2063 56),(R Z5992 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u43 Z3005 43),(R (R Z7330 u16 16) u80 80),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4761 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1470 30),(R (R Z5424 u23 23) u87 87),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u107 Z2241 107),(R Z6310 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3432,Z7507,Z3432,Z3432⟩⟩,⟨⟨Z618,(R Z4920 u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5558 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2457 u16 16),(R (R (R Z6775 u16 16) u80 80) u118 118),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3675,(R Z7833 u118 118),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1099,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R Z2759 u62 62),(R (R (R Z7178 u16 16) u28 28) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z305,Z4476,Z305,Z305⟩,⟨Z1335,(R (R Z5224 u23 23) u87 87),Z1335,Z1335⟩,⟨Z2093,Z6090,Z2093,Z2093⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7355 u16 16) u28 28) u80 80),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z480,(R (R Z4816 u23 23) u87 87),Z480,Z480⟩,⟨(R u30 Z1524 30),Z5474,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2275 107),(R Z6412 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3488,Z7576,Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4969 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1777,Z5587,Z1777,Z1777⟩,⟨(R u113 Z2512 113),Z6812,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩⟩,⟨⟨⟨Z176,(R (R Z4178 u78 78) u124 124),Z176,Z176⟩,⟨Z1127,(R Z5128 u78 78),Z1127,Z1127⟩,⟨Z1996,Z5762,Z1996,Z1996⟩,⟨(R u56 Z2846 56),(R Z7279 u118 118),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4569,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1382 u28 28),Z5247,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2195,Z6206,Z2195,Z2195⟩,⟨(R Z3232 u64 64),(R (R (R Z7388 u16 16) u80 80) u118 118),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4839,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1579,(R (R Z5516 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u109 Z2320 109),(R Z6542 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3559,Z7661,Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4997,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1830 107),(R Z5614 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6870 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3831,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5011,Z926,Z926⟩,⟨Z1858,Z5624,Z1858,Z1858⟩,⟨(R u113 Z2552 113),(R (R Z6885 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4195,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R Z5135 u78 78) u124 124),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z2022,Z5773,Z2022,Z2022⟩,⟨(R u56 Z2856 56),(R (R Z7295 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z359,Z4588,Z359,Z359⟩,⟨Z1388,(R Z5255 u124 124),Z1388,Z1388⟩,⟨Z2203,Z6226,Z2203,Z2203⟩,⟨(R u128 Z3244 128),Z7399,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4849,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1591,(R (R Z5523 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2325 109),(R (R Z6554 u28 28) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3578,(R Z7674 u118 118),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z35,Z3875,Z35,Z35⟩,⟨(R u20 Z992 20),(R Z5058 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1880,Z5666,Z1880,Z1880⟩,⟨Z2628,Z6934,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4378 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨Z2051,Z5856,Z2051,Z2051⟩,⟨(R Z2971 u62 62),(R (R (R Z7316 u16 16) u80 80) u118 118),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z391,Z4746,Z391,Z391⟩,⟨Z1442,Z5297,Z1442,Z1442⟩,⟨(R u107 Z2229 107),(R (R Z6274 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3372,(R Z7447 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z594,(R Z4906 u78 78),Z594,Z594⟩,⟨Z1625,(R (R Z5543 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6725,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3632,(R Z7754 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,(R Z5094 u78 78),Z1067,Z1067⟩,⟨(R u109 Z1925 109),Z5708,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2693 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z285,(R (R (R Z4411 u23 23) u87 87) u124 124),Z285,Z285⟩,⟨Z1304,(R Z5186 u78 78),Z1304,Z1304⟩,⟨(R u56 Z2068 56),Z6012,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u107 Z3037 107),(R (R Z7337 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4771,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1509,Z5438,Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6330,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3439,(R (R Z7527 u28 28) u118 118),Z3439,Z3439⟩⟩,⟨⟨(R u45 Z634 45),Z4932,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,(R (R Z5565 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u128 Z2478 128),Z6785,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3707,(R Z7843 u118 118),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4146 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1105,Z1105⟩,⟨Z1970,Z5737,Z1970,Z1970⟩,⟨(R u56 Z2795 56),Z7191,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z330,Z4524,Z330,Z330⟩,⟨Z1343,(R (R Z5229 u23 23) u87 87),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6110,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z499,(R (R Z4821 u23 23) u87 87),Z499,Z499⟩,⟨(R u30 Z1533 30),Z5487,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2301 45),Z6464,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3501,(R Z7623 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4974 u23 23) u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1782,Z5598,Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6824,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3848,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z932 u84 84),Z5015,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1864,Z5638,Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z193 u84 84),Z4204,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u56 (R u20 Z1214 20) 56),(R Z5140 u78 78),(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨Z2032,Z5789,Z2032,Z2032⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7300 u16 16) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z366,Z4624,Z366,Z366⟩,⟨Z1393,(R Z5265 u124 124),Z1393,Z1393⟩,⟨(R u43 Z2212 43),(R (R Z6242 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 (R u126 Z3294 126) 128),Z7406,(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4856 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1602,(R (R Z5527 u23 23) u87 87),Z1602,Z1602⟩,⟨Z2329,Z6604,Z2329,Z2329⟩,⟨Z3601,Z7679,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z999 20),(R Z5062 u78 78),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1884,(R Z5677 u124 124),Z1884,Z1884⟩,⟨(R u56 (R u20 Z2646 20) 56),(R Z6949 u28 28),(R u56 (R u20 Z2646 20) 56),(R u56 (R u20 Z2646 20) 56)⟩⟩,⟨⟨Z258,(R (R Z4384 u23 23) u87 87),Z258,Z258⟩,⟨Z1276,(R Z5164 u78 78),Z1276,Z1276⟩,⟨(R u56 Z2055 56),(R (R Z5966 u16 16) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2989 126),(R (R Z7321 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4753 u78 78),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1462 u124 124),Z5306,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u107 Z2234 107),(R (R Z6282 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3394,Z7463,Z3394,Z3394⟩⟩,⟨⟨Z611,(R Z4910 u78 78),Z611,Z611⟩,⟨(R u128 Z1658 128),(R (R (R Z5548 u23 23) u87 87) u124 124),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3644,(R Z7760 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,⟨(R Z1090 u87 87),(R (R Z5099 u78 78) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1943,Z5712,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7149,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4419 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 Z1312 30),Z5210,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2079,(R Z6062 u28 28),Z2079,Z2079⟩,⟨(R u107 Z3045 107),(R (R Z7341 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z459,Z4783,Z459,Z459⟩,⟨(R Z1515 u94 94),Z5449,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2250 43),Z6340,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3458,Z7558,Z3458,Z3458⟩⟩,⟨⟨(R u109 Z663 109),Z4955,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1769,(R (R Z5571 u23 23) u87 87),Z1769,Z1769⟩,⟨(R u49 Z2505 49),Z6794,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3716⟩⟩,⟨⟨⟨Z152,(R Z4160 u78 78),Z152,Z152⟩,⟨(R u30 Z1110 30),(R Z5118 u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1982,(R Z5751 u124 124),Z1982,Z1982⟩,⟨(R (R Z2835 u87 87) u120 120),Z7215,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z341,Z4550,Z341,Z341⟩,⟨Z1353,Z5235,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6170 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3147 109),(R (R Z7378 u16 16) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4827,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5509 u23 23) u87 87),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2312 45),(R Z6480 u118 118),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3515,Z7637,Z3515,Z3515⟩⟩,⟨⟨Z776,Z4981,Z776,Z776⟩,⟨(R u43 Z1793 43),(R Z5605 u124 124),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,(R Z6840 u28 28),Z2522,Z2522⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z962 u23 23),Z5028,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1870,Z5653,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4369 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u20 Z1220 20) 56),(R (R Z5145 u78 78) u124 124),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2041,(R Z5808 u124 124),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4692,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1401,Z5277,Z1401,Z1401⟩,⟨(R u43 Z2218 43),(R (R Z6252 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3319,(R Z7419 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u107 Z558 107),Z4861,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1611,(R (R Z5533 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u45 Z2334 45),Z6620,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3613,(R Z7689 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1008 20),(R Z5067 u78 78),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1888,Z5686,Z1888,Z1888⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6975,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z268,(R (R Z4396 u23 23) u87 87),Z268,Z268⟩,⟨Z1283,(R (R Z5169 u78 78) u124 124),Z1283,Z1283⟩,⟨(R u56 Z2059 56),Z5982,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R Z2996 u124 124),(R (R Z7326 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4757 u78 78),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1466,(R (R Z5420 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u107 Z2238 107),Z6302,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3412,Z7481,Z3412,Z3412⟩⟩,⟨⟨Z615,(R Z4915 u78 78),Z615,Z615⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5553 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6769 u16 16) u28 28) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3656,Z7815,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1095,Z1095⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨(R Z2731 u118 118),(R (R Z7175 u16 16) u80 80),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z299 u78 78),Z4440,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1324 30),Z5221,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2086,Z6082,Z2086,Z2086⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7348 u16 16) u80 80),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z475,(R (R Z4813 u23 23) u87 87),Z475,Z475⟩,⟨(R u30 Z1520 30),(R Z5461 u124 124),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2270 107),Z6372,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3464,Z7573,Z3464,Z3464⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4966 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4169 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u30 Z1115 30),(R (R Z5124 u78 78) u124 124),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z1993 u118 118),Z5756,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R u56 Z2841 56),(R Z7252 u28 28),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z349 u87 87),Z4562,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1358 u94 94),Z5242,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2176,(R Z6194 u28 28),Z2176,Z2176⟩,⟨(R u128 (R u126 Z3196 126) 128),(R (R (R Z7384 u16 16) u80 80) u118 118),(R u128 (R u126 Z3196 126) 128),(R u128 (R u126 Z3196 126) 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4835 u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1575,(R (R Z5513 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u109 Z2316 109),Z6514,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3524,(R Z7647 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4990,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1819 107),Z5610,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),Z6858,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R Z5044 u124 124),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1876,Z5662,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R (R Z6928 u16 16) u80 80) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4373 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z5151 u78 78),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z2047,(R Z5829 u124 124),Z2047,Z2047⟩,⟨Z2949,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2949,Z2949⟩⟩,⟨⟨Z383,(R (R Z4737 u23 23) u87 87),Z383,Z383⟩,⟨Z1410,Z5284,Z1410,Z1410⟩,⟨(R u43 Z2225 43),(R (R Z6264 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3325,(R Z7430 u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4895 u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1620 u87 87),(R (R Z5537 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),(R Z6690 u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3617,(R Z7695 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4004,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1042,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨(R u45 Z1898 45),Z5697,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R Z6996 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z273,(R (R Z4403 u23 23) u87 87),Z273,Z273⟩,⟨Z1292,(R Z5177 u78 78),Z1292,Z1292⟩,⟨Z2064,Z5998,Z2064,Z2064⟩,⟨(R u43 Z3007 43),(R (R Z7332 u16 16) u80 80),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4763 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1471 30),(R (R Z5426 u23 23) u87 87),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨Z2242,(R Z6312 u28 28),Z2242,Z2242⟩,⟨Z3433,(R Z7512 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u45 Z622 45),Z4922,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5559 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6776 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3680,Z7834,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u30 Z1100 30),(R (R (R Z5108 u23 23) u78 78) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1966,Z5727,Z1966,Z1966⟩,⟨Z2787,(R (R Z7182 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z307,Z4484,Z307,Z307⟩,⟨Z1336,(R (R Z5225 u23 23) u87 87),Z1336,Z1336⟩,⟨(R Z2096 u120 120),Z6092,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3105,(R (R (R Z7356 u16 16) u28 28) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z484,(R (R Z4817 u23 23) u87 87),Z484,Z484⟩,⟨(R u30 Z1525 30),Z5476,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u107 Z2277 107),Z6420,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3491,(R Z7592 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4970 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1778,Z5588,Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z6813,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩⟩,⟨⟨⟨Z178,(R (R Z4180 u78 78) u124 124),Z178,Z178⟩,⟨Z1133,(R Z5130 u78 78),Z1133,Z1133⟩,⟨Z2017,Z5763,Z2017,Z2017⟩,⟨(R u56 Z2847 56),Z7284,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z353,Z4570,Z353,Z353⟩,⟨(R Z1383 u28 28),Z5249,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2197,Z6210,Z2197,Z2197⟩,⟨(R Z3234 u64 64),(R (R Z7389 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z522 43),Z4840,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1582,(R (R (R Z5518 u23 23) u87 87) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R Z6546 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3560,Z7662,Z3560,Z3560⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4999 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,Z5616,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6871,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31882 ok31882)
