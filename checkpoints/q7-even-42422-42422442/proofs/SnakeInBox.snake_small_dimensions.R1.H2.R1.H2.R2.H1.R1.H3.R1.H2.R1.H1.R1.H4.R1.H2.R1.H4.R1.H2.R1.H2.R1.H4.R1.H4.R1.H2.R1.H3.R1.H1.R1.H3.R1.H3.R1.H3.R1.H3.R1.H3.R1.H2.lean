import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s43861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 107215270101046) (lf 1302559) (lf 1302559)) (node (lf 8560262142083443769480) (lf 1080950780041494558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740205143286557491204) (lf 3457357) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416508041) (lf 927851487487967304) (lf 12416508041) (lf 12416508041)) (node (lf 44535523123217) (lf 1144016572148334646) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057873069) (lf 7674674271766769500168) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416606357) (lf 927843787484020752) (lf 12416606357) (lf 12416606357)) (node (lf 680007) (lf 1080973874617516104) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 1153051256509267982) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268876933) (lf 900827138058944536) (lf 10268876933) (lf 10268876933)) (node (lf 565315) (lf 102264782913560) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 1004417075240370184) (lf 14832804045) (lf 14832804045)) (node (lf 69827243663423) (lf 936838887815643172) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 123705863954585) (lf 12886425763) (lf 123705863954585) (lf 123705863954585)) (node (lf 59928820162629) (lf 116560716202068) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927463) (lf 122609505796144) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774955) (lf 1144027568137027662) (lf 12550774955) (lf 12550774955)) (node (lf 132505178595533) (lf 927841586850152502) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 720654015100207116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 26939175854093) (lf 3473791) (lf 26939175854093) (lf 26939175854093)) (node (lf 34638441930791) (lf 8265042144118633463824) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023647) (lf 116561118429268) (lf 2023647) (lf 2023647)) (node (lf 7852679253) (lf 1153055654958497812) (lf 7852679253) (lf 7852679253))) (node (node (lf 12282175639) (lf 878301993499017246) (lf 12282175639) (lf 12282175639)) (node (lf 125908377215173) (lf 954846691940007960) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 1044957718492545036) (lf 123709890961569) (lf 123709890961569)) (node (lf 141304358904001) (lf 140750642249776) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 12483231811) (lf 417827) (lf 417827)) (node (lf 130306960629901) (lf 1008916279237279816) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196226605860044900) (lf 1062963868517163088) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 129753983254668) (lf 864774701002719248) (lf 129753983254668) (lf 129753983254668)) (node (lf 132505178546321) (lf 12886425720) (lf 132505178546321) (lf 132505178546321)) (node (lf 17114718443) (lf 828739301008605196) (lf 17114718443) (lf 17114718443))) (node (node (lf 114908697059465) (lf 102264245346320) (lf 114908697059465) (lf 114908697059465)) (node (lf 66524279136281) (lf 6715326495137909162008) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901657) (lf 7822347340931912024140) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 17181179952) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028832560988168) (lf 100067101294627) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13490512007) (lf 864791194616905758) (lf 13490512007) (lf 13490512007)) (node (lf 876647) (lf 122605479002132) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 1153051259327840312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 10134560903) (lf 10134560903)) (node (lf 15369347237) (lf 116561118781524) (lf 15369347237) (lf 15369347237)) (node (lf 131405666967695) (lf 116559776251988) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960235) (lf 1152998479547695112) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891648401546) (lf 3211631) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 918828891647868944) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 113262180892750) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 1153055654421626892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 711652306357305368) (lf 10134659219) (lf 10134659219)) (node (lf 137451504287914) (lf 1080958478770372632) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827037) (lf 1080980466855444564) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 1044949473497514064) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 123156846370912) (lf 253979) (lf 253979)) (node (lf 99135164195684672269221896) (lf 927847086958428190) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 17181179987) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 8707908152260916215888) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 10551960982613777367054) (lf 954863187500105782) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7181279307) (lf 900819992575541302) (lf 7181279307) (lf 7181279307)) (node (lf 15906676901) (lf 1004410480452206634) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778631) (lf 3408207) (lf 10268778631) (lf 10268778631)) (node (lf 15637880997) (lf 109964249989192) (lf 15637880997) (lf 15637880997)) (node (lf 53331750395977) (lf 954868686333313078) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 1044909887320473608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443138197) (lf 102264246042640) (lf 16443138197) (lf 16443138197)) (node (lf 974919) (lf 954875284074168396) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 936836693356052500) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 954870333587488792) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1630403) (lf 927847086555775000) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 1071979315988381704) (lf 778319) (lf 778319)) (node (lf 14093884496544365527102) (lf 1153049058962374692) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 109964250529864) (lf 106113677861009) (lf 106113677861009)) (node (lf 12249124497688531386436) (lf 139650460385406) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577847527) (lf 130856849883184) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 129205167038635) (lf 116561319755860) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858284177) (lf 9371900852629469298742) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503521126143666995278) (lf 87970325856268) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398543) (lf 107214597963811) (lf 44533509398543) (lf 44533509398543)) (node (lf 34638307581975) (lf 8265060158517142978576) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023575) (lf 1144037463540351072) (lf 2023575) (lf 2023575)) (node (lf 13724918087124272316500) (lf 140748495519780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282224791) (lf 107214867251230) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172896167502018) (lf 819749700785061918) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345441489) (lf 140752454778892) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291786944) (lf 140751447654448) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 11074117765) (lf 11074117765)) (node (lf 1466531) (lf 139650460008515) (lf 1466531) (lf 1466531)) (node (lf 8707854109071898132620) (lf 927853684967718988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638257865) (lf 140751447679056) (lf 15638257865) (lf 15638257865))) (node (node (lf 5167489029) (lf 3309923) (lf 5167489029) (lf 5167489029)) (node (lf 16040386703) (lf 6715326490739862650896) (lf 16040386703) (lf 16040386703)) (node (lf 8855378520966094717072) (lf 1008916280176803912) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 8707691942095406694412) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817677) (lf 105562780229648) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515703) (lf 7822131139562495524888) (lf 1515703) (lf 1515703)) (node (lf 15101272265) (lf 8855392030659290234956) (lf 15101272265) (lf 15101272265)) (node (lf 1144050111280365750) (lf 1044936279357980728) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 101715631349911) (lf 12483657763) (lf 101715631349911) (lf 101715631349911)) (node (lf 1646665) (lf 9371765731446508404766) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 122606553661476) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 140750642249790) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 1324114368157466630) (lf 123158188548192) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8781650092566125297862) (lf 1144037462198173792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846282987) (lf 87970057420808) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204107) (lf 3441009) (lf 17043571204107) (lf 17043571204107)) (node (lf 1378164161560985618) (lf 1080958478233501712) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 102762974708232082422267924) (lf 116560715776084) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488242360368) (lf 1098966279539032078) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013756563) (lf 107213927677976) (lf 12013756563) (lf 12013756563)) (node (lf 1126002723126591642) (lf 864791194214252568) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 1004379691844468744) (lf 1810587) (lf 1810587)) (node (lf 8523833451) (lf 140751448309840) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080595979) (lf 131954482970736) (lf 2080595979) (lf 2080595979)) (node (lf 114912455614661) (lf 105563720450078) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876069) (lf 122606552743972) (lf 1876069) (lf 1876069)) (node (lf 3391763) (lf 8781713142954398154832) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 88521357582479) (lf 1080963977066709046) (lf 88521357582479) (lf 88521357582479)) (node (lf 15772262603) (lf 1008906383632629814) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 1099000916034355242) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3539279) (lf 9731907717) (lf 9731907717)) (node (lf 127555698213028) (lf 954875284275494988) (lf 127555698213028) (lf 127555698213028)) (node (lf 53331750395921) (lf 1144019870683217974) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218401956012) (lf 8560226073697495678984) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892706443) (lf 3391869) (lf 13892706443) (lf 13892706443)) (node (lf 134152768077988) (lf 927847086018904080) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827033) (lf 1144026468424073292) (lf 1827033) (lf 1827033)) (node (lf 16846332147) (lf 7674674278363839266836) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 1144021517937393688) (lf 1677910023) (lf 1677910023)) (node (lf 55530505183301) (lf 105563317796888) (lf 55530505183301) (lf 55530505183301)) (node (lf 1827023) (lf 87970326142988) (lf 1827023) (lf 1827023)) (node (lf 141304358985967) (lf 828755793683021866) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 864779649745617040) (lf 116560716128340) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12249124497688531337228) (lf 116561118855252) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15503777959) (lf 936849883133509688) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3318163) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 1144037463741677664) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556937) (lf 9372026953419035902006) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175194347) (lf 1044923083876270092) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 711647908310794256) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730988573316399126) (lf 8855364976076177129488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973385289) (lf 7822338331533634011208) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 936842191719497770) (lf 2023543) (lf 2023543))) (node (node (lf 13745439023113) (lf 918841536971112478) (lf 13745439023113) (lf 13745439023113)) (node (lf 8412670172895966150788) (lf 918828892587393054) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191888) (lf 122605076348942) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141303352131776) (lf 1071986461069115440) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221798021) (lf 3162431) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069256880132) (lf 109964048269379) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028331806735) (lf 112161729740876) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080992019110461640) (lf 1071986468652433516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3228009) (lf 112711552835723) (lf 112711552835723)) (node (lf 15973302414) (lf 7822131135164449013776) (lf 15973302414) (lf 15973302414)) (node (lf 696403) (lf 927853685907243084) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 8560226075896518934540) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936828446616682632) (lf 900827137522073616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12416639129) (lf 819749700382408728) (lf 12416639129) (lf 12416639129)) (node (lf 1007711) (lf 8265096221399022469198) (lf 1007711) (lf 1007711)) (node (lf 66527500640313) (lf 107762877497406) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 119309428072601) (lf 12886310947) (lf 119309428072601) (lf 119309428072601)) (node (lf 57729796874311) (lf 927843788423544862) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876131) (lf 107762877620292) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 140753058463806) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 1892519) (lf 131954483134576) (lf 1892519) (lf 1892519)) (node (lf 8781650092016033906830) (lf 105565600006198) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224444023324234301610) (lf 1062937482117349384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789811215) (lf 3359091) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550824083) (lf 864791193677381648) (lf 12550824083) (lf 12550824083)) (node (lf 8117540287063797563540) (lf 1144037463137697888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107217) (lf 140747018207246) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5704425491) (lf 102264782217240) (lf 5704425491) (lf 5704425491)) (node (lf 141300197695649) (lf 9371765728147973521432) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056403) (lf 1004396184519131144) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 140753058922600) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 13087637624) (lf 12550627475) (lf 12550627475)) (node (lf 114912455598217) (lf 900806794946347038) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 1044957720103157796) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 8781713156148537688168) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 999887088878010510) (lf 1144014369366392867) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8634004080183119200394) (lf 12886425772) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927751) (lf 14965784624) (lf 7449927751) (lf 7449927751))) (node (node (lf 10268844169) (lf 3473749) (lf 10268844169) (lf 10268844169)) (node (lf 163830118498314) (lf 1144026468625399884) (lf 163830118498314) (lf 163830118498314)) (node (lf 62127843385361) (lf 8855355989767643299894) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826572574827) (lf 1153035862943596552) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13892837519) (lf 3359103) (lf 13892837519) (lf 13892837519)) (node (lf 1499191) (lf 105562780925968) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 113262583545934) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 1153035863748902932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 107213927727134) (lf 3691241495) (lf 3691241495)) (node (lf 97926681115941660810297348) (lf 7822338305145354944536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 828739302820610060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153061709118554334) (lf 1044936275599491120) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 2483200005) (lf 2483200005)) (node (lf 1008911880453030032) (lf 123158390063200) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 114912724033677) (lf 139650863038590) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500755017) (lf 1062957271447396420) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476787339) (lf 3473761) (lf 11476787339) (lf 11476787339)) (node (lf 95119165653132) (lf 5829855753602429288464) (lf 95119165653132) (lf 95119165653132)) (node (lf 123709085556881) (lf 113262584086606) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203907735759) (lf 140748226920460) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 79724190736521) (lf 107213927612432) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 9371900831738748370960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 8265096218100487585864) (lf 8120967257) (lf 8120967257)) (node (lf 7986896951) (lf 114359947362352) (lf 7986896951) (lf 7986896951))) (node (node (lf 10330428896601853558792) (lf 1008913529518686238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6912860231) (lf 1080958479173025822) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397715736690848) (lf 1062972117136277518) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3219847) (lf 8707800052675719594040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3326271) (lf 2617319431) (lf 2617319431)) (node (lf 15369347237) (lf 113262583201827) (lf 15369347237) (lf 15369347237)) (node (lf 100949364644900102929465414) (lf 113261241368654) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960523) (lf 140753462091886) (lf 7449960523) (lf 7449960523))) (node (node (lf 112711552835717) (lf 3195245) (lf 112711552835717) (lf 112711552835717)) (node (lf 167133284016144) (lf 819749699845537808) (lf 167133284016144) (lf 167133284016144)) (node (lf 1728707) (lf 1144026468021420108) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 1153035863212032012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1204243) (lf 1008913528579162128) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 918828892184739864) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 8855446074954330406990) (lf 1007691) (lf 1007691)) (node (lf 113643491687329514818043960) (lf 936856485370658884) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822186296669536392) (lf 109964250415176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535120437257) (lf 102265185566750) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 127554087092307) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 40133852209157) (lf 3539273) (lf 40133852209157) (lf 40133852209157)) (node (lf 15503646887) (lf 139650862964862) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434573) (lf 954865387798429750) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194637) (lf 7674611221371986198536) (lf 7584194637) (lf 7584194637))) (node (node (lf 9961593097067841052682) (lf 3277173) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 133603213631667) (lf 9371765723749927010320) (lf 133603213631667) (lf 133603213631667)) (node (lf 778329) (lf 918844288031883336) (lf 778329) (lf 778329)) (node (lf 132507057856721) (lf 140747018321934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981044251920580612) (lf 105563317100568) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17181450400) (lf 927843788020891672) (lf 17181450400) (lf 17181450400)) (node (lf 2056347) (lf 122604673810440) (lf 2056347) (lf 2056347)) (node (lf 1007725) (lf 1099009161700474990) (lf 1007725) (lf 1007725))) (node (node (lf 221205) (lf 107214867447862) (lf 221205) (lf 221205)) (node (lf 8560262142083443769540) (lf 8265096195010743402526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7852564517) (lf 140752454975524) (lf 7852564517) (lf 7852564517)) (node (lf 3522841) (lf 1153052362329145452) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 900827140072210486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262142083443753096) (lf 1144001175227400222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 1062972118746890278) (lf 15638241445) (lf 15638241445))) (node (node (lf 84122371432583) (lf 3490125) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880999) (lf 954873085252239432) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192783) (lf 900825490804768822) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 1153022668803866632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956871) (lf 3449251) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 954865385248292880) (lf 16443187379) (lf 16443187379)) (node (lf 974931) (lf 109964048662600) (lf 974931) (lf 974931)) (node (lf 1153054011731837136) (lf 9003083042754686468110) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117108257235077) (lf 918841536568459288) (lf 117108257235077) (lf 117108257235077)) (node (lf 581699) (lf 1144016570135068696) (lf 581699) (lf 581699)) (node (lf 123160135106764) (lf 1044957718224109576) (lf 123160135106764) (lf 123160135106764)) (node (lf 69826975227967) (lf 140748494602276) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 106113677910161) (lf 12886425667) (lf 106113677910161) (lf 106113677910161)) (node (lf 44535388872717) (lf 123157785968736) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577798375) (lf 127558314950704) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 1008922875703066708) (lf 11611234443) (lf 11611234443)) (node (lf 114912858316945) (lf 8265096208204882935862) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 6789041407241773760524) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898509) (lf 3506559) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638441930775) (lf 8855337954478412857360) (lf 34638441930775) (lf 34638441930775)) (node (lf 1826967) (lf 1144030866470584404) (lf 1826967) (lf 1826967)) (node (lf 8121131109) (lf 90170691289124) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546515) (lf 102265184870430) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 9371900836136794882072) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474257) (lf 1071979316256817164) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358772929) (lf 1044949469739221040) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 1351843) (lf 13087752312) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132676) (lf 1080973873275338824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13282160193960349040712) (lf 1062965524495695952) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5167489035) (lf 3195235) (lf 5167489035) (lf 5167489035)) (node (lf 11476983951) (lf 7822104113566684741648) (lf 11476983951) (lf 11476983951)) (node (lf 132506252353681) (lf 139650863153278) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 936825693676109836) (lf 16040943823) (lf 16040943823))) (node (node (lf 114909770817679) (lf 102265521307664) (lf 114909770817679) (lf 114909770817679)) (node (lf 171527639580696) (lf 837756402310299672) (lf 171527639580696) (lf 171527639580696)) (node (lf 15101272277) (lf 8265069198701746569292) (lf 15101272277) (lf 15101272277)) (node (lf 17114783975) (lf 140749435043890) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 100067102187574) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503843527) (lf 7822239229252087496734) (lf 15503843527) (lf 15503843527)) (node (lf 942183) (lf 1004410478975811604) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 1153055657374416952) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 116561118134339) (lf 1368103) (lf 1368103)) (node (lf 113813078204559) (lf 1144030865128407124) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846266603) (lf 720654014831771656) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891447050372) (lf 3244399) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1378131176212152338) (lf 927836090902626320) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 12544308436063486623812) (lf 1144027567533047886) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 62129454063665) (lf 87970460073998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 878288798956634136) (lf 10403094675) (lf 10403094675)) (node (lf 137451504287898) (lf 94568201519128) (lf 137451504287898) (lf 137451504287898)) (node (lf 1810643) (lf 9372026969911710318676) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 1062963872007028816) (lf 1007731) (lf 1007731))) (node (node (lf 221203) (lf 123158389948512) (lf 221203) (lf 221203)) (node (lf 99135754527523827993837576) (lf 954868684722700318) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 17181696160) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8781695128555888640080) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155659) (lf 3473695) (lf 155659) (lf 155659)) (node (lf 86441664369572064459407374) (lf 954870335600754742) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5167996939) (lf 918834391085056054) (lf 5167996939) (lf 5167996939)) (node (lf 16443547845) (lf 1004417077522071594) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3440975) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637717129) (lf 1144024269602144328) (lf 15637717129) (lf 15637717129)) (node (lf 62127843418185) (lf 1008911881861857334) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 140746615668744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892722831) (lf 3187075) (lf 13892722831) (lf 13892722831)) (node (lf 16443187349) (lf 1144016569598197776) (lf 16443187349) (lf 16443187349)) (node (lf 581655) (lf 1008918479602712652) (lf 581655) (lf 581655)) (node (lf 7986896947) (lf 1062937482922655764) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 1008913529116033048) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 954868684320047128) (lf 1663171) (lf 1663171)) (node (lf 1040479) (lf 1099000913752653832) (lf 1040479) (lf 1040479)) (node (lf 14093884494345342271550) (lf 1153051257985663012) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 123705863905425) (lf 112163273785420) (lf 123705863905425) (lf 123705863905425)) (node (lf 12248998395249496195084) (lf 109964049088584) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911047) (lf 134155384815664) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885902347) (lf 3391835) (lf 2885902347) (lf 2885902347)) (node (lf 12550758539) (lf 1144030866671910996) (lf 12550758539) (lf 12550758539)) (node (lf 132506252353743) (lf 8855446061760190873654) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541540430) (lf 828750301762093068) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 26939175837705) (lf 13087752227) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407855638) (lf 8855355968876922372112) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 131954281218160) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662549) (lf 91270203031590) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159239) (lf 105564056305694) (lf 12282159239) (lf 12282159239)) (node (lf 7822338331541218279556) (lf 102266125402142) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709622460577) (lf 122606285078542) (lf 123709622460577) (lf 123709622460577)) (node (lf 141304291655872) (lf 1062977062656868400) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 139651064479870) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 954875282731991116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175145189) (lf 1062977070374420584) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11409866894) (lf 837756401773428752) (lf 11409866894) (lf 11409866894)) (node (lf 8855446076609906966672) (lf 1080973874214862920) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 936825693676224524) (lf 17114718415) (lf 17114718415))) (node (node (lf 114909770817673) (lf 105564056190992) (lf 114909770817673) (lf 114909770817673)) (node (lf 12416639129) (lf 8855148807692109463576) (lf 12416639129) (lf 12416639129)) (node (lf 15101272217) (lf 954875279242330188) (lf 15101272217) (lf 15101272217)) (node (lf 66528440393785) (lf 1062950677867495480) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88520954912905) (lf 12483657891) (lf 88520954912905) (lf 88520954912905)) (node (lf 44535120453701) (lf 105565599809566) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925349) (lf 10738098224) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1044949469739221054) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 11208417415) (lf 11208417415)) (node (lf 10847144912192639614982) (lf 123158187999299) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8191291231262545068174) (lf 131952939040880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943819) (lf 828750301493657608) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270731) (lf 3457393) (lf 43431850270731) (lf 43431850270731)) (node (lf 12550856883) (lf 94567664648208) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1144030866067931220) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312604388730732592) (lf 140748226936846) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 819738698689306648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216672799) (lf 7822239225953552613400) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 1004380791356112904) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 1062977066146562152) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 11543707683) (lf 10671579283) (lf 10671579283)) (node (lf 128106595147973) (lf 1144019869072605214) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 122606552858660) (lf 7315726437) (lf 7315726437)) (node (lf 3424531) (lf 1153051260938453072) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 8191075032088930599054) (lf 1080963973643788342) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13758980235) (lf 1080963977670688822) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 122607492284464) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 3375445) (lf 10268778629) (lf 10268778629)) (node (lf 127554490237064) (lf 1008918479804039244) (lf 127554490237064) (lf 127554490237064)) (node (lf 62127843418129) (lf 7822320307239519846454) (lf 62127843418129) (lf 62127843418129)) (node (lf 1067481769849749676) (lf 8707800026287440527368) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671480967) (lf 3416479) (lf 10671480967) (lf 10671480967)) (node (lf 134152768077972) (lf 954868683783176208) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777863) (lf 954876383585796174) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 7674728321559367811092) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691192343) (lf 94568603475998) (lf 3691192343) (lf 3691192343)) (node (lf 55531042054213) (lf 1144019868669952024) (lf 55531042054213) (lf 55531042054213)) (node (lf 2089183) (lf 1004392886252634124) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 936842186350526506) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3260721) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 116560715481155) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 123158188621920) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 950373882933149752) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3375457) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 131954482544752) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579145) (lf 1144014369366933558) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735783) (lf 1062937482385784844) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389073414974177288) (lf 711647910458277904) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 828762948696850582) (lf 8265096187314162008080) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8120901717) (lf 8265060189303468556360) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 140748898172970) (lf 8523817079) (lf 8523817079))) (node (node (lf 31337759301653) (lf 927848736225869854) (lf 31337759301653) (lf 31337759301653)) (node (lf 1630279) (lf 927836091842150430) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 122605076463630) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162371) (lf 140753326932016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3211583) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1315106069256880132) (lf 109964250579016) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 61028197556295) (lf 1144026467081896012) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925227) (lf 1099008066416705644) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 15973269646) (lf 8855148803294062952464) (lf 15973269646) (lf 15973269646)) (node (lf 942163) (lf 954875283671515212) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 8707800028486463782924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936836693155233932) (lf 918841536031588368) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1581241) (lf 102266125352984) (lf 1581241) (lf 1581241)) (node (lf 680011) (lf 8855392031758801862734) (lf 680011) (lf 680011)) (node (lf 13872496543863466164312) (lf 114359947362366) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6789122479188201341064) (lf 12886311075) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 44535120453641) (lf 954865386187816990) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 122608701145156) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 140753461166142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271623) (lf 3424585) (lf 13745036271623) (lf 13745036271623)) (node (lf 12282290311) (lf 12886237304) (lf 12282290311) (lf 12282290311)) (node (lf 1712209) (lf 900822192269885494) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 140748226887688) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 3391859) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308986035) (lf 7822239221555506102288) (lf 16308986035) (lf 16308986035)) (node (lf 9003002018649834406036) (lf 131953878564976) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363561) (lf 7674647253467540111374) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1677893637) (lf 102265521373208) (lf 1677893637) (lf 1677893637)) (node (lf 12953518240) (lf 105565599760408) (lf 12953518240) (lf 12953518240)) (node (lf 1728667) (lf 122604673695752) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 1071986464424575084) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 102266795638819) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906181) (lf 7822338308443889827870) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693637) (lf 1062972118612672548) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 1153051262549065832) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 1144014369366499382) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1679437) (lf 109963646435400) (lf 1679437) (lf 1679437)) (node (lf 7449927719) (lf 116011630624816) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187435657) (lf 3490133) (lf 110511187435657) (lf 110511187435657)) (node (lf 163834346430498) (lf 954876383787122766) (lf 163834346430498) (lf 163834346430498)) (node (lf 62128917192721) (lf 918834387595395126) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856929871) (lf 1153049057083326472) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638441930803) (lf 1144019868133081104) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 1144027567935701070) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 9003056024455457079316) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 819741997224189982) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115943859833552900) (lf 7822347312344609701912) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 828739303625916428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153061708850118878) (lf 1062950674377408560) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 131954483085424) (lf 303139) (lf 303139)) (node (lf 121510062301325) (lf 918844286689706056) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642341) (lf 1062972120760156228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3490145) (lf 13624270987) (lf 13624270987)) (node (lf 129753983303844) (lf 774702708455309328) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178579089) (lf 116561118969940) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 7674584201973245181964) (lf 17114734831) (lf 17114734831))) (node (node (lf 88520417992845) (lf 819734300642795536) (lf 88520417992845) (lf 88520417992845)) (node (lf 1107986675685179542) (lf 8855446040869469945872) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510288921) (lf 954873080219074632) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 127554087092272) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573011789929414664) (lf 1080971123556745246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 98531217785703672605851654) (lf 94568604172318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1071979316391034894) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 1153035866164822072) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 1351813) (lf 113262583898190) (lf 1351813) (lf 1351813)) (node (lf 100948774286038799349235726) (lf 1144027566593523790) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449960491) (lf 720652915320127496) (lf 7449960491) (lf 7449960491))) (node (node (lf 774698310208405636) (lf 3244397) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 167133284016144) (lf 102266125287440) (lf 167133284016144) (lf 167133284016144)) (node (lf 1990867) (lf 954876383183142990) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 9003074034455920082956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3422724115) (lf 1080971122617221136) (lf 3422724115) (lf 3422724115)) (node (lf 102816351084699) (lf 927836091439497240) (lf 102816351084699) (lf 102816351084699)) (node (lf 614427) (lf 8855446078252865290324) (lf 614427) (lf 614427)) (node (lf 13872496543862660726840) (lf 1062957274937262148) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576584) (lf 112163273670732) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729259970569) (lf 1144016570537721886) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 129757338665068) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1153051260133146692) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508069) (lf 139650862661699) (lf 12416508069) (lf 12416508069)) (node (lf 44535523155985) (lf 1008908583326974006) (lf 44535523155985) (lf 44535523155985)) (node (lf 7315693645) (lf 936823494652854280) (lf 7315693645) (lf 7315693645))) (node (node (lf 87420906365067) (lf 3252619) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 105565599694864) (lf 133603213598867) (lf 133603213598867)) (node (lf 729159) (lf 927851487286640712) (lf 729159) (lf 729159)) (node (lf 141303419347153) (lf 8781587005880947834894) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268876947) (lf 105564056256536) (lf 10268876947) (lf 10268876947)) (node (lf 140750441873568) (lf 954865385785163800) (lf 140750441873568) (lf 140750441873568)) (node (lf 9224371956932425629850) (lf 936823494854443016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 958573) (lf 140753461575790) (lf 958573) (lf 958573))) (node (node (lf 221197) (lf 105565330522147) (lf 221197) (lf 221197)) (node (lf 7969930299079227113608) (lf 8855392005370522796062) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 6778560549) (lf 1004396186532397094) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 1153055660864077932) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 918841538581725238) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663051) (lf 102266796605494) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 1071979318001647654) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731907719) (lf 3539277) (lf 9731907719) (lf 9731907719)) (node (lf 15637733513) (lf 1008916280780783688) (lf 15637733513) (lf 15637733513)) (node (lf 53331750412305) (lf 918839889314283574) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 882780298319216648) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113809185431687) (lf 3473785) (lf 113809185431687) (lf 113809185431687)) (node (lf 12013838485) (lf 1008908580776837136) (lf 12013838485) (lf 12013838485)) (node (lf 679959) (lf 1144024269400817736) (lf 679959) (lf 679959)) (node (lf 1153054011731804368) (lf 1153055654555844622) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14295441557) (lf 927848735823216664) (lf 14295441557) (lf 14295441557)) (node (lf 614467) (lf 900825488791502872) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1062972116733624328) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 936838887815757860) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 123705863954577) (lf 13087801530) (lf 123705863954577) (lf 123705863954577)) (node (lf 59928820162573) (lf 131953878990960) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257863) (lf 129749620514864) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 3473751) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 1008922877850550356) (lf 15772000427) (lf 15772000427)) (node (lf 123709085573321) (lf 8855392018564662329398) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 720657313635139596) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 26939175854089) (lf 3539327) (lf 26939175854089) (lf 26939175854089)) (node (lf 65425170178103) (lf 9371846788543219826704) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023623) (lf 1080987068757049440) (lf 2023623) (lf 2023623)) (node (lf 8121131093) (lf 90170691403812) (lf 8121131093) (lf 8121131093))) (node (node (lf 12282159251) (lf 102265521422366) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 1008889887468552216) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 1099000914021089292) (lf 123709890896033) (lf 123709890896033)) (node (lf 141303419248833) (lf 1062963868517138480) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221568645) (lf 3424567) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 139650460008483) (lf 1368227) (lf 1368227)) (node (lf 8117504253868195217548) (lf 109962706485320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404873) (lf 1062972121565462608) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1140957189) (lf 3228003) (lf 1140957189) (lf 1140957189)) (node (lf 16040419495) (lf 9371630615761105649680) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609906966728) (lf 927851486883987528) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 140203773452495) (lf 1098955282677366796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417976457) (lf 102264245608464) (lf 88520417976457) (lf 88520417976457)) (node (lf 171531867463734) (lf 864778000074522648) (lf 171531867463734) (lf 171531867463734)) (node (lf 14564368585) (lf 8855365009061525962828) (lf 14564368585) (lf 14564368585)) (node (lf 17114783927) (lf 882806692772347960) (lf 17114783927) (lf 17114783927))) (node (node (lf 84122774184073) (lf 100067101401142) (lf 84122774184073) (lf 84122774184073)) (node (lf 13893165191) (lf 8855256897381701435422) (lf 13893165191) (lf 13893165191)) (node (lf 942187) (lf 1044957719029415956) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 936856480001851454) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 1324087979878400006) (lf 116561320345684) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 131405532717199) (lf 1080987067414872160) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726091) (lf 7674485120582419595272) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891648401540) (lf 3285391) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1378164161762451490) (lf 954857688666898448) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 12544182333624451366932) (lf 1008922877246570580) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577312605488510992464) (lf 936836692953399310) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 94568200822808) (lf 12013707411) (lf 12013707411)) (node (lf 137451504222362) (lf 1144008873553674264) (lf 137451504222362) (lf 137451504222362)) (node (lf 1810635) (lf 1144030862041350228) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 1071971071261786192) (lf 1007723) (lf 1007723))) (node (node (lf 221195) (lf 131952938975267) (lf 221195) (lf 221195)) (node (lf 99135754527527676485877768) (lf 1008911880251244574) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 1004393987374891044) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 9003056057440805912656) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 1008913531129298998) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302214667) (lf 927841590339813430) (lf 5302214667) (lf 5302214667)) (node (lf 16443547813) (lf 1044957720505810986) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490004103) (lf 3457359) (lf 13490004103) (lf 13490004103)) (node (lf 15637880969) (lf 927853686511222860) (lf 15637880969) (lf 15637880969)) (node (lf 44535388905489) (lf 1080969475899916342) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994218402152652) (lf 7674728314962298044424) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480971) (lf 3219847) (lf 10671480971) (lf 10671480971)) (node (lf 16443023509) (lf 900825488254631952) (lf 16443023509) (lf 16443023509)) (node (lf 974871) (lf 1080976073640771660) (lf 974871) (lf 974871)) (node (lf 111830139851395719213236274) (lf 1098966279941685268) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677910035) (lf 1080971123154092056) (lf 1677910035) (lf 1677910035)) (node (lf 1613893) (lf 1008911879848591384) (lf 1613893) (lf 1613893)) (node (lf 778271) (lf 1004380791624548364) (lf 778271) (lf 778271)) (node (lf 115457101795695841518534718) (lf 828753594659766310) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 113262785413198) (lf 123708011454617) (lf 123708011454617)) (node (lf 12249124497688531386380) (lf 112163072344140) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040911015) (lf 17181696048) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 15772115115) (lf 1080987068958376032) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573265) (lf 9371954895824997842998) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735787) (lf 882793497290637324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44531361882121) (lf 139651063988259) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104703966975552176150) (lf 7822347307946563190800) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 1144046259633373296) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 936839992696242214) (lf 16443547861) (lf 16443547861))) (node (node (lf 6715326495144419672198) (lf 107215269904414) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412634141899923931268) (lf 105564660285470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441441) (lf 1004392886386851854) (lf 141302345441441) (lf 141302345441441)) (node (lf 1157564758318907584) (lf 1071984262045827120) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 11074183301) (lf 11074183301)) (node (lf 160531180961796) (lf 109964048269347) (lf 160531180961796) (lf 160531180961796)) (node (lf 8707854109071898083468) (lf 1008918478260535372) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15638241481) (lf 1071984269629177960) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743115) (lf 3178857) (lf 95117487743115) (lf 95117487743115)) (node (lf 15973302438) (lf 864777999537651728) (lf 15973302438) (lf 15973302438)) (node (lf 8855446076609906933904) (lf 109963646009416) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 7674728317161321299980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 720655664502898824) (lf 105562780491792) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526455) (lf 711652312061558808) (lf 12953526455) (lf 12953526455)) (node (lf 14564270233) (lf 9371900864724097204300) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295481) (lf 1071957877122252856) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 101715631349897) (lf 12483657795) (lf 101715631349897) (lf 101715631349897)) (node (lf 57729259987013) (lf 900822190659272734) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 14966587440) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 1062963868517138494) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3342663) (lf 13356032135) (lf 13356032135)) (node (lf 1499303) (lf 123158390112352) (lf 1499303) (lf 1499303)) (node (lf 8781650092566125297806) (lf 1144046258291196016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943787) (lf 87970057535496) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282388627) (lf 1144008873016803344) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 1080987068354396256) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107241) (lf 7674584203072756809742) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 819738699561877528) (lf 1220629) (lf 1220629)) (node (lf 174826577117214) (lf 8855256894083166552088) (lf 174826577117214) (lf 174826577117214)) (node (lf 1826971) (lf 1004384089891045384) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 1071984265401319528) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 11544060024) (lf 10671579275) (lf 10671579275)) (node (lf 110514274869385) (lf 7527172388865490616350) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852597349) (lf 1004410480049553444) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 1153052360450097232) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 999887088878043286) (lf 1080971125167358006) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15772278987) (lf 100067101835318) (lf 15772278987) (lf 15772278987)) (node (lf 7047274567) (lf 101160640249904) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3391829) (lf 110511187370117) (lf 110511187370117)) (node (lf 127555698213000) (lf 1080976073842098252) (lf 127555698213000) (lf 127555698213000)) (node (lf 62128917192777) (lf 8855337975369133785142) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994217999302828) (lf 8781587002582412951560) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 113810124955783) (lf 3441021) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152365310100) (lf 1008911879311720464) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023641) (lf 1008919579114340430) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 94568940027934) (lf 2080563219) (lf 2080563219)) (node (lf 46734143692805) (lf 7822320290746845429784) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826975) (lf 1004393985764278284) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 140748897255466) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 1008911880453079192) (lf 116561320296532) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 130305886871693) (lf 131954281644144) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 1044936275599712312) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3408225) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 1144046259834699888) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 109964049203272) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192058063) (lf 1071944681640542220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605750796) (lf 878288798419763216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1107986675685277862) (lf 8855391997673941401616) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 5973385241) (lf 8855355999663247949896) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 101165807632432) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 954852741804097566) (lf 31337759301641) (lf 31337759301641)) (node (lf 5302198343) (lf 954857689606422558) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005191840) (lf 1004417075643023374) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3187075) (lf 140753461166128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3244351) (lf 1105927) (lf 1105927)) (node (lf 1417381) (lf 112163072270412) (lf 1417381) (lf 1417381)) (node (lf 43435743043599) (lf 954876382243618894) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976939) (lf 140753326932051) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787525) (lf 3342697) (lf 112709673787525) (lf 112709673787525)) (node (lf 20401496080) (lf 711647914015047696) (lf 20401496080) (lf 20401496080)) (node (lf 679955) (lf 1008918479200059468) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 8781587004781436207116) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936836693155233928) (lf 954852740864573456) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953526425) (lf 105564660236312) (lf 12953526425) (lf 12953526425)) (node (lf 1007699) (lf 954876378753957966) (lf 1007699) (lf 1007699)) (node (lf 13872496543863466164280) (lf 127554087092286) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969714099905612644488) (lf 12886310979) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259986953) (lf 1008908581716361246) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 114359947386960) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 140753863868478) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209159) (lf 3457353) (lf 40133852209159) (lf 40133852209159)) (node (lf 15503646887) (lf 13087801464) (lf 15503646887) (lf 15503646887)) (node (lf 44535523156041) (lf 918836590779400246) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584194667) (lf 7674584199774221926408) (lf 7584194667) (lf 7584194667))) (node (node (lf 43432789794823) (lf 3424627) (lf 43432789794823) (lf 43432789794823)) (node (lf 16308920467) (lf 8855256889685120040976) (lf 16308920467) (lf 16308920467)) (node (lf 9002984002601856041108) (lf 1144046259230720112) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363537) (lf 7674674275065304383502) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5704458261) (lf 102264782479384) (lf 5704458261) (lf 5704458261)) (node (lf 17181450424) (lf 900822190256619544) (lf 17181450424) (lf 17181450424)) (node (lf 2056395) (lf 828737103797354504) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 1099008062188847212) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 837756402512576650) (lf 102266796531766) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595131529) (lf 918821193455861790) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693605) (lf 1071979317867429924) (lf 7315693605) (lf 7315693605)) (node (lf 3473689) (lf 1153052362060709992) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 88521357598865) (lf 1144021519950659638) (lf 88521357598865) (lf 88521357598865)) (node (lf 59928551710789) (lf 112162669690956) (lf 59928551710789) (lf 59928551710789)) (node (lf 7986798631) (lf 122608700391472) (lf 7986798631) (lf 7986798631))) (node (node (lf 13490069641) (lf 3539285) (lf 13490069641) (lf 13490069641)) (node (lf 1342130965958639626) (lf 1008919579315667022) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858317001) (lf 7822347328837284118582) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 1153051256106614792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 7527172381168909221904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 1008922877649223764) (lf 1728663) (lf 1728663)) (node (lf 8121131123) (lf 1153051256911921172) (lf 8121131123) (lf 8121131123))) (node (node (lf 10671562903) (lf 819744752982736926) (lf 10671562903) (lf 10671562903)) (node (lf 117111747322053) (lf 8265096191712208519192) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556818520) (lf 1004410478438940684) (lf 193520556818520) (lf 193520556818520)) (node (lf 1148555360443678942) (lf 114354578505776) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3227955) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 12483231779) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 927851485944463432) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500738633) (lf 1099000917779185732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 6715299469142098378768) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353737) (lf 123158188736608) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194319) (lf 9002749775282748817420) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 819734301515366416) (lf 114908697059469) (lf 114908697059469)) (node (lf 1107986125593821334) (lf 1143993478646005776) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901705) (lf 9371900862525073948744) (lf 8120901705) (lf 8120901705)) (node (lf 7986798647) (lf 129753110380592) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330573028832560988180) (lf 107212987891742) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 13893181639) (lf 1144008873956327454) (lf 13893181639) (lf 13893181639)) (node (lf 876645) (lf 1004392886789505044) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 8707908139066776682552) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 1876133) (lf 113262785462350) (lf 1876133) (lf 1876133)) (node (lf 100949364644900102929465358) (lf 1008922876307046484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266859) (lf 6789032397843495747592) (lf 8255266859) (lf 8255266859))) (node (node (lf 918813498284261508) (lf 3342701) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 167133284016144) (lf 105564660170768) (lf 167133284016144) (lf 167133284016144)) (node (lf 1728659) (lf 1008919578711687246) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1153051256375050252) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422740499) (lf 107212048367632) (lf 3422740499) (lf 3422740499)) (node (lf 138001260109995) (lf 954857689203769368) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007643) (lf 1008922872817385556) (lf 1007643) (lf 1007643)) (node (lf 13872496542763149099064) (lf 1098986071956291652) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 113262785298510) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729796874249) (lf 900825489194156062) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 130856850292846) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 1153052359644790852) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9739988966106397196292) (lf 3391821) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11208532105) (lf 139651064529022) (lf 11208532105) (lf 11208532105)) (node (lf 53331750412361) (lf 1080966177365033014) (lf 53331750412361) (lf 53331750412361)) (node (lf 13429734148749317144652) (lf 140746615554056) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731956875) (lf 3375481) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 900822189719748624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974937) (lf 954873085050912840) (lf 974937) (lf 974937)) (node (lf 141303419314385) (lf 9002947934765865107470) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 117108257235091) (lf 105563317362712) (lf 117108257235091) (lf 117108257235091)) (node (lf 140750441873568) (lf 1008908581313708056) (lf 140750441873568) (lf 140750441873568)) (node (lf 15101305045) (lf 950373879711924232) (lf 15101305045) (lf 15101305045)) (node (lf 208915397509228) (lf 140753864228980) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 172045) (lf 105565331415094) (lf 172045) (lf 172045)) (node (lf 8560226109437932765320) (lf 954849990474891294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906709733) (lf 122606686961702) (lf 15906709733) (lf 15906709733)) (node (lf 3391773) (lf 1153055660998295662) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90119) (lf 3408159) (lf 90119) (lf 90119)) (node (lf 10551960982613777399822) (lf 927848737836482614) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302231115) (lf 105565331488822) (lf 5302231115) (lf 5302231115)) (node (lf 15906676933) (lf 122606955397162) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499207) (lf 3359055) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416491657) (lf 1080973874818842696) (lf 12416491657) (lf 12416491657)) (node (lf 62127843434513) (lf 927847088569040950) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 936823494652968968) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671497359) (lf 3506553) (lf 10671497359) (lf 10671497359)) (node (lf 16443138213) (lf 1080966174814896144) (lf 16443138213) (lf 16443138213)) (node (lf 778311) (lf 927853686309896268) (lf 778311) (lf 778311)) (node (lf 1153054011597586640) (lf 882793497827508244) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14295408773) (lf 954852741401444376) (lf 14295408773) (lf 14295408773)) (node (lf 1614019) (lf 918839887301017624) (lf 1614019) (lf 1614019)) (node (lf 794719) (lf 1071931485487521800) (lf 794719) (lf 794719)) (node (lf 14093884496544902398014) (lf 140748494716964) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 123708011454623) (lf 109963645616163) (lf 123708011454623) (lf 123708011454623)) (node (lf 59928551661581) (lf 12483657848) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 129757338239024) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 1080980471888609364) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178595529) (lf 954863184614424630) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573222) (lf 7674512144379207122956) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44531361898505) (lf 107212584542232) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638307680295) (lf 7600977371862391160848) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 123158188195936) (lf 1630359) (lf 1630359)) (node (lf 7852564565) (lf 936838893184614436) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546503) (lf 102265185132574) (lf 10671546503) (lf 10671546503)) (node (lf 117111747289221) (lf 1143997876692516888) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345474209) (lf 140746884276236) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304291786976) (lf 1071971067906097200) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 139650460311678) (lf 1400995) (lf 1400995)) (node (lf 8707800064226900869260) (lf 1144024268058640456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145191) (lf 1071979320820219984) (lf 16175145191) (lf 16175145191))) (node (node (lf 5167521805) (lf 3260771) (lf 5167521805) (lf 5167521805)) (node (lf 16040419471) (lf 774706006990241808) (lf 16040419471) (lf 16040419471)) (node (lf 8265082710607389065360) (lf 954873084648259656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 7674674273965792755724) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697043081) (lf 107214867136528) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526455) (lf 7379409281792660979736) (lf 12953526455) (lf 12953526455)) (node (lf 14564368537) (lf 8265096220299510841420) (lf 14564368537) (lf 14564368537)) (node (lf 16577781943) (lf 936849888300892216) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 107214598930486) (lf 88520954929289) (lf 88520954929289)) (node (lf 8486430125394151096454) (lf 819742001653530654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106994141370981130044981282) (lf 1062972117538930708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 1044942872669356094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 1324114369164140578) (lf 123158187999267) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 131405532684431) (lf 123156846018656) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726059) (lf 7674512142180183867400) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 1008900884195442704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544308436063486623764) (lf 1080980471284629588) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510795824) (lf 1071944681774759950) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 94568201084952) (lf 12013723795) (lf 12013723795)) (node (lf 1126002723126591642) (lf 837769596450029592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 14965956656) (lf 2056413) (lf 2056413)) (node (lf 8523833459) (lf 1098992669026058320) (lf 8523833459) (lf 8523833459))) (node (node (lf 2080595987) (lf 131952938975299) (lf 2080595987) (lf 2080595987)) (node (lf 99135754527527676485861384) (lf 1080969474289303582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 1004396186398179364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3358995) (lf 1153049061915164752) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 88521357615247) (lf 1080963973643681827) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893214411) (lf 954863188104085558) (lf 13893214411) (lf 13893214411)) (node (lf 15369543845) (lf 1071979318270083114) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432581) (lf 3490127) (lf 84122371432581) (lf 84122371432581)) (node (lf 101166211170440) (lf 954875282128011340) (lf 101166211170440) (lf 101166211170440)) (node (lf 62128917192781) (lf 105565331062838) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152620) (lf 9002893888271801679880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955787) (lf 3375485) (lf 113810124955787) (lf 113810124955787)) (node (lf 101167016476820) (lf 918839886764146704) (lf 101167016476820) (lf 101167016476820)) (node (lf 103367511432038938879508502) (lf 112163071918156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577896691) (lf 140748226986004) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 107212585238552) (lf 2080579607) (lf 2080579607)) (node (lf 46734412161093) (lf 1080969473886650392) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843423) (lf 1004384090159480844) (lf 1843423) (lf 1843423)) (node (lf 141304358985975) (lf 1153051258119880742) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 116560715481123) (lf 123708011454609) (lf 123708011454609)) (node (lf 12249124496039062568972) (lf 113262583971918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3490139) (lf 9597722763) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 123158389522528) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595473) (lf 1080963974181027894) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192090831) (lf 936836692819181580) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398541) (lf 878285499884830736) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 8265069165716397735952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510288981) (lf 139650862661752) (lf 6510288981) (lf 6510288981)) (node (lf 134706416615636) (lf 140748629737510) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1253401) (lf 900827138461597726) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 900814494077878302) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 141302345375905) (lf 1004396184921784334) (lf 141302345375905) (lf 141302345375905)) (node (lf 1157564758318907584) (lf 140753058463792) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 13221666949) (lf 3309881) (lf 13221666949) (lf 13221666949)) (node (lf 160535408844834) (lf 109964049014856) (lf 160535408844834) (lf 160535408844834)) (node (lf 1695823) (lf 1080976072298594380) (lf 1695823) (lf 1695823)) (node (lf 16175145161) (lf 1099005867393450088) (lf 16175145161) (lf 16175145161))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 130853293572238) (lf 7379409277394614468624) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609772716176) (lf 1144024268998164552) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1153029266142167052) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 107215269789712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106115288719513) (lf 9371657641756916432920) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 8855446073854818779212) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 66528306077753) (lf 140749837697080) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 119307817394313) (lf 13087752364) (lf 119307817394313) (lf 119307817394313)) (node (lf 40136939708425) (lf 918836589168787486) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 101165807853624) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 140751447654462) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1368199) (lf 131954281570416) (lf 1368199) (lf 1368199)) (node (lf 8781650092566125265038) (lf 139649520484472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 936836692550746120) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270727) (lf 3506545) (lf 43431850270727) (lf 43431850270727)) (node (lf 16308953267) (lf 837769595913158672) (lf 16308953267) (lf 16308953267)) (node (lf 9003002018649834406084) (lf 123157785542752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363565) (lf 936826793187737614) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677893651) (lf 878301993096364056) (lf 1677893651) (lf 1677893651)) (node (lf 174830805049398) (lf 819738703118647320) (lf 174830805049398) (lf 174830805049398)) (node (lf 1728715) (lf 1004392885984198664) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 1099005863165591656) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550660251) (lf 11543707715) (lf 12550660251) (lf 12550660251)) (node (lf 128107132035269) (lf 7822320294045380313118) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 1004417077119418404) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 1153055658985029712) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 999887088878043278) (lf 107214598504502) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13893197963) (lf 1144014372453990454) (lf 13893197963) (lf 13893197963)) (node (lf 7047274535) (lf 122607894986800) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 127555698196616) (lf 112163273244748) (lf 127555698196616) (lf 127555698196616)) (node (lf 53331750363153) (lf 7822338321638029361206) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3506557) (lf 13892706439) (lf 13892706439)) (node (lf 134152767963284) (lf 1080969473349779472) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777815) (lf 1080977173152399438) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 9002947938064399990804) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080563207) (lf 94568603738142) (lf 2080563207) (lf 2080563207)) (node (lf 97926681079912863791333380) (lf 9371846792941266337816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 122604942131212) (lf 1843297) (lf 1843297)) (node (lf 1153061709118619870) (lf 936849882931986480) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453079184) (lf 123157785895008) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130306155323589) (lf 12886311032) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642343) (lf 936856480203276356) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403045515) (lf 3440993) (lf 10403045515) (lf 10403045515)) (node (lf 130303739076749) (lf 139651063988344) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353741) (lf 112163072458828) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194343) (lf 1098966279404814348) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605734408) (lf 94568939913232) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1107986675685277846) (lf 954842293893496848) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510288969) (lf 8265069196502723313736) (lf 6510288969) (lf 6510288969)) (node (lf 8523800691) (lf 10737926192) (lf 8523800691) (lf 8523800691))) (node (node (lf 31337759285257) (lf 954870333990141982) (lf 31337759285257) (lf 31337759285257)) (node (lf 4899528711) (lf 1008900885134966814) (lf 4899528711) (lf 4899528711)) (node (lf 9445746397716005126304) (lf 1044957718626762766) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195139) (lf 8560226100085774745656) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3277119) (lf 1006706695) (lf 1006706695)) (node (lf 11611185285) (lf 112163273834572) (lf 11611185285) (lf 11611185285)) (node (lf 61028197523471) (lf 1008919577772163150) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315742763) (lf 140753327874156) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 20402012209) (lf 9371657637358869921808) (lf 20402012209) (lf 20402012209)) (node (lf 1745107) (lf 112162669264972) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 9002947933666353479692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 936836693155217544) (lf 954870333050617872) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515673) (lf 900814493675225112) (lf 1515673) (lf 1515673)) (node (lf 679963) (lf 9371900865823608832078) (lf 679963) (lf 679963)) (node (lf 13872496543863466033208) (lf 17181179966) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576596) (lf 13087801516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874309) (lf 1080966175754420254) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 114359947485264) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 9002947964452679057476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13745036271621) (lf 3490121) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282290311) (lf 139650862661667) (lf 12282290311) (lf 12282290311)) (node (lf 53331750412365) (lf 927843790034157622) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742797) (lf 7674593206973476683784) (lf 7315742797) (lf 7315742797))) (node (node (lf 9961593089371192508422) (lf 3506547) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 102816619585683) (lf 819734305072136208) (lf 102816619585683) (lf 102816619585683)) (node (lf 9003002017000365523092) (lf 139650460008568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 936826793187852302) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5704425477) (lf 107214867202072) (lf 5704425477) (lf 5704425477)) (node (lf 140750441873568) (lf 918836588766134296) (lf 140750441873568) (lf 140750441873568)) (node (lf 1663131) (lf 828737104602660872) (lf 1663131) (lf 1663131)) (node (lf 1007733) (lf 140753327358060) (lf 1007733) (lf 1007733))) (node (node (lf 1812111373) (lf 102266795745334) (lf 1812111373) (lf 1812111373)) (node (lf 128107132035209) (lf 7822347315643144585246) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 1099000915631702052) (lf 7852564549) (lf 7852564549)) (node (lf 3490073) (lf 1153055660595642472) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3227943) (lf 1204363) (lf 1204363)) (node (lf 106113677910169) (lf 12886425635) (lf 106113677910169) (lf 106113677910169)) (node (lf 42336231399437) (lf 113262181318734) (lf 42336231399437) (lf 42336231399437)) (node (lf 6912794663) (lf 114354779979824) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490135177) (lf 3359063) (lf 13490135177) (lf 13490135177)) (node (lf 1342130965958639626) (lf 113262784872526) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573325) (lf 8855364996966898057270) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 1153055654153191432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9346855575561) (lf 3441023) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772796951) (lf 7822320286348798918672) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827015) (lf 1080980471687282772) (lf 1827015) (lf 1827015)) (node (lf 66528306159701) (lf 1153052356423565332) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 819741998096760862) (lf 10268893319) (lf 10268893319)) (node (lf 125907840344261) (lf 8855392002071987912728) (lf 125907840344261) (lf 125907840344261)) (node (lf 193520556818512) (lf 936825693877698572) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358904033) (lf 17180377136) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 12483584120) (lf 352291) (lf 352291)) (node (lf 130305886822541) (lf 954873083708735560) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642313) (lf 1044949469739245648) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 837753103238496272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085524113) (lf 131954281758832) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485263) (lf 6567788564747913576460) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992841) (lf 878301992559493136) (lf 88520417992841) (lf 88520417992841)) (node (lf 1515577) (lf 774706007527112728) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 8855446071655795523656) (lf 5973286937) (lf 5973286937)) (node (lf 17114783987) (lf 130852622024752) (lf 17114783987) (lf 17114783987))) (node (node (lf 84628054252196339615170568) (lf 1144021518340046878) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 15503794375) (lf 837769596852682782) (lf 15503794375) (lf 15503794375)) (node (lf 942181) (lf 1004396185324437524) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 9003056044246666379320) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 9597689991) (lf 9597689991)) (node (lf 11611185285) (lf 116561118134307) (lf 11611185285) (lf 11611185285)) (node (lf 100949364644900102929432590) (lf 1080980470345105492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 7674476113383164837896) (lf 7181262891) (lf 7181262891))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 167133284016144) (lf 900814493138354192) (lf 167133284016144) (lf 167133284016144)) (node (lf 1744981) (lf 1080977172749746254) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1153052355886694412) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82814444134824463330082835) (lf 1144021517400522768) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816283967642) (lf 1008900884732313624) (lf 102816283967642) (lf 102816283967642)) (node (lf 12765696389844098957338) (lf 9371954912317672259668) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 2056315) (lf 140750643003460) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 116561320181844) (lf 1269787) (lf 1269787)) (node (lf 99135754527527676485877828) (lf 918839887703670814) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 134151156957267) (lf 1925283) (lf 1925283)) (node (lf 3162383) (lf 1153055658179723332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 3440973) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637733541) (lf 918844288233209928) (lf 15637733541) (lf 15637733541)) (node (lf 62127843434569) (lf 102266796179510) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873101) (lf 7674647250169005228040) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 113809185431691) (lf 3408249) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416606373) (lf 918836588229263376) (lf 12416606373) (lf 12416606373)) (node (lf 729111) (lf 1008916280579457096) (lf 729111) (lf 729111)) (node (lf 1153054011731837160) (lf 1153035863346249742) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14295408787) (lf 107215269855256) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1080966175351767064) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 936823495659749384) (lf 15101305037) (lf 15101305037)) (node (lf 2089087) (lf 7674611236765148987428) (lf 2089087) (lf 2089087))) (node (node (lf 156132396138508) (lf 105565330628662) (lf 156132396138508) (lf 156132396138508)) (node (lf 8560262138234951729288) (lf 9371900839435329765406) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 1004417077253636134) (lf 16443580645) (lf 16443580645)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p43861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c3e685fd052520ee150868e8fb3209440d829b0532170400382688f9b0b5c36781fd0d1e0ad472f47b584760a62335c5450a55195e11d824c84f717c480040a7809e19aa02ece7b04f639e411f805d04fe3a4432b80a7104a1ed441682d705aa1b6436f8e951d260adc72f81210f730b24732465784f639e43dc86571d26182432d8e950ca6421c34747bd91f623423dcc25d1cf6017413f8e9104f639e411f829b104a1ed441682d70d9e1b6436f8e951d261984347431d83e607c4014405d80ba0bfc73b805d05123a4430b827b1cf208fc73f831d104e1ee440e9094863b39dc02e82891d22185c13d8e79047e0a6c14c85c5000e002c134907305d1017613d8e771cf208fc740805d0f7a39fc18e8267103a1ee4413883b2136171414d47bd80ba3a0413d8e771cf208fc743832104ce20743dc8827014e09ec73c823f1cee01747408e870642099c40e87b9104e206c3da88cd052a180c1838e97053642142de865320da3a4a30ec00705390b9e48687d880bb3a0473b909705ce39dc13d8e79047e0174003907d04c9017673b827b1cf208fc2e0829d104e1ee440e826500ba016c41287b5109220b4173861b0c3a187c14a86351d0239ec6bf8d7b05ae0b541a283430a82143c44f87cd0fc2239c09980c10dca19cc15e42e78b8209ec73c823f05363a0485382950c0639dc30d8e950b8216ec13d8e79047e209c3dc881d04ca001c1738e7f060e1ef474b50a79d0239dc84bc3211d0d1ef613d8e79047e0a6c41287b5119a425c330906c8b8708fc14c42e784f639dc73c823f0b82170c30b829d1d22209c41482890f721ef4740881d107a0c741738264a1433a543d9c6d905ad0d6e3d9800c84f73a1c13d8e8121421ed440d835b213f426473b435ba13e0d6c12a90a904fe3a448538e7aa15309b4609435b84fe3a4484f825d04aa09ec7408e7b063639fc1838e970e9e0b0c854835b1d261b7c63550a99cbe09fc74882551cf639940a8812115d2429e16286d91d29427e12a8e7b213e02cc05c8e5f02a2399409082ab15b5427e85087b51036429c367825d04b6095413d8e811cf6090c157909905ae39dc418827f04de09b416282710f7a3a4438088d1213e0c6c73f83071d2e17b4836509f938e00a42f382f1213d429e13d8e810cce19b474a870104fe39dc11e83210c36099a850ce7b105a4284852c6cf05ad428641690a11cf602cc05c8e5f1cca428e09082d4a1434284416825b04aa39ec16b82d52012047416380db1cca048472f50a184ba0954333868ea13f17843b88029213b07c41b1509b847a0c7417250978ef63a4a3dbc7b7001909ee13d82ff1cfd35f6304868e84f709ec73b8d7d212e09ec73b823d05ca20fc3848e67061a3a5a84bc27b1cee0a24748861710761ee440e823d212b099c6bec3271d0d0d6e6be80b30cce090c15780491b02425c3da881b1072425473f835d06b60bc474390991cee09bc014838b0af611043495099847a0c8413382650c36016c74a82c71cc942561208709212a0b9284bce7b0166199c024882d01b6047416e86cf0d1d41b63478e990d9e1bbc37b8e951d221d3c836509586363a1a849c387076310fc1d85091921620e23fcc1c10f971f2c3fc508f8b8e235c48588c0a11b0e1c1d8406d80da14aa47cc8e511f12376486882e8f8f1f1c46e508b9216206a844c82d05ad421e3778e98903f1ef440f48cb8b8e1f1c4654467871201a4233862b078d421632b829aa1071a34840c6630cca15ea83fc81b121620b283ec81d0f72209c053c0a70536397c32b82b71d25029e0538298907f056c17147c18f8220fa83dc38700a2183c1d65079870e014430783aea0ef08f4133507592162092839c81d121a20ea173c00905cd113628b833a888f11342b28446a0e3104c22447dd91621f72837c8fb1029094e2fa803904a523163de88c50b8d41b630986408d2b15f42a185b28d231a442e58694a0d71f84834c91b1009419e3008650a0cb143c40489031145418e02c861704d1418614a828f0c06194282fc0bd0af5417638985ff0e5d416e2c785ad0b561e542ba8468a0b3241443ac8ed10e9415e2c78549097e16ca7dec58f09ae150c2954f9b8b1e127c207846a87e7164481743eb87e60fac2954e1b9c3a386c2954f999f321b8c3708fbc9f333e6436e8f9aa0ab19a4366505386ce41463b987710bcd413e80c821b080707b401443fd8806144c1fe466b870e13b430583b08cd319ac334857aa09b15340ec504b8a9a076a824c8b5208f244c44a40bf83da02fa822c4e5208707fc44b904192061ffa81fc1ff0b3640f63fe8913116940ee203842a911f164c295878f0af51f263e4888ea0730d5c0c281d8a06f16441de840f093a11aa81ac2a105a140ce1508364a063163c252902f877a11ba816c3bd2057163c252846aa0531dbc3cc50278b1e12c42bf85b0a04b103c22150238b261d143b7879d20430b1c1b2501f83824076402891b0fdd406e3c38361901a22f449141dd8cde15ea0e9c1dd0a2e074a1afc3610af20d7a80cc1a303d6086a80bc5ff0ca140560f78214a02715041a08756a0230d5c0ec44f989a213e4273500f8b0e14bc2ce500d83320812805c4910855402674a8e930daa39ea803c5870922401629d8598816b02c405a857aa00708fc14d5001847609427ffc04701b9) (q (ReplayFast.packedGroup 6 0x45ee61680e1018e124475751798e621cd429581a1180d434e1de90d2a2ef153404d815702aa02bc071804b008e0fec8bac52703a945ce1f288750fe945c6085902c913722f444d47e590ba1f92443c91b110d070e6098487092630342078c0a8373070c27f81b8a2df089456e47b58b1e08843da44ef89ae13ba8b6c0c708f604d28b5c4d70b8923ae47688ea8fb30bac3ec5169835240560f78595202a43ac10d51118a6a44428b3c043062d459608c8c2ea2c71cac2f347d986961f62881c4d722050cd619a8910a28b07bc8119152a037162c80d50418a8245123f9c1bb018e1fcc82081fea2c3150426881750e4a139c8afc08f0ead4576175915b86be0b14199513589a205d489a5159a2aa0c4c8abc72b0e5a179a8aac18702fe00a28a9c595035207bc10d51518c7e0f928a7c5270a4a0cda8a6c0c703fd45263a285932291452e207857aa29305743b7879d228f1aec3d851078b0e1d848835145837a18743ab51438b1e1e8c0ae4335922623fa199c3330a520cd2896c7610e6613442998725225945060ba818f107144fe87b8752a037406c102513d834244ee2a381d6a273159c2b48362a26f134489ac72509cd40262ca9008a26718fc33c8f6aa15b039c86045618ad2158485651318136412a897c58f0f4a4412896c4e7112a226c48988bd11fe247448b87530f0a44ae368877c811f411c47f4083811e020c01448439236210a894c8ff0ead449e3609120a24b02bc0145123876a227e48d889f0a1d448639f87430bcd425e2ae9096a23f163c25e85490b614476490888d91da223288dc17522331c9441c51178cf2031c21651158ef610c2889c07b038144460ba81bca21f03840638eb8a1b716341b590daa21b031c759510b867e0dca884c5390b39441e3c390a70b39441626185b6a04340848655103830a13ca880c53d21ff18fc3ad50fd85d60c4a2ccc537092a166287dc07b001143e6257846ea1ef14241f250f58ec2425a879c57f096e16c2878c07b037543be0f58028a1b71d8486d900ca1db14dc24b859aa1d7041c11c50e98d2e0b42843c4d7210d439e74a818f117e0814407c85d101d43962bf84b90b6521164818844a1c714ec74a81bd21c322dc86fc9030fe5437633c8ffaa1b70d8484b50d98a1e1fbc48d889ea1af165480a50d58b2a1ed2869c6b908d143462c982150af21e5a858d0b11009433e3b6876b0bcd433626d876b0e31432e2c9876f0f394326084846aa18f135c2c084f2a18b135c27944ef873a13ba861c40508954306060814ca17f135c27748bb917a22ea85ed01d037942ee2c986bb0f3542e636086c70bcd42de03d83e0a16b1aec3ca50b385d60d7a858c91b116542be2ca90ad83520852855c1ed01f6084a41cc53509a220e2854c16d061d20ee41d8894a14f22cc850c91b1231427e0538f5aa1370bac19b5099823e07fa84bc58b0e760dac3c35095855a179a804c1a920293a5629d859c9d270ef42004e919226244273dc8b5201d39e6063807b1cb539de34880c70cf23aca73ac8951ccb244c43848979206225a46ec4d10a5e139c824900e9077244c48e483989ce06f4413c89512261fc2412c1a103ad203645e880c8ffb244c3fe481b917622f448347d983421f363a283368f6b067480a46958b1e1a52317c3b507c1094601e82508b8b16041ce84f08537105c816424d8c6218bc295415d8ede002e3a28796801339ec0728e7f00ba39d411d80091cee0574748824d1022204c485890d104a20e4417829b05d2002c3da87cc853739ec02e8e7502ba3a441268813121a20bc408890b104a002473b823b0b8a0a6c3e6ce79058a42820aec0091cee05741418e808e170a942f3415d9d0e18d40728e7f00ba39d411d831b049a2044409890b121a20e442582e5107e0b8c1a183450e161c240ae85410ea606ec30ec907076322f43fb400980ba39d40728e7f1d0e0c9c11d824d1022242c40d883904ca002417142678a4e0fea072ce8701ca39dc12688111216209440d83b11d02017473a823b0642426413382651cf2170430e40e59cf6039402e8e75049208ec3e68e7905860b1473287d91cbe205474990090bea0b5c14c824e8fb31f6473d48158cce02cc15a82ae8fb3048412687b985aa0a6646e881281cb039473c824d1022242c40d83b11d023a1c84f80e51cf20b1473d80e51cf20934409890d105e0b5c3678e9520121b643338e910bfa20ea072c05d1cea08ec072824d1022242c41287d9053239dc05487b881cb017473a823b1d2a196c14d882911f6205412640e181c20044072429d8cb60a7240ec05b0476207413485bb0b82093c83e829c903b08ec40d881d121624344088827049e16f414e505b8a26145482d429d81520a72843c57d09e542162fa9000a0fb41d440848659162219221ac435088215ea836c6230bcd35fe1e0802887630ec48368e7b07620b1474a8d7f0db20a0c748507381521ed2836ce790f9b0934408890b104a1f340548e6505923a54733c65b200535fe126881311ba0b5a3e6c05d0f6a39d21d8c7cd12162044126c05d1cea08ec4688e97049a3a4c2fa824e849b017473a823b049a181402e8e75005600f401c80351d1a399c72f838709da0ec2468c23b0bf2093a3e6c3010606017473a823b1cf6399c01c824d102624344178e971cee1dec3ec8e931cf2) (ReplayFast.packedGroup 6 0x39c8c250f98d421162876c6010751438e12e825b2119434e3dd87da8f6f1edc3e850c388e60f9c438885d10fa22dc2cd8c33097212b48f4504f8b02111c48590bea08b1c6c3be503f876614241da8785185e1a5c237503980820114278491b8356019429549138e3605b427a490d8afa16c2485c71b0ce61df2481c1a5005124062c0839d09de111c222860508221a3a47dc4790cf210a422c888710f523de1fe91ed071a0e748f448f58b12430a479c58923dd23c62a391da91db161c87148e58b2a413a46fc4d1208923662c3903e91ab129c86948c98b2243e245ec58721d909462fd8250907f161c8844241848220fa129c23b04a50ba62a39038840f16341034265847a0992172c24105c90b8e12082e8853f09041714269847a09a211fc23f053d0e5e1c0839687330e041cc439b87020e6a274c4d109d1093e11d824e88b7162422d44e789a2139a271c4d109c5167e2c3859e8f0f162c3c3420b8b1a082a101c58d040508262c682088f13162c3c447858b161e123c6c58b0f19117e2c4845e88b3162422c445d8b121172452c8bd114921ae45e886a90ef22f443b47bb91f61eea3e9c8fb0fa5213647d884c914f243445347b7921a1eda430c90d10c1204e4868812918f243446c488191da22023f1c8ed0fc51c36481870c90db240c436415f9206057a457c903120122b648988ac9143244c45047c592261f1243ec91310f9228e48d88ae90b7246c45147e792361f9a3f4c85b0fd122c642d88d490cf216c43347eb91621faa3eac8b10fa9215e47288568fdb23943f648ab921622aa1ddc90b07750d6e485835a9187242c46f4851921621423efc90b0fbd1c3647a870c918323dc38648af91e21c32456c8f30e19171e46385c6915723042e348a99192171a453c8c30b8d157e456855e914b22bc2af48a39152157a450c8ab0abd143e452850e90db228c287486b914e143a434c8a10a1d0eee43483ba8fd721ac1dd47e990da0eea0afc7eb02bd1f9e3f3815e8f8b1fa40af400d8f8a00323dfc7bf00191eee3dd800c84d7185c11e826a8b33161c2cc51fb833208162c68204a3f314ec2cdc5870b3513be2a2858109dd47de0ce82148f17162c3c550138e6a404a872c58f21c946c625391b0a25f08bc897429d847e0a72814c59320510ea61c383a8875f0e1c1d7471989b61c620b5c4dd02d516de2c785b68b6b163c2da45b38b1e16ca2d8c58f0b6113de26b84f689e3135c27844f589ae13d220cc38b08310eae1c383aa9cff02c47ff43ad870e0eb2235c59108d516e62c785b8878f0e241e342af848e0aba236c59108d911a62c8846888df164423744718b2211c23cec5930f391e562c987948f33164c3cc40e581ca39fa17ec24905f908662ca82188427165410942158b2a085210bc595042d1e6e2c9879aa3ab15248ea50cd8e7e433240ac2471029409e2a49026a033165480c5191a32230d28fac10b1f3547ce0d4821b8b2a086a8f8c6910cf23d2a8f7c2030ab6116a8f3d1ed185e10041ff84b5071a479c61651ed877a12a42005191890646440858c2ea3d719e47bb51e9985a30bc8f3c67923cb101c21450058a76161c0e090e12009478e20784488ff31fe445f51c788e612cc25391c7185947862c883bd0a551e5e2c98796a3bf42ac5d651dd8ec230e28edc1d703b605f404150ab8b2a42aa8ecc30f23af0bac60c51d58b1e15fc25885b2a3a719e4488516f90e21fc40dd850b031e0f945d6849922dd47460f090da910722f4441489b9136245a879c58f21e53a561da903b07c23996732887c92231a5c37248058b261dbc3cb47f79cea0f7a2e2c5871d2913ce8e88c310afa135c2a0858d03c2063c2e2871b09e613bc0b68c2d037a1fbc3fb891b117a2014454890704061d6c07387770a06157c2028407205a30ba2e2d1d11862135c2a0875d11fe241c48988bd10fa24443fb81bd02da17142788c2d071a19e43be855903fa10ba8e8c5410e4a44d4047875ca39f15043929135011e1d62080c58702da05fc0c390e30316086c07dc0fb020200a28e6c18b031e435c5d651cb85d644e289ac541226916762c3859ca3931f6460351c7a07630ba8e2c1ff0ab61dec21751c3838218743ad49198442075a44ac7330ec2162c26885330e4a1d4c47e88ff1236244c48c889512221e14271877d0d420e343398679185e30b48e0c40f237f15fc24f8442a37b15dc33851bb91fe1d4a8dcc34b030a44f28dbc58d031e08128dac47d232d46ce0b690c490e7128c221485d920621ca401c85d100546c635e902ea35f041c0aa51ad8eb623f448d858b12321e1a85ac593216920f647d883ca2f745ec56e51058b1e089488251ab8e8a164c34b879ca1871b9422c8673218546a62c986b90f2a149408590f8a19316541de84a92191469e39a875a8017165400551a5818210b28d1c5950ad208528d0c88710dd40be2ca902ea33f0354014502f823240ba272c4d109c946762618230a33705d441c51998a1a1d6a8cbc3b507c946566178f9b1859464e3758901120623a28c8c48f092a120c6168c2b206e30ba3e1c00d11621f0a8c7c1e121cf1634873518d831e06f28c5c4130af546262608154a30f1cc419b5185818205428c1cad9018e302a8c0c2eb062140362c6836b201945fe39987351872301c0aec59302b945f6268816d09cd))) (q (ReplayFast.packedGroup 6 0x48ec60342df834600a2135cb551866079c61b920d116e217429d810104d639ac16f8341244a301a135c1e702022d540db826b1e9e130437e8c2b1e920a5c1ed907b1e8947c661a86910f6247aa877c7330ec21e1a784c18b031e2eb485590ef042539c62bb8470876f19e437342df985a30d434886791ce109ae61691f11869079e080826b0d2a30c49098f09186e079c3928f67061244e460c41e7820209ac2d985150a2e04040f3826b0d2a30c49098f0916aa30dc1a08c07067e1c947b38309066d09ae1358b55186614ec0f38101186e0d0460391f9116622dc83490df05be2eb40c7924500e206ea16fd009183109ae5aa8c330a76161c0f38101036e06cc737809d185630dc1a091f902e622cc135883105be1ec47b442df823a1b3c16f8f3884d73754837881f0cae3c9c145827d1ec23cb43a6826b076e227a923c60b07593c4e1c78f12a48b078446c82030182039c0a75243811e138a920c40f08d1079e920810103ce1a547a38f09186e30c4392830b1ecd44a629a872509ce20e4823850d2251490608081e70d2a30c4909c17516a90a1e39a853509a21c9480988fd11fe227c82383cf09c5079e619828703ce2d5490981b8850f079c61b8101023a3d1c737828d050e02747b08f271e7230ac31e80390c7e0a66800829905bd48fe1da9229880e116a0f3c10103ce48a45aa523d8ab6116a914cc330a76166c45b90df037a46be8e68c1883cf01c408081e7235e2eb20f3d23d03ce30c20f4c0e70405079e0178b55036205b40388c330a76040408e89d513a2166c7b488b30f6241a436792291e72055461582df01ce01d4418820303ce07a43dd523d986604045aa817516aa14ec7a3859b116e437c0de8193245b0d2460352278e4a45ce2cd904909cd3e3e0d1816a9f1739d41f04101823a2d5461b854102023e2c8b98341244e08942d784b9097e130c2568bad185630d461781e1031e18fc1da83e510de41a410180f51f1d489e5aa8c37244e45ce7c581010292052c5aa8c370a8248b411284bf098612b45d68c2b186a30bc0c7863f076a45cc0e0522d96aa30cc8fc9005116e064c86f8c0703720d240fe8e5c9f1704045aa8c37023a3e2c1a0922d0b5e12e425f84c3185601d47c7cc35185a301c34886791f660b54418826d103e09947c7522d96aa30dc7c592278682301c0808143245a08d27e0c4f720f60c5a7c5c10116aa30dc08e92270b5e12e425f84c3185630d403c863f186a30b434886791f823ecc7f9828905aa3e2c418906f0cad489e5aa82350202050c9138193245d489e5aa8c37244e30c461991f9116e437c45788b510fa22cc2c382350202052c0a18541037a05b40b9816f245e48ee443854113aa274439a90130eb61c6c391871d0c6a0fa461580750c7e0f541ed8639186a227c25784bb0aa630bc616842b08521164061865523cf1f0c45443e98a8a130427a8c3507d2479a91cc2ed005148de1ea889ea46b18041d652338da211628ccd0df115e15048cc9110a46318d431f83fd185504065aa8c37242e04028c2cc07067e4612740c54102ea44d447bc827037504060808b55186e15049138c311d0208942a18bad121a07840c781c10fde41a4850820301ce23dc3cf8c390e661d8486d8785180e48ae34b920f84da0b4a47bcb55020230dc2a08e81044a2eb40c781c10762241c3fa8875186a23dc04e8c2b0c7e483c1f24e8182022d544e989d7186608d4802818b0326301c1a48e81027e021404888e482032d5461b8101242f0cfc1a09185180d4806136833aa3df07cc8aa51d3a42e1d4a8c2d1e9183104060388b55186e489c61881010afa08942a185b1175a078447b8f118f3e30e486d8e499832301c720c34923d123de5aa8225175a063c0f08c370a8223dc0b681bd0fde1fc483487fd230923de61a8b55044a2eb40c781e1186e489c618857d0a86150427890c5071a1c6c47b8c2b0c7e1d7447e890520d221d4475820307be039c1d983b5185e3e6c23791d3185923de61a8b55186e15041128bad031e16349138c310a8613cc8b58635185a480434888f7080219e41a4887d07663904603873510d104065aa8c33046a165461b92271862274c4eb8e490362064c6038c19069207bc0808f109c9301c45aa8c37244e30c461991f9116622d443e88b7115e392486f82350a8206f40b69229185647bc09d922b245f301c916d153183148ae06091f9116e22bc45a887d1166161c2a0873520261d6c1ed83d5113e154c71b842b0ef630b421f8e40a45322d443e88b3110e151432791ed22d610041fe8c2f185a0ecc1c6840708b644242154e49986e30cc2c38b550a8230d43d88fbb1c920d24603873503261d6c44f86350c7e0ecc615854523cd489e0ba91350e4a411c41c88b5031e47e45d682251865489626084af185630bc1da83e50c6a4882908c8af242248541c6871b09ed488e3d8815ca44309b414a521f8cda0aba90ec7252025486e4658836a42730dc2a090df2425486640d859aa42f14241ef52158c7e1d72909c8b70b35484642e88af0c7e0f7c907c5090eb548362a0859aa417101c22c52098c6a0a5a903c2eb0665481685f90c5030e0eb2901c38d0c6a0f7a900cc2d186a1a4433c8fb8a1a7434c06551ff820e454a8fec40f08d547be0838150a3d30bac8edc26d0665461610181ff2213) (q (ReplayFast.packedGroup 6 0x150c618527b96aa15fc61b841b0d9e274c4eb83c90a92193c88f879f187249ec618916b09de0e741fc83c1077e19fe396872b22aa179c209867f088549ee39987610a821c9489a8893208e225c85088ff122a1e143a9877d0c2649e632a85eb0c8619f446388cea4ef223422e5275985a30ac2d88e990a8630c41c791091fb149ce3b092718e661e12936c3cd0ea549860739260a4cf134420083fd07660e34434904709c545be92a858f02022b745aa8c35046249ac2bf926d185601ec29f8499001230dc31f916f1862135c2a1890d0f52499c30ed2170c3a469a8b7c63f0a7e05d489a904722dd49be0f7821aa2cb0104050503f8b1614fc0c9873b03761fbc850889f076a459481f526b986a2b74616849324d549b62a4858f02022d542bf9027186e1ea48eb8c3109ae24048b584ef073a011c06d8413016a110c3b6872d0d1d475e0ba9129067e0d0460381a90e8a475c19b526b986a2b7461680e10d22031c934c6791da5499e603874512363c22932c5ff202e498e2ea872ea4c303c4617840f24bf1b2c236525d87ce39d673a84e2a4b7202444588f2a4b3485c30e9012a4af0ecc7cd5255820208e2929c50b0e9e0702928c03f01be493e00c80a0a3671ccc3c346698e3646ca232c66908ca10628d3c341234d49361de846aa45b0e3c8c8521783260d040e051df8e66441a89fc3b508b5017602e8296a21301141d54f09a0720282735c72509e718fc89f4411882215ea080cf09185a040423984f322122d5473586951862484c6158475185e30dc89a889320d248b40aa815300e2024474080e30316063c8ef5213813a193c0ab815507fa012c05780e2a21339ac080847309e61a546188f09185a2d5461a8691091611e433c8c2b185e152404e83bd23da0fec326908d02ea013c78544f389e639ac1128bad03c22d540c7810108e6484c2be8c31221230da8ecd06903d113ce73581011e1230b461a848b185611e461792170a9202748f68c370c9a18d423983bd07f608945d68b5513a6275c279833f0682301c8ec8c31074624343d487451f7a240e0d58902a42f03fc14d51d989be4234871804f23b13c26735810108e62d542bf8f090d2a43942db8c310a5a30dc90b879f18721c9489a87330ec2492e4499047112e428447f891524931e143a9877d0d2e491631a923b8ce61c0290bd0e50a2647546158c3508fe47d46174f459e8a224a784ce6b0afe08945d68f09242704042398e6b186e07845aa818f23e216c42a18c31221344d47409043112601c48349109040547c60f08f109e133c24617840f1cd615fc080847323e204ec7cd846d0a2616c436587a8a3e3103c2bf8449088a181c34786612193042c2364f09986a39ac1128bad03c22d540c7810108e611fc61591f12192039c1018807208e3c2461b51f19cd602742a48225175a07845aa810108e603040678c3713a6275c8218c31073a45ac1fd83c122a9410e0ba9043226943260808c3508fe30ac04e847302a13c264809135186139ae0808473186639ac616848908ee30ac617809d1e12042c0aa4f09820230cc7358c2d091230ac239809d1e12193c1fe8477185e08d48648109082e054402580e29cd73c24619810108e62d548f88c2b08fa30bc909921700e2103c29d89d313ae39ac2ce816d02ea22cc6189069245a11ac236851307861abc8ab90c6a45b039c0848bad244b063c0f08202a42f14ec0aa80e702122eb40c790aca427040461991f1185611f4617840f1e1211cc11a8109241b1af423651f19e1230cc080847316aa027432783fd071a0e74618853b201e22d482391cd82ea13928c8c725201e430e82484e2a15b16740f0901d91663d1683482029e1330cc8c881009cd714ec73580e702122eb40c781e1037640741014e6b88da1a5c35c8c390ec2167445988b72142437c3c2850d037523be8238879916a16722d4c38f09ca10a42d1c8811131079e1318292836322d42cd410183ce04045aa89d313ae06c425f84c3095a30ac61a8c2f0a7e0ed461b863f11de01c4042809102820f9443c87cb0b4606ec0c5818f11ca2eb22d1c4bf185612b461783b5098630d431f853f07ca21c482384b9185a05b43488679226a3ddc8618c310b52168c73547f7871e1fdc27248ef96aa04040f381b1098630d425f8c2b186e18fc2568c2f076a12e461684070d2219e47bb87a918321dbc7848341180e46ac3e4c4590dca1f244774f0983ce06c42618c35097230b433c810116aa12fc7848c19239a30ac2568c2f076a14fc0de84070fde1fc4443887d08b642b42164f09898612fc61584ad185e0ed425c8c2d080e05b461a8c2b186e18fc29f8c2d0d2219e47bb85a90b4605d461884f1071a39961ef8e65085139ae1c684f0836304045aa91af03622d546198c37241a36465aa853b116e437c90b81bc836330dc0f3810116aa274c4eb81b100e20214048809d0282051c7848c330a76483445b885d185639ac86f88b30b0e07047a284af185e0ed41f2874d113e07f46c84f45a3e230b2735c4a3097630bc61a826b876a45420d8c10116aa09ac0d981b1032648b4735426b82da2d540b9816f02ea30c47a28c3303ce30dc90688b70a7604041358581096a12ec6158c350f6248440db8e729e8b30cc5aa81e7186e483445b90df115e22d443e88b30a76161c19f83490382) (ReplayFast.packedGroup 6 0x30dc2dc879f11aa30e21f6cd9100d2040456e8c3507da12642498c2b23aa30b2437c38d0e3642fa1f6cc351b222d540808add00d24a9c2bf91d5185601ec29f83ed18621a542a1849f0b6a30bc1da8c370f5218fc30e83e5180e21bc8348887250e2eb40d48215043215e407391ab08bd0fb65aa80691b224754615853f02022b7403d8c37226a18fc74088990a160fb26c8cb55186e30cc29d810115ba364494991f9116e437c7588c2b00f6485c7244eb198662d540808add1b224a4c8fc88b510fa1b3c03483c90c9e4a2c616917b01c2031c8e38eb11d7217bc37d86f50f563acc75a877f0cee184c32188cd11861a9a951c52508e14a7606390969b232d540808add186630d424d91f9116e437c42e88af254630c429d92a70b024a2c615807b186e18fc1f2850b0a124a746c8528b96aa30cc8fc88b7115e4a8c61880690a8a13bc38d916b186e05b460c8d912026063c9458c06a54f30d40808add00d230b473bc0e11ced4a960c9834122214a8e5aa8175186614ec952929325454a965aa8175186614ec0808add186a126c951d227186d4a861c6842aa53f457c273529d8ea605b4929529b8e664a6634b8784a52f012c1d6489b91361df294ac58b03261cec43589230f094a4e239810115ba125c2488485185630b461783bd081e4a4635e8468a51f116488e8784a51b40e414b528ba0122eb293fc18f01e206ec93ed0df24b549ee2028428a4eb03ac61752518a520852780c3b501e23c0492d48f791ee139a780c85d07c9366642e83e08f9b10b42d5c5590ef916960d487cc81df064c1a08735242e366486c406980d2040411c85a516aa2b749288c2b00f611cc29f8f01095630bc25b8c2d018e3a541c685ab071e30c485f80e109e230dc0c3871b046203bc92c8e6124fe301a929c53f0e3613dc1c683e724a60f8292ac50b038149467808069020212f411c48358ce61bfa077c069020216bc11c40eb826604dc07780eb05ae1f0c41a4f0180d249542d585af0b4a30d40808add16aa49d4615807b24fa30bc24f8c2d0d2219e474e925124f63ecc76e8c31024240e4780928980be028293ecb5502022b7493a8c2b00f614fc61b8c350c7e1874603806924aa16bc23983b507ca21bc85091e118721d1493e51e18ec21ccc8f05287831e4a1607888f2a50730b4348928181c2492e33c924aa4fb1e5c3b78c18a4f7137c1c791091fb549d60349255096230b461a86790d2216bc0808add01c2492e0638edca4932234405517d8e3645f291cc7610f0948be2868756a3c31a843c251d781ce04ca8e2c349240146161c6863507fd45be221804b075d459e0209166a12f1ff443e81ff0ab610aa827c64d211940fe3a082ef0e313b462ac87849b3f0aac1b2490d812e0e8c1fd46af8fde19fe83490a10a1f425c80643ed90ea0f920d9c543121901a60808add24aa45bc1188069185a031c070867f187206cc2be85a718623b642468c2b11aa30da0d9d25522de04041188069185a038433f8c390ec22b740638b55186e06cc615807b091a492c93a8e5f1b3e30c42d690390142017c9178541207e19a492c41b3985a19fc61c8c370e66162c0808add0b1e274c4eb85490c9e235461884d7209e301c0d481b308f630bc1de91e107f21d043a383a10d5e179a0d9cc2d02022b74063858b16aa1504399864f209e301c1a4850f03521d8472f8d9f1da23b1c3a78ed70e5a1cac1f681b31d4e029c184914f07f10fb626b864f0b16040456e8b5507da13c41fc816d076643640dd43ed93a6275c1c683ed0a561d1c2f39185185e1abe20a86af08d146162c5903b10f62214850889f0fca1e1422b81328a1f040456e8b5500e2100428783bd036a30bc23d8ec6a09f2d542a0810115ba031c0c9850f00e2496490b871b0fe2431485f87fd10fa05b41c691c48a1f10041fe83b3077a0e34617847b1b3e40ec440850e91ab193c5aa87330ec21c9489a8893112e428448a87850efa1a5c91d467f82022b74063858f16aa1e7c8eb8ed90aca123423d8c2b11aa30ba034c57f186e163c5aa927b23ae30e49258c310a862d54615810115ba01ec9258c310e661d8433f8481185e103c8278c070692461403483a7030e13c2034c40f0ec2274c4eb8069123a3a443be8c190ce6454c224810f01b501a63c2869708d211b4034914f021e48e28c2c7330ec2150438d90c5217e05b41c69249037606e4285874f07c6461443752498ec21fbc8c2d0a10f0a1a5c60c846905d6453a827c7330a82485c3f790a10f0a1a5c08c846c8cff2d54615810115ba01ec9258c310a82274c4eb9185209e49640c5850b180e49241f0838d09e242fc1a48309066e0ccc3a382730cfd4926399876110de21c443a90a11d222414924504f96aa15040808add185601ec9258c31230a496460387330ec249f427890bf02da061c18481bb0fe23a448278c1901b602cc1af527d8352135c3b0858b16aa040456e8c2b00f6274c4eb838d074a0e9c93e81bb02da4314395928107660ed42958c2f0e8e103c23486af0bcd4a065aa810115ba30ac03d83e110de227c6bd927f8142306402f9152a30b1ccc3b08b5502022b7403d85410e36431485f816d071a49f490b9185037149f63f787f5214221d43c283e10d2e0ecc1da9241185d492e39987610a821c949259134a3af30dc3cf91d70b62)))) (q (q (ReplayFast.packedGroup 6 0x2eb41158add0c5211cc2d78e9f204e127c6158c2f01e2306460380711cd5301e034805d04422eb41158add0c5216bc74f849f185e03c460c902718560ed46188c370a664ab4268858d0a96163c603816d258d3a7e61a806900ba08ac9418adc8c5330d46188c370a6630cc38d806900ba08845d6822b15ba49ac9308c19112e139c0b6862900e2027c61584991cd53066034805d04422eb40f08809040606648e48c188c5330dc9568c3100d201742a5858f03b24abc0c5851d22f218a2619c06900ba30c41108bad03c230cc0b681cb186e1c9474f8c0780ba01a41158add04422eb40f085330e4a139c44e880303fe031c616904711fe306495e87530b1a30d4896863f187230ac3ec84b1180e06643144c3380d201746188221175a078461b872518663a7e788806900ba08ac56e854b21e630b407080c71dc130ce034805d04422eb40f08c310a661c94268858d04562b7461a8c3300e2027c61584990c7e39ac44a925d1012222c61c838f185a306495e87d90ea6301c47e8199113e4a141d991fd093e30ba619cc3518621c9429992ad09a201a402e8221175a07842c6822b15ba152c2c781d9255e062c28e81a122f2301c86d8c390c5211cc2d78e9f18664654258849f185630bc1e780f1258e496a8cacc35185a1a4486e4c338e4a14cc034805d04422eb40f0822b15ba138c4498899112e41a44408915040616ac07380f1232918a661a87250a6601a402e8221175a07841158add24d6498410188071012411c45784e30ea60e3491843e9901e242202ec62907d201a402e854718664b346158537255a167445990a124ea06140eb503da07a1672966c62900d2017404f92ad030a074a954c0af01b518a61f4805d186601a49548c2b0a6e167445990a124ea061431452758a5249d461c8c190d76432a314d2a9185630cc29b859d116e4ab445f87e510ba01a402e854703b201c404c809301122b7411b84970b2a30640f792cd01ce04cc0638c2d0b0218a41d284f0a59b274c4eb88e48c5330cc29b83e900d201742a384d713a6275c2c084f1071a0f841d983b50a5630bc250840f08d215ec3149050a55b0d5c034527580d206840ce9275180d4aa6034809f07d2193c02e92a905d149ee29284009d3b01c40ed4e57a2f21d4a72ac3bd08d10fa6034805d030a1ec46198c3500d201742a38587186e14e42ce88b5116e22e443e88af10ba23ac1f48c2b092a18fc9568f1d185a1a4433c8e551fd6395c37284c5099e1a5c04c81d3255e3a749638143079e49ec2384f1d8b02431c278871b071a474a1f4cc33186a30dc29c859d116a3a4443e80690f6201742a3916b013e30b4348848f0cf23c747f583e90e361df40fe92cb8ab210b21f4c0690a8e45ac61684f5071a0fbc21883e9018e2b72964c8af10ba474a2d5c6790b5610a2962c40710b54b0628a852903a945fe02583aaa2f714a40eb50258aee11224eac3b524152746082802891df23bc273431f875e181c224405d80ba30cc618900f116a411c618816d0a5e0c7c27340eb843603960868113005101768bd8c2b186630c4297805d185a12241c7859b116a411c812405da2fe45ec6158c331862039424b805d15b90396072917f22f630ac6198c310a5e01a42cd88b7115e0c7c61b92c503a64b0456e80690a5e166c45b88af063e4b140e98071116a411c2739025072a22fc3f286cf13aa27440b881fd01d604cc61780e725871284207920ca58302640345285876a4a1293ad0f517594096271831f8e4a30da0e3c4a120490396619917b185645fc9608add092e30c480788bf0fca14bc03489d313ae30dc91380e500e2071c0448093259207f409980e711c903966198c310a5e45ec615900f116e22bc8bf92c115ba125c61b8725258a46441ca922d185a489c45f87e5116a22cc36784d10b0e01a44ea89d1259206740ec851502e2306495e87530eae0f341ed889f01ca1eac74c92c3094249d2072c069100a1f648658c070dea0c7c07252c9986645ec8bf92c1046d4b1e03492af03b2062c28e917910d94b16034833f0eae1cd41a88c06a587411c0fe84e6a58330c402e8c2aa57f1af446451fd8a160ed41018c2f01ce47f202ec0690132403c45b88af0a5e0d5c61b8725245a46446168c1909764af43a983d700b94af603487330e6a472461c405d8c6a0f6c02e52bb84de01ba95cd0b10b354ade04c81d2a56b077c10d52b388be049437452b185f21c62957c5130a4e07628bfcc33186a45ec6158495186214bc2cd88b7115e30dc3d8863f0e4a1d4c8bf8c18a55b01a419f835121fe1cd46034e6b90ba22bc73552ab8316080a954c54d0a4e067420084c1046d4a9e187905d062d4a4e44688b8a51706740ed52878a16116a8e3c477241546be1c683fea2f745ec61851ab858a0aac147825b005145ee034809f0a9a30cc297859d116a22dc82388af186e1c948c884e7071a0d5c0b6904d0a3a148c293917907fe18d43a94d918d9611a25aac6a108be117428588d58ab6080a1f6d0a1110e04063b086a10f0a142422f406987da36445aa810115ba01a446a8c310d2a150c2be8473097a12dc25585b5185630b40708c2f0dfa01ec29f80c71d2a396c1c69039217e13c4050830b061a3ac6031829091ab2d540808add00d22354615807b186e46bc74048d587da36440348549097a) (q (ReplayFast.packedGroup 6 0x216c42f86590c2622aa982c55b03c6079400688672607445c1cb53018cf210b2909c8ab10bd1156615805d040208cc22a8b5d184231742e28c612426303c97fc34723d1484e45b88af0fcf404c38d83532425115608e805d09a21f9c5af8b630e4a4644807838d16a622cc45a88b7214221f48238e91115e3a74273835316ca1dbc22a8b5105d61d14199835f1afb0b143ce4455a0d207842c681990e6a080c44f87530c6a18fc5ab809d07fa11cc25484b516b62d6422a867903fa10b23f3c1750fce35f4633912918460cfc8f44d7d831e05d40f0858d0d9e171447688b3116a0cfc3fe904709ce13941c6871b02ea07fc06084d1226a1ddc613885b05d6101420f835f22720c44628844b0cce35f23f3c1750fce304463392fd868244a23f3c18f02ea07842c6918f0b8a23b445988b5116e41a43fe904721be080c0ff84e709ca06ec052803300ae0e040ba84d1226a1ddc4f58c1510b60c6c20f87e721a54bee25586bd0e094be6924845ea5ef1e941ba52f58d761e62979c5650b614bc61a98374a5df0bcc2f352ed894211b2975c04521194ba61c5857aa5cf1e84972460d8c1a1cba972c34d06e94b8e1e68758a5c322c400652df8f424b7635d9028a5b7487440d900ea5b31cec1b59106a5af1ae423452d586c21e2a969c72524b14b46294821aa59f01ec31f861ca59b09dc01452c78a2e145484d52bd8e4a3a72423c847108a2034956c91f0a1d4a0e3998756a4eb09b4148526b8c9219342f347e98fd20032930c26f051d484e45b88af06821cd48d386351861477636582d2a39322a44328396a30b19341cf83f8a2f30bac7adc76f06c53a763b087330efa1d4c36887849caf19b42f348d581e2235422e4e498ab610b261cc2ad06c930de0788132986b03c41014c31916e437c4598843032606f40e0816d00e20c4c14a8c2f85c2098c1964c2da19e1e5a615cc2b16ba14ec62e4c2b8a6a14bc5af46c5a002219c40c46bf8d8a1afc2f34bad8c0e0eb244ac02903da043c109406983c2403202ec89500ba01a244bc3ed01ce086202ec18500b918a60f0820480bb225c44a805d0afa01a42a584f1218a182c314835703a640e404f83ac95bb0f7c82c875293a70f1c295489780d2017431488950afa152c862869509e24754615849f185e0ed425b8c350e360e3423984d70b1e30dc29e863f06ae0f7c0eb88750a4e241472b48959d3a017431480690a9622542da857f185a16e46188181112e130c25f8c350d2230ac1d58679071e3f6a44bc05d0c5201a42a585b50afe30b48878adc912b225c616862900d222545d6819d187201a40ce8c3100ba152c1ab89d303b642ac0f68071013e2b741098c2b018e12340878531071e3a546174c3980d201742a591c8912b30c444b8e9d02da0174034818106ae2254617917918560eac2988c2d071e139444990a10c5201747ad8c350f3e30e487a8e489eb70e3c36786790d223d6a8bcc54b094a027c1de904f87f6413c200489583c230b4314840722f222542998c36a2f330b4239847908ea11ec61a8c2b24262b7244ac58d09a2017444a8c2b071e16a42728679112630d442d879f23b92256314806900ba152c2c7809f209614742938895186a19e461b872522f2139c44c9047110223fc21491850ea54976078913ea3fb40ec2d184e2a32b220c4914e9d912e18a474e4ead89c6023e04787529d3b30b4618806906ae074c04c809f01262b740708c2b0756031c1c78eac93af22bc42e886d0eb60f940c5833f1d39225e3148069232a225c5d6819d23fa274e034805d0a96274c4eb817b030200a4044923186ae076a8fec069033a18a48f8c1ed021a084a44bd19502da30c4314805d23aa30ac034854b0afe16cc24f8c2f076a12dc61a853108e6439456e80f1186e1c9431f84e7208e225c47f925b0a1a1d4a8cacc310c5201a402e854b232a2eb40ce91c986ae075a8cac62900ba475461580690a9615fc2d9849f185e0ed425b8c350a6211cc8728add01e230dc1ab81d303ae01c40c58e6b24b53c463a9886b90d6241a74fc86d123d369e8348887180f4a1c1014901a2da1b54216462980d201744808629044247c45d6462992020174314857d00d208845d681e10b1a08ac56e854b036643cc88f8473095630b40708c2b185e031c20380f1076a369c22d888910fa22843bc842c920318a4034805d04422eb40f0822b15ba30d44808c390ec2301c0d98e9f08e6127c8138c2f18561a8407883b508be2244446880f12423066101850d0f09301e3d48901986a0174314857d00d2152c48081b31d3e11cc24f9027185e30ac6038c33186e14f431f871b00d201741108bad04562b740788c18980f0174603862892030174314857d00d2152c4808c33830a13c2480c05d186e275c4e980690b1e152c11586290afa16bc9358901185614f461a863f15ba1264619871b04422eb49308c19871a4b2460c490189ae027c8b5839d1202060c1fd83fd01b60efc32690cf016930ce02e8c078afa01a42a591028c5301a402e8221175a07849568c330c523c44034805d04562b742a590f3185a03840638c07013e12f4327854b112a0ff405392ae980f30b46188c2b071e3b3c30583a8912b193c25e84008c5330dc618805d186a18a461c87a9112a3a7c31f9027185518a661a8c31186e14cc034805d0442) (ReplayFast.packedGroup 6 0x49460838218a1a349442da85150a2e4342435c86b0eb54df619f81bca6f7152425f8400a4a315a42b392510f2d448e2c49122a2bf1c948af53798d761bfa99bc57f266d473e39a91cea6ef152425f85b8a6eb18fc7b853738326466a9b8c1e1236d4dbe457875a922319cc488536d897216da9b5c549097a16e29b4c54100f6485a9b3c119042d4d963999160a6c716241da886aa2bf457c27153618f463df293fc3b524fd4a7e39a929ea6bf1db43ce535d8c9e13041fe53598a2e16d2971c36b17b11d660b081ac89d314e49ac41bf89a213a4449889d208e227c3e588ff037e0f543ac50bd831e42f48db44f9809e4232274c4d109f213a49ae81bf0fde1f2c44f890925c54d761e783db113e23f43ac527f80f649fa9add0a70b354d6629985411739189631286230a554d5e5d0853b1ab94d5643e842ca6a71ccc39a8af8a6a31ccc94f534f871e13929a6c7330e6a32a29a5d2190ead4d26399873516e132b6399873519594d1e2a088af21be1d6c28681bca68b063c5e35343871e47f29a0c0a90b854cfe25585b6a67b0a8415c533b8552179a94fc5330e4a4a7a99cc19320814cde25b85b6a66b15242da533387b63d7a061c0c30f854cc67508e6302563b8a997c3bd094e1002991c49b0b3d4c8629c88d89073027c1a881a1209511561998305051d078e02e845503c6317c9888838a5d74bac1fc53118f4a4bc27a2d0db18c520e662f8839262130c631a8c2b8e3630c241cc83918564b946074c2b83c2436c63192dd184120e61b887a118c6474460791e91841078e22a805d03c6089c41c8b61167e1e9461581e10f4a3d1486d8b64a62f152425e864f07f14bf635c92409e8b4b745a9483980ba078c113822f08aa3d1402e87a526464b940ba92fd02ea063c990932b262e20e2990c72526414c8e99187a525c94c8e3d2932f02ea4c8a3c3c1750f0d4cbe63792dd184d3d16113822f15d22ee47a28c6aa65b124406388d8a6170d045d452ff82ea23b288cd29308bd30ae9728b5093df1c943ab41e383c627ae978805c8f0f0d0488c4619867e0dd20f1c05d1856134422a81e30c32162c3c38b5f16c2403c3b088b3116a22dc5b190a1208e3a44457873323221c943c2877d0ea6139c34b8b530ce607e431a93090e02216c11984bb083a2d623c3c6190f0e27ac4f7930b116a403c98749ef976e403c98588b493d7063c0f08733226a1d8444990692142080c3c2886781ce48aa3c3c77f0f4e05d42c584d118ce403c3b088b3116a22dc83487fd208e4c2c86f84e5040207840c7823310b6080c0ff81bb083e039c060807118a21c9e25d81508c3318649978b608c33219c30c87a1209231a230cd04918c9078e61584d108aa017499681e312ca259c5af8b6116a2161c80787a1116622d445b8b6316ca428474888af0e66464439287610f0e1e143a987570efa0c8c18d86130bde195443688a311560f34466864283c705d497f877f0f4e4bf411181e32392412460841e38b1605d42688aeb18ce30544f589ef201e064c39d8761116622d445b90a1113e411c86f878509ce13940dd86190e421c9c1e7807700e631148d88c5908a61a8c42d88a903c607943e152fda5fa2eea996c45500ba07849968b6116a2436c997c7a116c94cb602e92ff23a2304460a9049a01e412489a52ff90ce44a41a08c130f42305a894c1752251219e63587a118dd115602e845510ce089c5da81e12652318c86d8c0f25fe3082994c7a325e14a0600880a090cf017422a928110ce4bfc5a9486780ba11549408227045e219c2c58175225a4a0499492e4a657063c0f0853502ea23dc2738893113a41a4401909904054ca6940837123d2309a993c25d20a1219e02e8867177a450c5d5486780ba219c7a28aed22862b6a433c53502ea219c02e531d8a6216a2940c227045e4c745a88b3f03c22aec86d8b650f464a048138b5716c612642c6819909a214cc39287350c7e1d4c47e9069110e227c10192850766039c7cd8b5aa5032aec367869125022d6298ec175044e08bc98e9323a6463d1497e53258d5e4a9297ed2fd17513d160c781e1208644d4740811f1e894c8e98b9128a63b089c98e8bbb2643474460a531fa4962ec298ec53502ea089c1178867984e1b3c5758bbb18de1e8c3b787970a2a219c34880e124963142433c57f204e16c46228473093e01ec62c83b524fd0036433800ca63702e40145319811a00a298bcad906822baa42fc5f723cd1156615805d08aa217c988cbb518c24c449848c20a62b103c989c11908e14c4662e8c2b0b3a22dc4578b5d0fce303a986c63506a630c242fc05d10be4c345db930f869a4c14611530d80ba403c45988b5116e42844578e9126162cfc5b187251d3a2d948a28b52a617411c89a8bbb184e4c261a39305a2a60bac981c33305860d7a42fc85f16be304463391c982ea4bf242fd00f116e22bc45a8e91208e21f445990a109a24c144b28967167e2d8c5a882230e4a464474e87351576139c5b2875309362d4c0bb876f0c7e18ec31b81ef06c60b848e485590ec61d94455885f260547263be88a30cf219d48e4530790be0e5a982d00f117223ac45b90df116a411c43e88b30b0e13440ba913509ce13945dd89eb13de305439087270446064c57581bb093601dc03d8073260a2364063812b0ef61ddc1cb86e70dd6))) (q (ReplayFast.packedGroup 6 0x16142c9859519ba2f6c4d38bd1177e1e0c3c086a50d42114422b8e2d179622ac5eb8e210dfa1dec1a98e2325c6385c3a8831b064622b44344cdd8b26373466e8e0701e2386e577836b1615381e2c8859319c637061b58c7699bb19542fa85910b1e04740a281491ae63884018805700fe1b4c228867d09123372290c5bb04aa365c15d8e070a42204484590751cce38a480185c30b82001c05482691b620b246fe45218476147c29085230a22094432b88d11c3600e4715843f014e37026e3cd851b8e394c71d8de789da510a6e4c05b04d1364e9fd88108b7709546c985bb1b92379c6fa82bb28eb18842c885930cc21bb43664de79bce37a434b85910b2a399c16882cd20ea02bc033882d28e7046ca38c11d05a951661a581da9be7186c1344dc984aa16ec6c98ded1be651642b5856d2066163c2ca83531bca0a4414b824504e200fc6e481450466072c18b830f0c0a1c4c17e801f004e0374a37c6830bcd516612a85930b1e1eac6fc4df7815e046a6f6c673057537961a492748b7709546c982b51be637a415285bb056a37cc6f885eb1bd21b7c2c8858f05ae20c441787bd103e231ca2c8de51bea1c0432a86130cfa190c20d83c9098e034c0a38d6f07b637b41d6860b0ef637da6f2c2c7058a36b46f2946d80b6185c1345459a2c637e22ddc24728b2379416282c30c4e37d46d686550daa0b5c6fc882d118616ec35484511bde1bf48b1c5930b1e1e9a2ddc2d7105e231c2c9858f0b76106c3bd8df70bfe1e9c37e8def084237b41c3804b22c64232a2cc5910b2651b46d694591bea188436686f31bf1516636a861b28b151b605985910b2a0b1c6fa86d50c360b5c418881f04d2015402c811b027235baa2cc5910b1e016ca2c811d024a04a46b78def07ee133437e8df8a8d7106c26346a78c261a9aa34c1e103fd519e297859a9163163c2ca82369047185c13486431162208aa32c05f0235518e01a8656a8c3152c2da433183320dac4238330838b07143ac545f8c2651762f893b3006a4002a2dd07b075a011414b545985b241fc13445bb8b76170433e54578a9608ac8725455876a11f422d54538a9608b40eb538384464e0aa28c11922a5513e1148372a89b00fc09c9406a8971984346544988d211c40a084cea88f1ad41e18468a88b160420784a10d0a0e94221544387ea180402283ae986f11ec61b54418a6e11f42cd40b782c602dc014543f8a6e166a858c4fb0a16166c8588204a87b14f431f92c888b3120c350943b0f0a13f4284859b25261162a1dc9211246223445d845909f6166a7dbc0450c020fd41d64f979f723e5c36f8fb69edb3dcc79f86df1ed950e6158804901c550de50a898d068250d65538a1526e62632a19c3c90ca150c6292851507fe0fe40a584caa85f004c06e542d862e50ae0b282fca853004400f8188a84f003c00d8188a84b27d44fc9120a8472b6c0638c1ca8432abc31f8a84a83f41bc80051738a5e45caa0ec7e5117d506e10f8214a833031c09b5417893e16c2a0ad2b90405486690c875aa827022401454118afa150c2da540f812205529dcd3b9281b1e643cd8743219d4ee635693b8a65f193c997410f822a043c014540b81c23ae2a04c04b280f02bc06e54058166037288ac4f511a70e3488a47eb8a76125c03d859b21c2485a30ac3830c2a1fac4698642a80700341cc4051848a090c149404d809a01442785401a1be22dc2e253ff824a0b529fec53925b119a645790df0cd143fe29c8495243243fa8b5c54509de45ac38d816d26714fee83a9002a7f34d5445a53f78c72030a9fac6470d6e1c129f9c55308b14fc6405888d1012163407883b510da4fbe2a9845aa7db1b2c81453eb8a8206f2967c541259d19a62a0866920254fa62ac84588cd319a40de53e78ec219e42a1857d0d2a11cc20391e1123a21f4748842910de1df28cac4070d4210b48ca8784a6731cd499c53e58d1a0b029f1c1ef04654f862b3856906c94f7e15080d705794f7615082baa5ab0dac96a8068a7b713043278400a7b309c431953d7801e03729eac0c7091a04ca9e9c4cd2792132a9e8d019279e086c4728577078a11aa9e7c527034e11ac9e6c41700514f2e237846d0a4e15dc10d53c98a8a45aa9e3c047009613c29e2c0850206053207dd39901f54f0e35b82cea78309bc16540fb81f6100e9cc8219042e069c20153bfa2421e6a9dec0fd020600a29ddc091010a00a2980c4932601484e86791278f2e449c3cc4409885a10c4204921307314ee6359912118594ede20380c711531dec21640c3891214ec2c39005037a00bc1ea807507b6227c2a984d5085610a433b80c311514ed604e8154a767190c4588818a763088c92841b190fa06c29d7c1ef042d4eb628b852707fd4eae45b91f8a753404c40d85c4a74f063c97f53a5878a4e8e082846aa74302741fd539f8c160ffa9aec09d26b91fa61e686150fd14e76163821aa73742c48fc51078e76441a9ccc1eb034608529cbc4c102ad3e3e0f58f8ea72b0a8415e5393867e23b29c8c22306f14e3e3ea88d288c31184265538d832623b29c5c03f01b94e26203845ca70f1c6c820538585420d7a9a2c5750f3148ce0c9934485bf069c16f50f98916101c1da90f88b53122c20392330b514e0e0838216a6db15fc9b653818a6614f45ca537f8f4a0de2868c7a321a1) (q (ReplayFast.packedGroup 6 0xd402ac255057100d600282a3006a095470c85910b2a37aca318813105e428c16a8db3023a04ac08d805f1af100d615182470ad615b402a9033000a03042c7859504aa0b041a992f106e602042308035058a37a46fa8dad214620c4416882f0fa61f7c46182e708a209b407c823288a3144427c829681f336b40528de9024203042c8858f01f20a5c6b781510dee00b402b807f01960f2420d84c481f31644142814b1be237bc30986d908a21aac6e080f889f3072c0fe8dbc810316442ca82c3051e04fca324035800a518c409882f00aa0d4c1b992f104aa030416082a3048e15ac2b690330b26163c23082c5006a0a5c27c90a31c521e9c71186130d9e1a2434386fb28ba02041e48045075913e66d88db70f6636ea01ad463102620bc40b87d50fba00d414286f70a2213e46d88d6b02560b5227cc58f0b2a13e41194511850a17f413785230a220ba40ec817b03020b6401483110bc21cba27cc0a5018216442c7811d02a20b540658d730836015c03f83c909891186148947505a50b66124826d04de50ac2f0802880b309c41484055800a095402c88b1023a015416c43278a6e33f216cce2d1bf21ee4a3140819bd238847118e1d07ae517a02ccde300ab164c2c787aa80730dac5e54007864241da002c5bb04aa0c9c00280390062195c4088813211641d44178059000e0b046d1947500aa3682003c2550b760c9c00280390062195c408908b20ea204c4178059056a0b540928007058e0b5c36791631cb1001e6dd800705ad0166038823b05760ae404082d900b251d414940599c0a016413485c120050b662c8859505b202bc033947285b30b648398dba85b316442c986610c5a1b3436786f105b204940988db48103383ca3a8e0d20c637ec16493ff1b5d00e600283270b76095401c82bb057202047078d89053a36ec40e8e05050a39342f8824f08c2204214ec5910b2a147a040c5910b2a51d414e8e0d1b06020428f8db6810351d440e8e01010220b4230d07520e50a762f8824f1022204c83a882f053a35c423090731ad511862c782d70d9e1b8c004843d027a118214ec5f1049e204c41785910b2a020427c829d0a3f02bc5e8429d8be2093c409882f053a0b5a27cc5910b1e10f4378814709950a763718e0b1b6a20746ff40818cc216442c9862d214a1b3201cc0050b7600e415a8da328ea36842f8824f1022422c02ac055058a365202ac61704d2016c1638d8c8073001419385bb04aa0b0401c8813105e015408e82d90072204484580071b1205146ee40558b22163c16b86cf0072204484580071b12394436f86e11c9a391c1fb84cc800f1b3c2c885930cda0b1436682c70c22188400386df1b72372470140079c0237246db4005864e16ec2908751000a0ad4003805505ae1b540408d8480ab047402a82d90daa361201cc23b04a2195c12788d1007217c42fa858480ab04740a3805505b102062c8858f0d9e1b5436c8055099a0fdc7254007856a1d4400382d700ab1b6c36a8e44800f00c432b88170faa219405982b50ea2001c1e480550102047409e82d900fe1b5402b8db8810316442c790a50995015601885910b2a106c06b843901020b6403f86d500aa015c27c4081806216442c78595024a0a7411981af05ae020436a805509f3046c6dc429d9bb6374c2fa8396800f16442c7800701ae429426640078b22163c2638783098900162dd83270a421d4412a82bb000a204440b908b20ea21943ea84f90b7a17ec01e829d0a3e001c1ec865b087a337232dce671c15001e2c88595072e106c66e8007023a04940988db5015e046c02a80671be637fa003c2d900fe1b6c0038e0b047f196c11f4cdd8b22163c2628d670f071b3c08e82d88a3f01c42c8851f0b1e14441e483fb07fe10f437c84cb023a052409e807f00ae36aa14ec5bd007a17ec3a8829d079221a43c1429d9a6e0e5c6b486db19ba10f406b829c9ad334dc2c8858f05b204746b3829d0902125c6ac86891a85359e2c8858f087a131a14ec5910b2a0a7269bc5910b1e165420d8cdd05b204742638d37053b382c6c0865b053a08fc6da80a328c934de2c8858f092211ec2468d3699bb16442c785950d9e1b6c2628e0b1b02196c14e823f1b6a028c5e8c13928c91e0e7338d711c1a0fdc70586db05ad13e6002804b087e181c1d683c910d213e2002c657000a093a27cc607009610fc1d684f90cb6204483a823f014651c406e44f99c1a1e0c27c48698be21b6430993b3049d206636c87c78c26190a3c1c3ef1c161b6c09882d88b7f047406e45bd9cce382227ccd7107ea3832002c5f90be217ec2df85bd0bd200ac0018005006200e427c823f105220f43c18dc31c7a0c241718e2e8f0710fc1d68783014e393c7db8d8a8f0735b41fa8dc48ea308ec418882d20de41d41288657049e000c01880390bd216f42f885f90bea161415a823f09f338246df8e11087e13b427c45859b8e392a290c3270b76161436782d7106241bc32b8521049d16162c9858f0f4e36a2290c5f91b4a17c46d085fb1b3a00c401c8d691bce363a193ce190ada15ac81985210b76365c15a8e270bea093c408908b0b0a37f43a883211c2e0c9c70983030ef638aa3a8d07704ca186c02d8e29058e36c22c2c2b51c4e0b141618e291b6209b432a85f5049e20643e388170faa20446b3823b0b22) (ReplayFast.packedGroup 6 0x3ac40468296a92b150c843924711a1524e1f89039075909ce0428273051d524612182470571523e14b926b29155236081826f059d522e14b828f0c4e405aa44c7a323ba16d2a43c7a306ed521612a82c0a46b0fbc91a54838a6644da432c6cb21950e6601e85fb0732205e43288170475520615c947f8cce1a32a3ec5fd0ca251ee2e9868ca8f31e941be54778e221dd2a3ac3c1011a0ffaa39c18f208151c613782929b571d846d554658b96176c39752278e6a489aa2fd443065d51760c78c34a1df1d143cd4dab9b5643baa2cc26d0595514e302860709ed510e2e685db0d1934e6299853d1a71187e30f90f4a8730ce4041542587821002a10c545265d506e23b859aa82f411c89b54018e6a0d040cc9040a7ff0cd43ab49d182160fca07fc0ff13a14fee15383648c3f107448e45c781ce0532197c6050e5d0cae195832f05c6187c2e352ad90124ab29e6c3c508e11c263848752a76b12bc35e90c8a76716441de8464a7030a84166535f8d7a11ba9acc11700514d5e2bb846a906b18d441a533985a60a44021928881bf0aec06f4eb19d620a5a98ccc7300f62bba971c25f05814b3634085e6889b145422652599bba0954758ceb1014149361a3837288a30b4c22882d0a493193c921c2551bc9475e169807123ad38762538e1ca45b11dc68b52278e6632c2910c3412671485e5088a150051485610180e708e1458e2449162a3bb1454402441d9d22411c299872509c6107471450c389120e3c861859aa38711b423883bd099d46fea25935f0d19417e2c9876f20be0d928dbc38d09ed3f067e090c4883b10743be51b3868246327e0c5451f81469e13691dca32b090c1874b2389122c8a8c9c635080146461a69220a2f7025c12d828ea2eb15040e0875b00e218d414a516387b610c2896c25d062d438ea00918ca1a3145428b9200a19b40e40ea4e938a92129474950a5880e03c4101924908b5428e8c9875aa127404c195816d0e360b8418a508d8e8e0f0c7de5063a4d6152425283bd07f210040229318a0b346cc2ae91b686c315041b04fe38ea60cd619a877c9f33191c32590ce9f2f1aec1694e758e6a1ccc6484e5984da240c15182ca9ca7216c4734e51869209541474e4f871213642954e4d819a034c0144e4ba1c60a5a70bc5331c2d38be08182771c5d391e178819b02d5391628a917a80df067c0374e3d87824aea19cc249048a0ce271dc51322e938be1e0806e9c5b18048464e2b900a451c8654b2f8926123c23c8b2e9c5313444504e278a7a0e3c3928e7507bd388e0c28e0e8b8f1f042e34e21834251623aac75509fa1d7270ec6bd1ca9386688e93889c2f490c3ae4e1383420264a2c489b8a66226a708c74503420d449004e0f86ae4ada4d0c317061e1c4c17e499d933a26840144e0d813e0d5c0e94e0b842e08642b493589c13042c254924c9c0f19e431f848b080e0ed43e44e058a9212942d94e038cf22ee2700c38f22bd37fe10c82170a2e15a42d94dfd835208626fdc5130b6537e608586cb08dd37d686288d10e360e343ae905907bd37ce26093b49be312b42d985130a2e11ac2bb82129bdf1d14a124deb9f323e5a6f4c54124b1379e29b922c8c3b150430e47f78a621fda6f1c537242937761a98d6a9bb713a49ab490d8a8a24326e9c52f232137362a091a69b93150490b415f89aa057a3e2c4d50f89228e26988a29183134c460470d89a61c32456c4d311590eee1c183ba9b8f15fca0b4dc5833a506a0e2c0610389370e05994389b8315049c04251868e4b1a11dc23b04a136fe2c5912c8cd7067433548d18a8623426dec22721a136ee17990cc9b730d3c0d094529b6f11bc23683c527991bae2cc8495117223ac3754d6785d6097412d8d669b6b1e841ba4db3845a5042335c21f21ad119626b866a817715ec05d84649b631d1484d48fb880e23ea32dc65b062d35ce24884311ae6519a6d7c40728a927a61c383890a8a4e824edc9db0cf227a26d6c35506e536ae48e8da99d221df26d2c4792329368e1c3838b237d36862a1857d217d36761c58389095a042c2354d97870e0e2c2bf84b9088536561c383890a9212fc9d04d8f870e30ce2a38c3291371c9444d4d81813e36026c6cfe11f461b547f14d8b81ce3626038814c9b0b263c31f89809b0750845564d71898235c26c0c387071215341ff42058a1a08126b6c7451ad92a36546847709122a02546ca8d08fa29fa6bcc477080e4fe4a334d73910222e26b8c3870712026c2a683fa9adf0e2c1c492d69adb06842954d6b84aa0a5a6b4ca57071e29926b3c33304e609d418e905106c534de12a831099bb03fc20b846a8b530ed429f838f02ea13943fb8893110e16a244dc89b09cd0ede24983b697a30a8415d830706bd23462be84f0903b031c5d847dd8542098415c47b98a72489a3c6cc2921b630123c1c35306e51d4617083308e1318d46f246f18a821cd40c991a7068223f4421832c8d570c5c302865b861e1c4c3974611800a01722e0c04b0c0e424a2dec08524c116ee35b86b10bcd16166918d1d17c632242b6d3fd1a41148e18283628a430924123836686631cec198423d847a418a28fc145046d144638482e289f34ff44c8446180fe1f5440b4459880e1d8422c445185464b321b0c18f238503e617f83628103195433e403586c21e32002c0050182))))) (q (q (q (ReplayFast.packedGroup 6 0x2dcc65b818f067e23b40b682810a8a14e42ce88b721be22d443e88b320d229443d88cbf091e3da425483491b1655cc1c6871b09e9362e65f8cb90cf2123c8f24a5183c2063c10180e7038201c48c44a4d880e4a82140c33f0a720a042ce88b3116a22dc43e88af21be2934528818f25fe342452f8a630692322439a9563275129465c38de7171529365c293a719f90a0619f8539149a05b48718b87170a078424488d901820a041a49162850314e41a48280949b137c19f85391b161ec49fb8a4d0b3a22dc457834922c629449d48de31919294629c871b0e4629428b1cb69171e1cd487f4a518b3a22dc86f88b320d23c3c0f0833f031e05cc0e0820300e2039c0a6811d2aea3d0417f82d51e52507c4184a4d970a33e45288a4d1a02063c47685c502e619e424788b51eee21f4748947b29723dc40fe86370c764b2c204871d0ef9362e19f853927ee55e41a4859d116e22bc14091630eae1cc47158e748503167445b90df116641a40f0833f1b162da40cc92d904062e4c07386bb029a0a0416951638e3614e42ce88b7115e22d443e88b320d207843bd805d04aa0c5412482f122c62e1c642818f25b2080c68880e72aed458e0608489086210b41c68405080e13d4289916312fe2e2472684af2745458e244842d080e063c802820300e2458c0738dcd02aa12bc6434d8b83c2063c0e08d8b040555e629c8b8503c2063c2e288b320d2080c073805d0692320c96c8d052aef1aec81a5575862a0d7c158805ca7ef4fdc1a4957396e64ea463853f7867e32d41a487230e3a288c50f8cb716e631c40c785c50e6a22cc45a88b710fa22bc86f93f71b9955c639a8199113d55be4578752aadb055c0a684af01ce36bc6895439869606840e98e45287155ae45d883eaad31a5c939501f831e407c1015567896a0e74222556581220532725c09d0c9e392c9ae503f8e5640faab1cdcd0e3a1c8c9fb5561869254caa6ec48b29b927be29989eeaabf1c948e9555d8a7a3802aadc0c71d55556612a82a105221bdc15d5557818e0e3c46f4e4783e2391a18fc31f08895556049818103a5554e25c86949b3f367c0144395872a13928a3c579228d55467228e2aaa9f125c09b51478e8a451a1d2c72d074a13daaa6c72b0e31552e25d8152aa93103c2518448a68f05b49a355478d223ddcaa08c0aa6eb52e49ba55458cf231b2aa1c4a5193d52de2bf84b70b65413e0bd8181209e149c6bf81db054e52da8c5ca11142a462c90b4e17871a385a6c8c5651b21550633c8c12904b0d2c4124db1869236c2a9fcf6724ca3d82a9ec6790e4a54ee7bb945f1ef952b61c794ad13a954e69e380dca98710a4a61877caa6f0e8c81c93c7009a014a82dd05b0d7212ac2b2856708d214943ca49d588ea2752a9ad0b929a154ce13695318e8a0ceaa97c2eb22f20d7c123831caa5b05b4a41552b9afe021c1fd43d387a621aa6fdc57f093e37ec920518b863a462aa94c49f0b65549e25f8694aa4b152c2d95523874a3682a90c28d1ec136666cc88b6a69714e49a5550582ba54143d8551f85425162a8ec79f266d48be27f922eaa371b2ca68551981ce0b428d7c3b3235d119e233852a8ebb18fc29e88af0eba142488055178a5238aaa8ac4c30f3e16e28e9c48b23a5544e15093e0aa2311dc914550f8dde432aa86c6b92a05541e1b58c70a95b52b4a83550b871e541a8e9c38f0c7e474aa84c407122d52661ab9498aa0f14cc27151ab8ede432c8d58364a65f027c997539f8a9a027c1ab8255255e196c18b92a7273d54163d586f52a071d1486551d38a7a474aa80c1a106a20762a7fc1a1013e0d4482654fd86a24adaa7dc4ab03653ab62998eaca9f309b414954f78c6a1c6c3a954f582da0c5aa77d4ef0af553ce2a484a50b61469615d82b90ce64692a78c7452995474e2718899208e21d447f91d2a9df1dbc82f836529db19bc20c54eb88f640eaa74d0510af54976076835a9b130ed4732491788f6116a441c48d080e497243bc3b5080e122c4878917110e220c43b845b085a465c07380c11b11539e31f8dcca9cb1e7c96e54e38a86421aa70c549077a12941fd54df84c20aea6bfc3891afd1f3643e8e910f99537631f934f0fee411c28488ff2201536e3f08134a16f123485b54d98a864f1ca4a52eb894a0ef42a492eb1d25535e30385fd07f1535638d949890df33f4689863f080e4dba338c2a50ce11d76457885d0eba21bc1ef54d386923d1aa68c7450f39533e7b1947d1ec153361368349051d532e3cf90baa99312aca63c6bd0e014cfe0738697206141ae073820320d604d282dc79f0d7212ac99f905b0b613e5e1368f96a14b163485254c58a022282852c40701e211ec85282030a0222844034e619cbe39842d78e5aa9870e3438d8da0a98312f4a5fc64f0e0152f6a08869509861ea2a5dc761198552e62fe865084e70d2412a8272a96f0c041b354b584da3942a59c2eb2709451e3cb91470f3952c686f93eaa0b341a48509058a95f0274200536f8dca1f24474850926dd52b64468898a957101c443885b0a02482aa3dc5c928f552a62eb85e10e92393aa53c5cf0bae1942a52c6250ca1528e3138650a94311c437a846aa72f026c9cb549f86a60df21d4c3ab075241ec0228601052d157e436855ea93b096c18b549b813a0a52a4cc255062d50b6a168310a92f) (q (ReplayFast.packedGroup 6 0x29546f18c849beb18fc1a0833f0a8237d48f48c869beb15f42a18407076a39941c68da109e20c249c24877a3d2320a437c6730cf2295c52a8c8500ba09548bc82730582034c18e47c985c61a5425694bd0682373c2a08cb710de18fc65c86790d2a11cc20383b510ee1f247328697071a368438d877d18e21d7ca68486f8d2a12fc65a43619b9e0b8c0e08df506c2342433c805d10de544c82b486f9a12150467e863f0916533c2568d1310de1a5c3508d230ede4e1415094d105c20b3464482630de11d76073846a86c3373c17194bd06c20172214c69701ce40d21b0c695095a12fc239857d0a8607842a0818f1e8610a431f875d101223a410186e501ce1a5c86587310eb60d844838071076205340de816d29b110a62a08cf919f6101c7a6816d231a1fc443e8429071a4e141848da09e9b101c2be8543031e23441c6842910fe19a47a4ce4119053d0e339855e9beb32ec34a84ad097e11cc2be85430a82063c65b8a21144a32d465c86790c7e1d7420383b524b64dbc02e8df510fe039c34b842d01824f141688f35854645526e7c1e10382063c6e78d1f0b8f410c7409135018201c444990690b8e080a6e7c1c114e229bc1718695297a017465f8dcf067e0d046468de385d645e4139825523de0c3a6e7c4bf08e634342a082551b9e1cb46f18e9fa9020b026f1c4bf0afa051ca6c830b2915373e2be8543210e3684902816d071a181c8c682c10fe2030484b47878ec21ccc7f143d3aa663222171c1c105c615040c7858d1a4a1ec46f0878707a6128c25a8d1519fe0ed431f8cbd1b16322c0ae8d290e663a7c8f04d8b8a820d0439a886a87a71e1c17181e103821ec40c78f691b160f4c72c8d1c87a73784692818f0b1a0f4c645815d1a52378c02e43d38a820d0439a916b19fe18fc1e9861c9b170b8c65e478785c607043d88d25031e342c33c8f770d22362c65e8de31a5254146e78c8b0f0e34726f1c1e121b652cc6454dcf85c6070469287b11a1619e47bb8691197a362c5348a6d2a0a1dbc64583411e9e449ca8993850602514a6c5c7b11a4a342c33c8f771ed211e42458d1519fe0ef46c594d70c0a15147be87251a39362ea25868d082a11a216ec72509a2457c9ff8757071a19cc47e8443080a216a0e0c18f1b16078416e84bb03821a54a8e8f3483830b7425d81e11b160b8c2a0818f19160d040e08a678406039c3ea81528383202486f87d51bc6070216ec1e11b16063c16e84c30d2a373c5338f359cb229ae69190db1911299e3cf91dd2a290b760f08d8b05c6322c86d8d29197a0b7402e876f0d76157c37d87988abf09549ee42dd85c6342c6c58c8b197a063c1a081e121b634a42a087350b1a0b72071c25501c50b765358a670d9e047471585251bf2345479a8cff08ea0ed42af8dd51e7221ac3b2876305ba18e431e921a9e6b149428a864f295d157e2038475076a37542af4d8b9b1639046e7c4c303c2063c6e78e59a0863a040608de380e2055a6e7c6951975362e1718d6b997a29461758857a70a0172171c59705c6215c3d881e10b8a1f540c788b320d2080c45b90df0a823ae4073814d00e207f40dd485783c217143ea818f116641a410180e72a951f5606b805c85c707840c785c5116641a410180e7116e437c45785970a8206bc2c681e905c61f5464283410e6a37346e48f4f1b9e227c1ea80710f62462467c47d58b2e06bc3ea46a78406039c0a942e385c607a43ea86a70f623d3c1a089fd1402551c12a9385054216f417888339c9a0ae2353c1e10a7216744599069031e080c073918f116e437c2c686a7068220cc6f98c8290671b3c29c859d1166047424488571bc23d047b48833095e1d849628c8690af1b3c08e87ab0efe20cc6e58f39095e1bf46438f3b076a1d3444f483385ba0dbc42b88328d4f1b3c0f0818f0406039c08e8f4f03821eac038877f1e6a055416d86fb0dfa1bd44168f4b1e923d3446186770d4d1f5672082e3996e07a452887d505c61ec46b58f4e85c70b8c6b5c34118e129460f085390b3a22cc834818f0406039c0f48a510f623d3c65f809d091e39cc0db90c111b129460f085390b3a22cc834818f0406039c6f947d58faa1ec465a8cbf108319e431f8f7728fa3dc23eac1e10a7216744599069031e080c07385390b3a22cc850826d1f2e0b4ca5d929b19850b8e29c859d031e22dc86f8f4f038201c465a84891e8e017437e8d6a850354cca5a80911cb107a6140833f0a7216340f0859d116a22dc45782e30faa2e1c5c58725083a1d5c5b987610e6a07a45c9922316d11f562ce88b721be22cc83481e10b1a063c97f8d0914a21ec468f8de10cf2123c7bb8f6928be12a47be8d130eee4b12171c5390b3a22d443e88b321420784140858d1b160b8c4bd897f170e07a43d88b8f1bc219e42478f771ed21a442548b89080e4784216885b172603043af87dd224d07a629c859d116641a40f0858d09821f548a48b69013a06640f491888fab14e42ce88b321421eac5c98de11ed21ccc3b0878508ee216c34b8b89080a3952171cd8b050214e419f859d116e437c0c781c103c222cc834820300ae23b40b9816f0792047452887b10a72167445b88af067e1f5403f87cf0fa2424440982e30eae1cc44028e7485c71c7439182e320023d0c17f8f288fab0c641758f43053e21043ea807e9b17) (ReplayFast.packedGroup 6 0x1f543ca87b11a3e37843e48cfd092a3da42518d13076a478469188772ae2322243bc15d19751f26a2b8d1d0a7212d404d854d1ed2053c24180e71a26080c8f6818b0a1a18d4898833f0eb51e5607181e928ae388c0f08d1d0a7216743ea88b320d212ec3ca8c890332080c0738099029d1e560f481a11c46038ca2b8d1d0a7216743ea939719fa12ec45990a1069632ec3ec82eb0f2a1eac69191870a4a3da43b0878508fa1a5c9208d128f2b0d2c0d0909a8d4f1dbc893461fa5fa34521eac1e10976320c67f81990a721674459906914cd0f4634482c083d3038c0e08b8b2aa607040f48b850a7a038c2c08b8d0b3a22cc45b88b9110e428442e88eb0faa0f443d88b8f0c7e12547b88f6909462e241da91e107be2e4c1c688f50d2e3d0436a8f7729721d0c3cd43d1838207845c680e303d22e1429e859d0faa22cc83484bb07a62da40cc86a68753111c105c68900b907a60718581038225ec4bf84b527920e742a287d52ace104c0bf81872a564552071c1c10b1a07a41d480e3170e342426887250a66082c67c83d11a1a18fc43b8c8503321cd43a988fd2142227c87a83b3076a344468384ad1bf10f462a595151a22078470990db1909082e392854b01361f247108c8481c70ea40f4858d0f2a038c69b820b09a21c942998d6b0c3e474c1c78c8d09c6066439a88931c023ab444f833f076a0f541e880992aaa345c1d584ad1d1935ae392854b20ae12fc04d85670ad21f246b58e3b232621026b5c9fd18e2413c02e48419c76074c1fd833f1c2d1f2604d84bf0a6613442a5858d03321cd49338d6b0c6a1f2230fc20b1a6e07a43ca854b0c3e294c5278cb506ae0264aaa8e0f03b605ec294819f063a46aa105c795075207a45308a650a960d5c04c95551c1e076c0bd819f005203f40a680cd00b9038e0f487950a960ea426195151a6e39d410587250a66210430f838f1c023ab419f8635013205540ab8297015e555407148418a661c9473a8d6b108223fa6b5c09b0eae1d4c19f86352262149c9bd461f9a0a320c0f0861e8417348c64481e121ea0dac0cc8923101a082c073809902a934de0f4879510ef152c7094857876a11d41f0479583d20ea40e0858d17161c942998795171e19e48e98b850a92415c25f856510ae2da40cc873522e22e2423c88770c6a027493348778a661c943a98fe311fe21f482392cb03fa44da42bc1e9075207045c587950e4a2e3c8e98b8526ee1ea482b856922f22dca3cac7250382078426183d316d2187c5c9879f2a2a4dac2db8515170a159c3ca86970d7252b45c4461f8b1a1d8430f43d3838234da1d4c1c10752388c5c343a9838207a4711869508e612fc26184ad07520e346d088d116e60c2442b43a9971e2e145c486790a7a18fc2038d8883d30f4c0f48d0b1a3a1c941d487b11a4a19e4a9d43a987a607a468e85330e4a13440e08b8d0b1a35ac64581990e6a0ea4260809b0a9a499c31a87530f933ab447e838d113e0ecc1fd43a98e6a3474299872509a2342c67f838f1c02138c756833f112618d444f8e0f01320f5414b83a9061a3a3a0f4c3d3038214e40f488770f9234242ce88b51083411c52a47c983820f4c0f488770f6214e42c681e10b3a22d482387c9108236c47be945f1eee19e468f805d226e378e0b6939e9b631c945358cbb06ae38ac2949130908314e4420872521863df4680945f23d51f263e488918a9a384a3e4c5390b3a22d43e4815d10821c94861841d0ec23412420cd1f108233f243bc7b1170e2e3ca9e8b8a83d314e41e9858d03d2224443b8c851a12066439a84d10e4a374c2ce88b3116e171c44f88af24da33e243bc5390b3a21dc2e3c8b5208e22cc83481e10a72026c2a691890b8e039c0b68203226e066464448778a72167445a904710ee295689b816d1c1d21de29c859d116641a40f08c8914d6066410188770f9122460f4853907a62244684859d116a0d2c823913702da4ada448c1a1069644c40f085390b3a22d48238891226e05b4a7e48918a721674459888719fa1224a7e809902da4c84060956c8f9332ec6f38cb483d30f4c0e08b8703d22e2c6f38e4b17090f4e0e08a5503820f4c4488db10a72388c3d8897f12f62e1c3e486791eee2dcc348876f1c56449ca8985151b9f181c30290be9b631ec48dc8b870cf23ddc34894b316e522461e981c11c462e3a1e9c1c11b62295429c83d31c461f265b492d917250f4e3e4833f07a622440c29550912307046d883d30a721674459906903c222445b44db1a37234de5288b728f931f243d58f4f1c4607040f48b8c8f9307043e48a559c462e323e4c3d32292078429c859d116641a43e488918332080c43bc0e70d7621be81a805c8f9307047118b688b8f22cc83481e1013646240ea80e725550f4e71181c116e50d86023818885c72244407820284e701c48cb41c183820b8c139936d0f520d8419f8341097207840c78e5921ca150c28b83d286c3063c0e082e304e6439428b854326da1ea41b08513097247542c6911b0b8e37e468945c799fa18fc23f83b51baa534c6c58c8886c3347c88d8341197e36c4646427383c2063c2e38dcf03820d8419f83410f9234245328c890cf20174139825519760bac69b945f1eee0b043d480d32a5d1f261a0833f1b9e0b8c34a94bd08e612fc25687c910de017443b8df514ae))) (q (ReplayFast.packedGroup 6 0x4d240dc1ef100a40a4294939c8b3314e431f859910361d4aa95c1db03ae017c02080b6aa3b54747d786d71f51547636d86d91fcd54160ce821f043143362a38183219953f60ce93b0a9df447422f54e980ae00b408f807ea9a74554a7154cf83de52f63b7859329dd02ee05d92d0a95f13fc28583e4a04307bc3b79020a90314fc28581b507c9440e2a39102a88b1514a9b5441845a078a22ec8872142117230fc16d0c3d50e63d194108ccf199c3318364a83f02940655417849a274a9ffc88720d23a329fbc4910b3d4b162c492c49da3027c74944538a02114c450445d88be11742848ed09be304246f882250aca15a4235852704254fc635e8862a2630d3c89846858f421a129eec48526f64c82480c40708f603c406381e104060b8c403880b10fa1f8c48053cf833a088410c53cd823a477467f84991a4918363068312a78b05b40db9252a75b4a3c2a989d6a74f038488652158316149c90a52ed822e4bb29d1d0cf2a694e5e66186a1197d4dee443906921814ae640592b9111a13ec22f4e3d811a38f26f8c2251be14dbe29784e2a5631d049584d398a7234e29a7c531269d275e29e89d69e3b14f478e4669868219a20dfc53f037d4ace24392b281df15040774d678486359a735c5311cd50a1e0c9828685b3059416c516b868245aa9acc48127e14d1e0d193cea5a714cc969445586921152964c53d25914a162409284985b1d1461648f78a6a23da74ac4751d2916a623c85a88d0b4ba435d90bb0eda1c0c3429120a5334a8c3cd525d8766142494c8470a47b03a492e4f09833248f2171c0f105c6117246ac0f1090a167c459879d20d2221c34b88d48f1719fc9904207890a081a3c4c6fd0dee111a2aec009078a3c22102d06921421e243c5855d04094c86459859ea1c343840dd52fd87160e1c22552f58d96218a976c40f279944b61a9912ca5d31e8497a52d78a764b6291ec73b2035438e29d90e284130a8402a4207910e41a40788209040e142c91e52bf813e4a821e9c4a907a546261ab9188a5570d5c04f864f254315349d681d8a5374a9c14b526d854a0b42933c4d925d1461e35c9186a48f1a24224522d8e620cea911cb0301e2336a306c60d061d486e24d859aa4232c342428cfaa3bb4774586849b1a01481631f86e4a3df125c23e8b10a3cb0224a8051dd892e125458b51d384ee481a8d6c3b307c146561249194a09b022c82648638216128c207846c8fdb1fb443144db89ba136c17e51938936121464f519184de01ba8c4c09f2099461e20792ec8e1309b438483329e23135c2c8840f0942511c788514b8b22452a603c48501e2221c834855d0ab2301a1d3c3a709e145c62078e1ca2c70d4c6da47098e360c1c3844b5581e22d52533c26d2322299c1695149a79213bc89bc16d270d224629c863f1122125445b9347242144ae0889358a13731cc9fe8cce91ab426c46a50e58d96327246ac48511a9430607890c0a1a301c46ee44098cf210c41c0840889e701ec27950c191aa426e285845ea10f231442a504fa2561d4a81ec7250ea53f8e3658f4f881e127472a4f4d890a166c4599069110e3a3a788d44529d13a3e2038e8d81e2301a72cc40f09424b5a464c3c31191392e1de81e89b3311f46cc94408dd718fc3754e47a07a51a2273c27700dd023e04784e69c770d5caaa4e2f878614aa710c48f2459367e18e8d9e9c2f066c0bd81d49c2705d42734e0f868219a49564e0183fa10c26fac86d116d36c6073920e9b130e9c27b4d6b84da0a3a69bc4771ed1093e2fa824e94cf18848304a558d2e40d2448c4950b35210634b884087d30fa4880487789e2491c8624841876a50fc4598887238d1f5639991ac8f9305ec72346bf85420b2a30fc71b29c5171e0bb91e687ab097c15c43d3877a37e21e5c087035638ba1d4c6bf0f390b76124824706bd07a608592be83830304a3440e38b1a038c0f484d10e4a14cc0e0945705ba1ec41d48d2507a6322c0cc87350796128c25a8d1519fe0ed431f8f108797515c299872509a20f5467f863f0ea63ab447e889f07963da21eac5330e4a026c2a685c687a7038c0e0945705ba0ea469281e90e4a20e467f863f0a660f5447f87530e6634a43ec8cbc8753038c0e0945705ba1ec40f485330f910b7607181c128ae07a429984d109760f4c16e83a90faa322c39a861f1126295230fc1990b1a428444f90f507660ed430f8d288fab07041a591e90382038ca2b81e9075232f21ead45714da14cc8239137197a05b43ec8e470f5650e40678794875312ec1d443d381c612ec0e0945703d214cc392858d013615341e983d51916066439a85c7a4ce18d43a9884111fe05b4a0b43d589be171c80743d39122070216ec0e30382515c0f4853307aa33fc2ce88b5196a411c3ec87d5226e1eac3ca41c183820b741e98b6885bb070416e8b8f01c621dc8ea8b850c7e12e40f485330e4a137c268858d03321cd43a98ead11fa227c1e5953e90ef070416e81e90a66038c5c687b10f93167445a90470faa44dc3cac1fd1d710b760f4853301c607042c684bb03c21e542bf90e52a3a2e4c3b0873305ba0cfc3e4891d21ea43445b447c98a661c9426890471142138c202838d0faa11123cac4bb171a0ea66e9838d0faa0ea20f4c0e30b1a07a4a2b8e231a3a14e40f0859d116622dc83490a1115e) (q (ReplayFast.packedGroup 6 0xec5b6818f00f604b40938c950406201c3fe8917194a19042778cab1932468ca71491782ea07fa0c6d26b24a6039cad181190319190624b84912b3d063601d8b6d195614ec38d8af51426283c64f919318be47e445988b7117e221c42e90df0fca56a40b68917193213bc2c08c9500f651541da9197026606ec0dc840d08be17b43098641018a06340c892e0922f00ec5b691f9117e1f9445a887d1166221c06384072b42245c6d78133071a0ecc64a80710a8a0feaad4c03b16da464c8fc88b721be217445a887d1166221c64f853b0e361d3c64c95a11b5e0e3464a95a78a8a13d23a7c71b00762db427785810e9d568e929871b142228546d094e3009e568aad2c481227d568e0bf80e4a4a7494c63e81ef15e6323285bc03b16da0ecc1de8c950a7e42da317c80111021ffc42e803b16da568464c84ef192a14fc03d84810c5d568606394eaa4a7494c935cca50e4a32ba929d26b18f91d3e64a807b195e06e6929816d037206ec3a79480a4d732ac57a956b00762db429d859b116e437c45a871b24de145c29385292b42160464c95a31962432c34b94b1227219b417986cb15ea031c655803b16da14ec2cd88b510fa22cc4438a11142a327c62f903b13aa0e3464a926b07f1568e646877f2a9d56860c5851700762db485f90c5071a05b40dd929d00f6567e64c84ef192956760ce926eaad755ac24b8c94ab330f241c7848d1d5e45fc7ac403bab32323401d8cab2b3708b41b9559986aa3232747c47b1d1d565e116854b06aa0614ac081d2a68714f43929342ab2b024c0ec55938f4e0dd2ab5c491232640dc64c403b991a165c01d954f8f4e4bc28d1c16d229900ee01d8c8d0cd631f243cc2a1296121de0ce8221234500ee01d8c8c909f37c43fd403b807632ac3aec22d06aa521a051c6cb0f3100ee5e2803b191a0d5463e944f0ede432c43c8af480772f1401d8ca5191a028c57a8caf0a72149428d85290a2a165c0f08593142228540c2835503b220fc03888bf0fca304c63e876f0f922c7c64a884f193221dc2678f4d27aa15943ae8c9e909f160481c80892315028e0c28c8d04520d64722403b8a2a14a46578539178a1c94477816d0e6220fc45b88af13de0cfc0ec875318fa1f2445981711ba600ec268858d035e284c507954f192a0f341a1889f0112024c4278197242e028c3e1554f8a5246229c9c07b2a9d38a608393ae90f323543658c9e909b14941fd47db8a7621e427087fd27262f14a3480c1031e00dc0f0853b0b0e167447690ad116e039c05290df037601c40a88e2908e6047406587db109a1ee41a24e29883e1ddc7145393844631f486b837303164e4a30cc619231954aea348bc50446435c63e5529833a54aaa77c249048a0ccaa58c1ef0ede0d9280fc1e101e2407a9fdc5fd0d194a6e2c0839d0885412e08c879d0aea15e42388527043539260638e4911b13aa61ab809f209537ae9cc80e49adb0a5c14a825b04de367a6b4c11f0375317e26584ef099902c605880dc96733aa408f8e688753433c1d44b379ad2294a59ac5931ad92cce1228247059d2cb60f682128d8b1b141cb4b1f81160254589c029063a4fea581c21d21a907461109576839307440e4852a95e7089c10b4ae58d4253bc8f04ad18d42121c3b083b711ce255e44390a1241614243c249558cf2317a3eacb1325e22cdc5818b1312ae2554ac58af30faa19ac568819915ca08b41b88b330a724ff48568b3901ce1dbc3d087c9165a01bc6cf862b81262c7a037c08904de01bc169862b20c12cb63e4809f163e367c0cf8e3c963f060412d929a95cb1e0c5894ac38afe54a23eacb372b162bcc39a8ac30a820d04572875b0faa241cab58b3295cb18d45728b372b162bcc561834103262c4cac98b330f461e9459c8b350c7e2c7c1a98b2d044e4fac3578ad0965b2c4c3d18b390f4a2cd45728b372b162bcc5618341032637ac59691e12962247a6f5d1d50a920ef497584a529ae37aaac9cae5166e562c5798ac32b230d049c64ae582da564457247d596261e8c59c87610f4a2cd459b958b15e60d042a0873516061d6c3ea88fd06d6428456891e103de089c9b38b2cab232c0c589958f86a6563612a86ab0abd562e7208b02ab131e949b555878682440299bc7a5266d477e29c91dea347468ca3044118822179aa95c2210a964f3ca958214ab0b117445941bd83260d040de52d1a5a21e72ac1c51d09ba15bc10d84430892012c0724d998a6e0ed46cc4877a07221daac0c57d20725252abfc0d101b200a2abec1a921d555ee23b859b258a22ca875c21521d6086aa29d45309ee431421f8545252d55e630083aeaaef152c2dc55758d12111aab9c1231d5155c67a08eeb02423ae20bcc03b02f155b638787150629558ea04944d07f555562bc821aaaa31b2c08c93caaa9712fca6dc5490b61444e29f9112a6f715346bf802901160fea87cc1eb0425140e078937b29b507ee33c84070d421d842c583b521f24a3c444850310fa22840fd842caa8f08b4a304df1910e41a40f08e8e8fdb12b46f8417982f21fb41cd4ff98db21b7c7fc553f87da22caa9ec1e1203a167aa9dc359289d54de36682d0a43314e490c5535a8d21ff445a859ea82b078429c9414aa5f14e485653f9880e11dc33c93f90b3d4df611190d706e6062c9be539d844a415a09ad3f7283a) (ReplayFast.packedGroup 6 0x22dc45781231826001412a8c8d06a60dcc187822305e218bc31a8fb70ea6522c147873107d601ac0d6462f852e0274a2d455d8aba0954609455d8a8a06342898c7d09ae15746468123142228541a98373061e522c178814b0122021418e802910e23374a5e87a68abb3f041a98c8c89db039c10b418d8246304c06b820918f9048e657812309da23fc7488c7d00762db448388bb0b8a32ac823818d08e644d465281b3191a1e8c6588c130ec23d0c3be44ed824600ec5b68af5195e15042768cab0aba32949958bc5191a089c6de922722161d5a2aec4ed195600ec5b68caf0a8206342398123142228542a1857d03661a546468c1318fa1e8c1138371244e1d4c31a82a1270a09546ee855f05720bc417982912072018c1389259063a06b490b87490cce02bc9d9953689db00ec5b68caf0a820634239812315ea284450a956b092e12448c985c5192a326420783bd116a411c7098ca50a8a16041ce93c907f6111404680af22a906360c68c8c87234d1494c418d98fa13b40c68391178a19042ae8af500762db4091932b194a15f42a184d70b1e284450a807100f632549e484b109de0e741fe83fb0bfe19241e09051030e05fc8c5455d95ea00ec5b68123265632940c6855d1012202c42e90df0fc618ba320c03b16da1504657462f80762db40c781bb02da07f446893c902660e3464a80e701e20f8492b8c9e8abb063457a803b16da048c9958ca50afa150c0f0818f186a080c64f80e7093e40dc2ae8f9a89db2bd401d8b6d02460e445e2932b194a07840c7818d1932031c2768c950a7e01ec3f9857d0a8605b4ac094d91cc113b61c88bc50c822bd464c803b16da048c9958ca5031a18bc5088a1509da283c64f829b205a15d42bb841506c60bc43899062941f031c6f887e1186d237e2be8543094a38141b885b089db0e445e2864109da0d4c46f44ed80762db457a80711932048c9958ca5031a18bc06381e1229a1fec6f88c9f094a0a6ca7083bd121a03742768ea691bf00ec5b68af500e232641c88bc502464cac652818d0c5e031c2be8a11142a05b40db88d1288a1cac60982551bba523c1f7877305523b1c05883648c832bd464c80c700762db4091932b194a07840c7818d01ce080c403880b0ffa21f43f1914d026605b40db88d1071a50241a9903b2a863b1a1c8c18d054f089c3c1418d831a31f460981ef11be1dbc819418d831a326401d8b6d195647e445b90df116641a457a8bc50466063c0f08c350406327c0739037192a36bc889418d80762db465591f9116a1ff4459906915ea284c50780c7031a08040c781e128d208cc101816f02e603b4074835b102220b416b865718260954791418d98fa2f140f78641072216540c6812300762db4655853b23f222d48238e13194a284450a872d1826237c3b794b106c60a9c15482df224211941788d7e91bf1e9c438d2f1191919061c88bc5024600ec5b68cab0a7647e445a90471c263294007801118fa07bc32094450ace40cc6094641942228548aa4391978a106c01d8b6d15ea3254267807b0c820e4401f800887232f14320802b00762db457a8c9500f6106c26780c71cbe01140218ecd1d760e4480088111d9621441b6464195ea106c267803b16da32ac8fc88bf0fca325403d93d50c82039c5088a1505be49bc63e464195ea00ec5b68c9500f6006400880a10011063657a80c7083632ac091803b16da06345e28641192a133c03d8ed71d2e200601f80a10e9f006406e4641824600ec5b6853b23f222d48238e13194a151457a80c7083621f43fe8c7d03de19042ad900b085a0e34609867309ea42fc2b3818727c2148c15380dd058119060638c7d03de15145088a15229a05b460990c509ea159c1c683a306ca0d8c81d82a705e2327c16f9217022a49ba0c6caf5018e106c091803b16da32ac29d91f9116a411c7098ca50ffa0804a34823302da3adc7b380e1099e1514862951318f9048e01d8b6d15ea1c6c0c68bc5031e0784091864100f632543a78cab23f222cc45a90690ffa21f461a8203193e039c08f9037122e07fc64c8ca502da151488a474f95ea00ec5b6864100f632540388123031a2f1438d874f193213bc935474f83c200ec5b680c70c5e32940ba853511be245c1c687fb29c237c464f462f818e078401d8b6d031e3684a71838d02da4a748a68807100218bc1018881193e039c215840520591906091818d178a078401d8b6d031e1c6c57a8641194a1d3c64c80c723463684a71838d02da4a748a6880710e21fc4400862f040606ec4408c9f01ce14fc21590b7192a101481551a3824606345e2803b16da063c6558233200a36be19f837319191d3e57a818d178a048c3208ca500762db40c7871b09de325429f8daf037605b4a71874f195621749d54daf95ea06345e281230c82329438d84ef03c200ec5b6818f0fde437c83488b7186a080c8fc8c9f01ce32ac7cd849f29c60f148b280088c83078401d8b6d031e05d429a81bb0fde1fc486f90690ffa411c45b8c35122e453427291f9193e030464c838d1956103c2bf849f0889048e0c68bc503c200ec5b6818f0e362bd46d78641194a05d429a81bb0fde1fc483487fd0406048c48b464195ea1c6c0c68bc51b5e078401d8b6d031e190465594e302da32bc2a081bb0fde1fc483487fd0406048c0ff4daf83c2)))) (q (q (ReplayFast.packedGroup 6 0x1e7c82d4e0f9c760392624c74105f20cda621c18509e92b861a7944e95bf540c175834722b520e60c78e0e8a03140456f805d23aa310c07095890d2220e45708c4918a636ae3d183789893031c75c8eb30f465512570c69115c22bb457487a323d520e68ea8c4301c25624348858b10722b845748c490cf219ac7598ac703c22bac86d8c3b23062b8c6dc84a502da1a546df87d49073475462180e11072475484b866b2b121a446d580c71d6619e46124daba3aa307241cc8391b55283e23d8a0e9b57475485b4cb182322b8a61dc7610e6611e420391e10d4230ec9474c4f90f610b2624cadb1887475425f9176987f067461ec107042530eea62891c95bf0174280854b15be310c3d295770986443a56fc50115be2ebc3358c1a95bf140456f875d188d2b7e280854b15be30f4624847308f216cc2bf8c3a95bf07843678501188a313c56f90db181236e40b68dbf187e1a5424f8ea71875313e2808761188a515c2568c3b0d2a19e461f889b0e4a05b46d58db906d63022624c76103c21634622850123c21a8448e89211246223440690c115be515c61d841d27ce30fa609c1ef21ae14a481082168a03017473b8cb1189231ac6588c4916c2304c8ea850103de3092280cc4f215e4e0c08280e115d20d0406383531d5513b620387330ec2162c939928f123a248428088a1111a077c2769388989331248ea8cb10d22304c6de86791e16415c5b287610e66427c0708abb018e124c6d28ed3094a2d6a84fc679097e1fb45ad84791ec5415e8ea86911b7a415c33c91d501c24434576918b0faa15f49f38e0515c53c2e6248cb1182619e48ea86911e16415e878939c9e1703848868aea9893304c8ea8b5918a236f48ea8c531e1647849398c490d2e12948174f0b8a92475448e891f208e44d4625857d183a402486b9115181532c63d28cb09d77478420386a11b4a2b44490812124ed304e8ea8c1316b22cfc75d80e11576031c75c87a516c23a9e34886791d4d3aee8ea8b5926ee415ca9387a50f462d745b18b6116ca1c9433c8dab16a60dac8e58b50982747546098f0b177a425c3d18eba9e1747540f090bd1d761e943d18c6f0d22314caa28aed097e549c7b18c6302ea410c3928f0b0846427c7ba50bda3aa42f43d287a30d22314caa28ea6a17b475408e80e128223ae40638c4b26561c946284c13a49a304a75dd1d519624ddc3488ae923d62b82609d0bd18262b1ca938bb517763aec8944c1383c2436c56c93772a4e1e946078c151826462e0ba8dbea17b475484b924d216f078408e80e121b6302c8c18eb90f4a1a44aa08ea6a12f0474070881d17623ae43d286911c063aca73bcb57216e2b7c73b8baf03c242f461f9439212e311a85ed32b0e4a311273bd0b71b7a311c73b8c3f02ea42f4887918b1885443e56f94b70f4a443c61d518b9b7e311273bcdbd188e42dc56f94110d2a1e946228c432316478461e849f1cee30ea8c5cc450a8615f448f8c1b2012435c6049115831619a285bd0b7175e36f43f68c47187a44543d28c451886478448e9047226a30fc9f395531875445685b8baf217a16d4878c569270542f628b90d7183542de622818f216e15f461f911b068230248e58c1aa16f42dc6239489183542de0f0909786e60d1c86d8c08a12b063c4804f8b8a7e3e2c8e65063876a1a8407892f91869155e9ac886d0aae30d2815c1e1109f213c8a6500b8a7e43c2791c89f1126542a788c0f109020ed40c7927d22253c0606393429daf031c7504ecd8a7e3b2e03d8f009d772eec9858b3e9d6f2ee45dd863f175d3aa603694169d4f04749d341dd83ba0da274fd09505a13a5e156836886f7088c1bd4e61815e3ffa72fc34126e536be04c8236985b43bc3598c2c9aff007401381ad1c9d33761c78e9499634dac88f857d03c532be2c08f109957008c01381f524cd32961139008993f08acabb4c99903652c264ac11924dd32360f090bc8a2350448ce81b282b7056c2884bad808a2eb263ec3c9014130de11580e2978b08944384b6da95e444a57ac0e511c922560ce8e3b06ae3aa40ed81d7099202240bd8894942b0614a714a13832619a2080c80f124a202c44680f1020128462a484a525e63952438c1071bf91fce11c959d046d1f6e16f852a8ccf0d3ca984641876a120422f462fab0a519a2aec23501c513961118e28820b0414646419180ae06440dd410580762db40358ca502ea14d40828cab0b3a22d482384e50aba1f6c091455d80d6329401d8b6d02ea14d408288ef19550fae39288ee831b041c07d93c720720532035c06b020b048c6468087845e1e0a035c08700d5029e1118372810f31f4a898c1280d7063401d8b6d195614ec091859d116a1ff46578c7d00d605b40828087217e145c6098255191a54ac060933c810f021c0b6872d191a304c01d8b6d0a76167445b90df02464df45e295350182029a082c08700762db40c3816d0a76167445a8c99071a425c60980c1020a41ec5d682c0820b00ec5b68c990a76167445a8087071a304c0b6909701820e84053c2551d3d021e01d8b6d02fe061c29d859d1166428464c812314222854239848908ee325464f8545077a33748aa8087274a04141fd91ed082a36dc05383a10d2e188493985e71b7632c2035c18d18fa135c2ae90c509e21cb438d803b16da32ac657853b0b3a) (q (ReplayFast.packedGroup 6 0x20d63d190288fef11d41da8697080e1a844dd87a50fee05d47eb89628fef4c7441a87f688bb365c999845c94ff4e1c4ee848114fd4e1e23d847512a100d61b5873b006a01a2949c4870201418e0638a2a89fb11dc27e85090b364a4c9054f1380e2366252ec53713aa221c52e4ea5880e50ec4ab8785116613f42cd4c2f917e1f940994ab38cf226c2557c7f3275d2a5e350873b0f092a260ba8f18945b0b4415089c691071dbc2c9838b09b2544c2bd445d870e0e2c25c857f088907ee0fd845d148627c42d4c0d7041107ee22e81fb2a7629d20fdc25108ba290c4c781fb155e220c71489bd1c82285c2d48a749107263c1288a4308ba07ec5578a75044626f49d985a9952e11dc8fc88b320d217742e78069156e1dbc9748ab30d1a4fe44f880c1272907ee4c78a9714ea08bc4418ab31b2a11e454485a9155250e40fd8ab6910708bc3d284c32b1250445448475131e0e1c00b8027155206240ba8f1288bb29d4516898f08ba005c011801d1106046c1138c2f153a1e9454f8a9701ba3a92617c45d003a008c441811b1b7a2adc5218227194a285c39d90d7031609442ee85d715661b343509239123e27c4422837305424e0419f8c2f06bd220e1288a4312ba11749c38a2d131e3b9c4de818f03c2080c405888d11062acc8318901156e2a5c3d1902720522a2434b86409107257454e8a9f152e220c54450638efe0784516898f031e257422e82510bba175c55986cd090e240435090631df64e9c54b538781ce03c44de8ee783de2bca22eca4308ba03049d5445d945a11740738a431dce26f4128895d131e2abc24291f9116a21f40f780170bba008c2eb9387152e4eac06d9033206a157c3b786890d994eae10489f0a70f005c011841b080e10b406e8673290a27c222ecee7137a28b41288a4308ba25749c38a7527564ece7208a16a7572adc5578485131e47e445988870b2a14ec2c4831903261cec1a98373042252a49d5854515120ed4a2a8553113d4eae00b85e1004e173c3978189062e09544f853878ede07bc9c3445d9486117481a89f088bb3b9c4de8aaf145a263c128895d090a47e44598a4304a21a5c0f7845d156e1dbc9c3d03313e13b9e4ae8a2d131e2abc128848501e2063c0f0901d23f128b61288023003a4e1c08d8a2d137a2abc4ae848501e254f44ae93dd0d2e06649078a16945b09444ae9387137a03c400e80230236290c2ee85d70a964eac51693e70afe52dc77393b30d994f9e2a58a2d0afe52dc55986a1156e4ecea448a74945b257400b8023145a2a5a9d5c22d14e94e9e2588a88a73b1dbca898984a70f290c3358a74945b0374516537d8a9a0e1c1c4809f07f54d861169360a6e71c94552534588861114999c0d70d1d4c5e39a87331439442e885934a9faf0d541ba4f07870e260c4c0898908ea1c941c78fd69d4b005c00e80a1004e50440c48ea50faa39e45414ea5870e05d47838ea5071e031c4a8530d8faa2a0c03d8a0ea6171454a6552f98e4a2622970c72515554b363928aa6a5671e94a30529d92b636545565251843a06749284d818c6a36027fbcff71fca16bc7b752998326362a93ec0f112bd49de0788f04953b0e1c00b838b00462a72938c4bb01ae55d2935c5811b1d495e26c83890a8e2cd2929c22509861a548b08a64a3971c9453251a38e4a44561748a64a187130c1128694a14b165c11a4ed78c6a18fc6c08a529543121c29e863f076a445254ec57f096e110c54e8444953f0e1c1c49316953b1a2406d4a9b8a5e430a540c47d12a12976459941a945b03c476b4a07831e42924eeca57045e254a4d9d3331ee109461288a5c930b16540f7926684a328b454f83870bc2173c5508a9d0b0e14e493888b3116a22dc82388af04a20cfc4ee8a9b0e5e13443929257226a4dbc4c283130cd60bac4d98a070e6a06643a9889f0c6a0f3495f8a8093bb27748d1898493bb28b46c793e1054227728d1c251145a2a7c1a091a284a349c445b90df115e2a7c5508a9d0a7228b41c39253153649ac38d8c43130a472c1288a070e6a4c346e651cb870e310c4c28a2d153e13d485f816d23964fac0c98a06a4e32a7c550883f153949ae54f8aa1153a14e451687570e6a468a929ca9f15422a7429c8a2d0bc2137c92b925302ea26141aa860d0b3a22dc45782eb13de1cd45035253a4a62a7a92bca9f15422a741f5c53902da0faa929caa1153a48de29c83ea954328b455091a3940e0bac9c289dc95432a844c291a3153e0e1c39a8341032648dc9c38da0a46f2a844c28193153e0d0488d8a9a954328b433589b303c2485c503875d21b62a8290bc22d249947b62be8d8e9887151c62151eb844621c28dac5950352393a8d1c38702da05d44688a9a8ad715c42b5852aa34314dc8da519d8f7621528c9c0f10fc245b28bbc57f0b613b360c78ecca2b7052407051478d0e4b3289dc43901b940f6298863f2079445695991969cb7048472d4857876a0e3c20388572342116a440c8810855443e1aa90f1830a44ea860c247048a041c16550bd8d42255a317c4830d4218ba85bc2251c51427e39d873518dd425e1da847f0d424fa4938505b82324b0a5b6c07b0c7e12648808905120e21d41d88b6ca0af06a4ab050218352451c87546698cd222da785c1ef2a2e43aa759c1930e6a373491b8dc89d57135c8b594ce9cef) (ReplayFast.packedGroup 6 0x9441cc854f069a25dc514847d23f222dc42e8017003a47ac136894701420a544ecc07b0c6a46823fbc54f12ee07ec29c8a351ba223ba3c4c7350326227a2a7d2f10f0607ec29c82510732088c540859b116e437c45989d90b2e153c2ca858906e24c2472f8789099a36d43fb92e129520ed4399818b113e13444ef898895031214540478986e2005c01381890e360c4c2cb854f0a7216542c4859b116622dc85090df0fee0ed43c4875f0ede52a4970835d04221ccc87487848f13005c00e8223014200241b88027031207bc1c380230bae173c4c2903306ca036c32d8e37052a41843c485829c6f07bc1c382c505864b44937818b04fe38dc98b889e9c6f38dc1ed8e3e9cbf27643c181fb1cbe3b6c75249d9a6121e0c11181ef0732165c0fd888313b122a685f830d09e1220e1c3801700460a8444193e106be22a415d82b901ba1a24aa749d992d227644e387eb127122a6182830709ed0e6645481ef27060e626f7c72515210e666f783990e3622a40fd853904a20e1c9848ee10a8a13bc27a816d1e3e166c45a88b710fa22bc86f8f4312264edc5024f438a7206f449f4f1f890a11dc4a94ee1915237bc1cc89df8b8a22dc86f88af261207ec3928a0b1b9a372431a80711bba277a6f7c39903f614e4128892f25f2121438d84ef1306101ca0d80c7116a1dec9aa439991520e1c6f78545073225a4a8990bf0a474e14a89830909e10e660f7852320124e0c0fd854504a20e6475ec3871d7a13c476fc30b06e53af689c830306e5148e0fd854503de14e42ca8251070e005c011822326120e6429193c909e2037489c859d060e22d445b887d115e404c49f8a05090a101c063842d138e19cc160452382da0c24185830d06c61dbca54818b0a7217149d488b7143a22bc86f873303761d4c03892088733151426f83c90a720e1c00b802309de13d485f80dd0ace148c2ce88b5116e21f44579013127e2814ad080c707323af26f7c8a903f637bc76d93091d493b6e0fd853911dd3a969d48a0a9bdf22a40f78e5f1bde4e0c4974def84a212146f74e5f83f6173c00b802703120944111892f090a4c244b7873526960cfc32d8df584aa078a6f7c1fb201225bc39a910a915307ec29c825112ee22a46f788ef146937be2ee85cf0a8a17149d488b313f242848da8def1496478451d9249139d23be0ba88ee915307ec12888a91ba328d439281fa91531c6c4bb8539070e151427790bf145615a42e2840708ee22d445b887d115e437c48989f9215e088c4a39063115126e66e48dcd1d660f6c6e841c9835a28940fd8595137207246fa819d0a8e2944a544df592fe07bc29c8597070e171445b88af21be55f48758a010a2e244a232d0fd140107260fd8df50e6617842e7872f0b2e26e43d585390b2a09442c484d90712175c53284d10e4a3f5402e94b30e9228049d4897f033a43540e494a91f8615342ce832308ca294a6fac9b914f9365e0fe8ee09543138478f49bf8e4a2a0a489d013122606f24dcd39d00b926c616394b08fef2a0c50192a5130106b60d689a90fee26fc3b792e913591fde4d481ad0fee26c44cc899d8d12157a3fbc99d135a0d543b087f7137226744d482510046007423b8ea50d2e513c4cc811b206926760d681fb0fee26e44d48251002e009c011801d12c62a846cb899c954314e4550859b116e22bc809871b03260d04476816d0a722a842cd88b5208e44d44db838709ee544c4cc4ab385d60d1c3064aa1870e121423b8935136249c44cc4465876a37d20d6caa112c6119412887f7137226ec24185dd03f614e44d48387002e009c01185cf003a166c45988b7214222bc8f089bf0b2605744ce8735243a37348099587136e18d438d89af035a13bc3468ab328623dda550c46504a21fdc4dc89bb090607ec29c89a9154226fc9ad91e0954326ec76d8539002e009c011801d02ba267439a859b116e22bc72f446584a21fdc4dc89bb090607ec29c89a90b3622d445b9047115e437c3d387b10b262a844b19135136e3b7c3c98adf035b258c00b80270712008c00e899d035a1cd42329587135d3b7e1c38017004e0e24011801d2a06432c4ce85150e6237346e495870c6a01c41ff89ae954307ec3fb89a90f4e09444dc89bb090614e42cd88b7115e2a8486587311cbe3b6e31f8d81135d397e29c83870ea61c6c3928c43136d2a860fd87f704a226e44dd84830a72166c45c88eb116e2174459888713521a5c72f8935154226bc4cc8d811e861b9272fd53b0f611fde3fb89ac9b2f52cc4cc47f78fee26dc1c38da111a20c2c97b83870fee26dc6d088d103f60c2c12885dd0bae26ec75a89bf0d9a1a8472f8d971362381c4d74eb58f460dd272fd1ed12c615041c38da10e3615f41c587330ec2478448e891f1d2222bc3be87530ce618fc22184b1135d1fde4d481fb04a21fdc76a89bb1d6a397c35089be9dab15fc8978a9c9d6b137c2f081fb0b9e1cbc39289a90bba175c4dd8e5f137e1b348c58963045a3de272fc4df0bc2173c3978725002e009c011801d22864d844ce8e5f12c51fde26f89a903f6094400b85dd0bc2008c2e789b10fee3ad44d78a9f1376365449a80dd018e1a34559872f0e4a3b6a75ac7252959365e4d8801700462a7c4dd8d9508f224d406e80c71dbe3b542d78eb48fef1a5c41a89bf0d421fdc4dd8a9f135d))) (q (q (ReplayFast.packedGroup 6 0x1a6c445801d0402008c54f8d950236173c39289b90f4620d4813944b24ee256c86e8952937326e40fd8251035a072434d888b0e4a00741008023153e365408d85490b1e17742f085d70b9e1d243668d7f045a47547748f7910be1a340788f750cf2256a4dcc1fb04a206b40e4869b11161c9400e820100462a7c6ca811b0bba175c8a192170d9a26e44af932b132126e639289b9125e462c4ad49b981e24cac78186a11319222e54f8d95070e36840f08aa70faa121c4458a0b2286485c555898902025172445ca9f1b2a1f5455381e10332436c4808aab15221e8c813469b83f606b4128869b045a36b234dc3871b42005c01381890d3626044df8a8302ea4cac786822f12a11a6e1c38da113721a6c4458ed51bdd222e6e092cd0c7e11fc3928a911312063c22e8ecb0fa911762ee85cf08b91a6e1c3838b0bba173c34d89dd0afe3b544ef8473268a222a4eec017070e36840138189130605d499589dd1e19277e00b83871b42009c0c494a713be26340c781751d023c541ed8f1a93bf18fc7fb469b870e36845488ed5154e529c31f869a93730ed41c38da11b82162423a89b913be2624986822f249a377c7b38a0b09861cd41a08789286a23f4ac349df88ea005c1c38da1004e06241c791fd1eba3c54063822f02ea24ba4dcc72508ea106c2ee85cf13124c3411789b90d1a4b34a539132937308bc3d284c31ed126163978edf11a124ae29984d10b120ed4791485f952a1a8454c4775890249fa34fc72f06211a6e23f8ff68cd34a1ca0a44ed8a9608c222fc34122810e6620391a4839306b40e4839909da08042ee85e10eea117c3d3858f0b4e32aa22fc1c9144a07ec0d6839904a2117c4fc8a4b0f4a28e429c859d1166428493986970cd225dc0c78db12a5d19a61cc8a4b03f6072451287a5147214e40d6859d11664284939869709da094422f89f90402008c00e82290236483a276c25103f606b40e48a25073213b422fca4b27fa28e43d28a3b006b1d843508034873309440fd81ad039228943d187a1073236b44bb8a391476120c29c859b116e437c45788b5208e22cc2c49135146a117c276d24d13f1117e1c389131372151451443998f4628e43d08a3b090614e42cd88b7115e22d474888b320d207841cc8229128e4f746f88c07186a28ac286926b209e1c9451a43998f4628e40f087a11476120c29c859b116a411c2c982010bba173c4bb8233031e44d4a0a8a3501ce03d407983990ebe32ac2c08a2b0d1a4fe44e780c129090e6651d84830a72166c45a9047226a28d445b88af1d2222cc2c9892b0b120e1c1bf85dd0b9e273c1cc8cab0b0228ac346957b0cf24fe4a5584d309aa38e43be80c90d3e1a6c42f439994760e1c2ee85cf0ace1e441698399145227a42a284b5029222a49f243998c7e373413689f883934bc451241ad88be07ec0d68669039228e42768a4b12ee005c2f080270b9e261451a872f03121c940ba918b1e420e645124985870e072422f8a39150206b45128883844e0dca276cdbd1449117e22f81c90cd2262c0d681fb09da2a9489a889d0f9629b49529309141913b622f81c914da220c0fd81c90cd2117c4c584ed141a0d040d68387002e008c86b84e50a2e256475e84f5217e160489c8a9301ba0c04aad48838392117c4f181c908be06b4536822303de220a276c1ad23fe06b4804845f0cd24c2411c445f835a19a41c3845f194a40248a98225130a13b44688da106120c2c9814985835240242ca876f0e8a002c2d68e4e89db07ec12884ed153a2a7c00b801d0142009c0c485e10b9e1cbc4c285af1e0e277cac58a91150611ec87d49df8e4a05d453f8f16930b005c01381890bc2173c3978985125e26247838983130211cc780498594ca1c940ba8f2089db17842e7872f04a217742eb86cd0f5229f45388017004e06241c386a11542299222fcdd104a207ec0d68669130a277c0c5851703de162471b8e3f1b7a2bcc0738e5f09da475422f9227020a4b34553898d150e0d040ba81be88bf39e44c889810d42117a73cce79143a257c9678a8a9cf31a8422f918b150513b62768105259a2a9c4c68341233513b673c8991125e13b44c14e799cf228748c58a0a9cf30d0439a916115562a443ea84ed8d4211ec2764e5f870e3af46d04e3f9c6e37440fd81ad0cd226144ef897f1402253c5388735068245849678a6514a615f4a088eab0f5138de0fd81ad0cd226144ef8e289ba307ec0d68669130a277c28b8dd12a2a130c2dc87a512fe280473a834124a537460fd81ad0cd2261428b89df296e2a7c9bf8db9802e0074050802301ba25fc52b894f1cf2294a550cffd15423f72540c8d1061636824efc18b044e0e1c4bf8a010e6a0d0488d8a6511a244dc6d04985835a277c3b790d724de26142d389b1936240a24efc1ad0cd216540fd94a90a92150c86b8225044e253c4bf8a0114ca294c03d92d2911711fc9c384811115117e1da92731242223422f89d50c8211fc445c953153a256a334c1ad0cd219ac0e487b514d919a60d681c9147207ec3348a248fef222c48f90968cd306742ca854b1c9e17842eb8dbd1b8a292c3a491ed0ad236e451a954702da36fc1ccc7a5147507260d681c90732153e10f8dac873307ec12883990a9e25dc514847d0fee277c4fc81930fd6251c9c193b10ad2145c33491f893bf) (ReplayFast.packedGroup 6 0x6224c2c1ef1eb5260e29c935b24e5256685392728a0f1c94a8544538a0e114a342c9590d091a6e01e869a91df14bc47741bd8a8206f23bac53f0ee9260604491908ccf0684333496f8a6a47321cdc5fb0735257e29a8e1292b7367401740bd817a53b24accd6f005d254e6d1802e8657142c195470986921c22140c349050113ce29e84f288a32ccc2284951890e2d52047c533011d24fe29994dc925f1624a55492d801e525a494c3491acd249e299915e922707cc82f43d181ae0f42479c53b2319222e04e93da90d71604ab3485f8afa53621cdc03d0735213e3c2911d0c81210614881cd052504d62488134906b09e419d478f8ee24ac2362c6e105ad1a6e2fd86c4874f16041d344f988ee2cc2232cf6d08ca1b5436c8f6a88cb3cf43688f3a88970b5c83f907686ff3dec7b486d31eed09465f1872517d107ee08493ae83931b2c82541ad8d9604641c8904b0f1e4b420bbc6cb033a0464825821b0247149473840c5814a03d486940c38456152ca8a406b818a05dc0ff403b84aa0d5c147402f835a00bc01d81990186280201dc1fb007606b412881c9005e165c10081e1107e22cc8348c35024608dca9780e700d622dc45790a10a720dfc500873527fa29f43b78e2b0a52112c35d8a711dae02648d18752889716243cc87b11ae2294c1da886d0132134488a437f8fb229f491592728247038c4a7406b84024294071897f28ba253a01dc1fb035a00bc01d8a6d03920e1c4bf806b11a236840b6871b0186500450040c3805e29440e4406b92fe005c2f080270b9e1cbc0c48a650e4a450419f834108c900ee0178a6d04a207ec0d6802f0402178401185cf003a47b43978c37023629944a7872501e23ba478285af1dfa121c23d8a71153a295a017c03b024606b40f081fb04a201ac0cc802f06fe4ff493e952e805f54ec017406b839200bc7208355289e048c50681ad039208041288023003a046c49f869b27b900ee017953b01861e840fd806b039200bc0d68251107e22dc45788b51d2222cc83485390ede07843ec844b27ba3d3446a8c35180e1cc40cc803b140a413c93587251415112e29c838712b624fc39a844b0b321d4c6c0895088971c6c3928c430fa901ae03580c39fae00ba035c123005e06b40f081c903f609443d08aad2a7625643ec8a0d0e6a066461a890110122a4c457926b154a4dcc299903d0ea63604542402f83f606b40e48123005e112c0f0806b1c8213e40618a0d06ff436c55840c3831e15041c3837f107e22cc45a88b710fa22bc86f8835125a287439a93a90682373448991b30e361c8c38e854502da2a2c27b86390b02030c54c4835907e22cc850952f01ce4b64939869b8d2e28b227cc98b09f225ba035c1c915be07243b7825103f606b4091802f08960e1c34d8541031e20d43d08aad020a20fc0358341116e1c6c47688af21be05b448984f70a2a15142c0879d150e2a344208a94906b1dbc34d844b070e201428a883500d61c6c27a90bf22720c041ba4835a5d22ab2035d3a925d201aa34dd2e91319112e34d8835286e112c4c5896f27fa4b7c4c84835802e009c0c485e11565112e274844a8d37005c01381890bc24b349b98ab30e4a282c9fe92df155500be00b85e1004e173c017872f03120d4c18b82550d35112e22588ef10be45023dbc255254d1a6e017862983c61e0a225cea5154900be0178123035a080403ec2330f0500be97881c90d36164c09185dd03f61b3c0d682010bae173c01786350ca215144f4878308e612d40a4868d290a2b7c6bf873113c625a44e38341243100be1c38389005e151404e83fe805f09440fd81ad0392048c41a869b0efe04742c4844b15be00bc4c58a85111628342a0818f076a1cd44358dd906e238d2017c483107e22dc42e88b30a7207842c4837f005e48643148199068254bc4c0892701ea03cc1da83df07ca227c019807d09aa1eda314c88720d216241bf8a0312de24a41da83e5031e439c44f88f300f201d41b784d501e64672017c83f116e437c45990690a720dfc28687350e9654bc314836f12de24a4802918d01ea03cc42a802f098b05bc3dd444b8d36213c12881fb0392048c41a85dd0d9e0e1c1c585cf1ede0dc47df888b09063f942628149029616042258ddd0d1d213e12881fb035a072409188350e3624bc4458353109d24be38d8539090620fc45b88b9115e23ac3a987310e6a432c34b86e50ce62f4456f89c69117262c720885f86822832427c5890eaa38d448388bb107e262c54283b5031e362c4f194b3141920d63678d830c7e361429c859d06a63904501873527520d04615469b82461b3caa74123870e17842e7869b024608bc4c241238bc2173c0fd869b070e1cbc468830902da0c2c0e491ed0a861c6c0d681e1040209442ee83890046175c00e811b25ee3ad4366883510be03c44458ab5109e436c1fc83fb02460a14903488b890e3bdc77d8ef51de61a8418d920f1439217e0f0895f21b647a449f4835835a165c0f081fb04a211cc41a84b110be25444ad895f0a7a18fc3fb87332add217e42f8101109f26344278a8690bf2a2c4c8884f8a7a1dd2080c0f115ca04042858c34906b11cc0d681e103f609442648835031e213c61a902b101e217c54c892524e5213e2c4929d12a630ec4af483583c224bc42789828d3709440fd81ad0392)) (q (ReplayFast.packedGroup 6 0xa9415e4e5f8d121bfa618ce4103f5032e07a80f3098a391c0dd802d019513160b984c48b53046466d420b83f62deca598b5c83f70e6c0fd85a919760e6c6448c3103de165c875820b1cbd398e067919e9cbf165c7858d228417149c2e288b7115e22cc85085970e761d843c286970416347c54b93151a25082e3bf87ab1a42373431a820b0dfd03e614a80f9052530c62cb82351cbe2f8c2e288b721be22bc0c9853b0b2e42b45308a651a4630c468f8d211c561ec439a8dcd1b92561c28a85250d4e18d40388cfd073e0ffa618c0e7230e348468980e31861397e96b8be28b5307ec2d48c7906a62a446744e4f81ce28c434291870976488a618c0f10fa916a661885a91416352c60745a98b2e0d4c1b982330b52303a71cc0d70fba51bc9ca4e0b88e23426293926e986307ec61881ef1a12382c3b790330c51382e5558d4b18c52a4639a8a909a131cec1a98a911a123536978877f0b2e1e9a6a5c2dd03de4e14150825505e20ae46a3c0d901a234c616f80ea9a1326746304a918b8a22dc457853b1521334e21c82c09863165c1a98373046616a40f14bf38b2e553a5cac173047907ee5bd8b8b16d62fcc5cf8b9503de07ec2cf88b321422e645d1876f18612e6639d87610f0a2a5c34b8b5d17322e6a64bc2230f0507ee24d84830faa2e6c11181fa972b26244c38597169206645ca8ba30ede13a45d0859d215a1cd445b80e7115e0d4c1b98233186207cc0f893bb1ada18d43a9871b1b762d74625c55f206a1a2c85c4c31a0662d725f9c99d16b92e6608c9034972b1cec96c92d50a6e1a5c3508b951e9e2e6a548d3a9068230c46e64a8f96924f745cd439b99a639046258c971a120a846988d4d0e760e6c6a38a91151e4e1417082f106a609542af82b90ce6352c5f981ef0cd60d945cc875f0b8a22cc45a90a11d221e143be86970e3640d418b804701c9352e6988d4d0736351c96b83311732098c01d944d0595352613182ca9a630e6c6a38d0919a6352c6988b990b8a22dc45790df18962b7c64b8d419b9a393c6e44d319a622fcc6848cd31a960e6c6a3883f116641a43ec8355192e07840cc8c4b0406039c150944f05a21f5434b86cb27ba3502698ccd31a622e643358d089a63352c0f78d09130a45e41708c9703260d0439a839b1a8e14ec2ce88b3116e210c45790df065a098c1a99174873738e45f98d31073635243d18d089a9334246a4924d192d35261cd8d091a9635347058b990a821ccc3d28d491c722fcc1a08cd31dce07bc714936701ce1f546a0848707da23f43f7875b1b92312c727c63521a1382e6848e3917e619ac66940bb8ede02ea1cdcd091c722fcc113839b0b72145c86b8cd287370e6c71c8bf3044e382c083811909924cd42b38569189640cc669439b9c722fcc1cd87d51c7f089461ed105098615a42dc851718790e6e71c8bf3073634c61138d0887374dac698811d1c7e2e6403d8e73100244247af839b1e52010c94495709c7f38e45f98a0d0ad2342471c8dc517e538e60f08d0906a6312c1ba87a31a9a436c66994b3192d1abe3578dc89c07155470140bb83de165440280bb205113ee8a3855e8363542471c84fb036138e6a8491af207538de16082b91b9e51fa71ad07b11510936754824d0e91384e3fb86a1076a4eb2701c553251d0136026928c921f4a3c2a9929491931a843b08679080e255c43d890f2985205e2a58221033a07521cdc81707351ad635a88c89bdf1224a1f4ddf805e16449334ddb8e1e1d221acc22906b24ada6c2c38b1b0937662dd82cc9ba30e241c58469005d3706178909c9b470e241c5802f095e4a426cec2470b75362e32385e69b0b0e246c2802e8b771af401785ba804b0054012818923293616257846a9b0703942014d81820e5592218c48b071e10c26b8c5c5107e2e026b7c04b2af1359e1a982969a6b17249314d338e6a1662655c6c70e86432a652c1d703362682617c0470a3530ae2bf9524974b007ca17482191ce1b9a3e1c19f20991f063d485b6847b1cd49d483411b9a05bc6e480570f7e1f0c3e0882102b7056c11e832c96ab0d54189414f8aee15a406a84a302121114022814e90e7103c4394b31916e22bc45a90470a6e4dbc1ed875295e730bca3344e189c21df2572d007031e407255ac6d30db63cf228dc98b062102ee28d80ba95630d5caca4aada2aa4f22553c53f10ba437c92a83e081031b440404aa18da249e2093c127025204c473141279cd2049c77147199e7239bc0958eae85eb0bd438c4a9f805e484c3664a9d8faa4b3c5f74a998e5a431254ac4ad219113a66ed84e90a5e14d45d24a939b42548c1d084c8951b1dac3b690b9277d2a2e24a93c511212a1e122824705992a1686f81bc95074d6461a4a7f9b9e1a3219ec24d06790d361a6927494970d34a994a3b9b9e28a437f4a2d8f46551a514c6010bfe42fa50ec229034244c2506c22128c1020e04181d4842b06741108214940b380c5d84a03893e103c8b791e293d31ea43d3837123a90fc61f8910893bf260401446438be2185c32149dd80ae049403f40418082262a4dfc497093634d24dcc261057d264619f81d88a331464249848f1641146658e849b1a65118e2b284688847108c7678fd9084a3f6a213c5910a32118c2bd4423884e3fac2118edc884f10842138ed8931b1d04836498b82ca) (ReplayFast.packedGroup 6 0x42b49c282a106821cd407382e11a920cb2630c7a725c930c629686e7a966078c92644fd8a5a4b7c296844903e22b7c1cd86e709fa2ff4603c353152113f60c982dd0b8a22cc421853b073642b40738aab270a0a8417082f305a20b2c34b86cb04c600bc85c87dd04c2030415d8e4728be05b418b833f065a1cd427e8d5495570e6c63081e30d2225541a083531e951b9e3bf85c5117223ac459853b178604148c781e1031e42b4247867906de039c4288c0f105a0a8416886970d961b9c64e82d5180e24ba0f8c52d17f22aac651835303c2436c6af876f18ba40cc1b993e30ede2a945519033054207c4419c2550b7a20ca555cdc50a592a762168405238528d6a2c91db296a0a8c17693ba8d5f36c4912452d99ca2dec2e288b721be22bc6748c211ade350463c410183c247440828101193911263c1852d153a15fc11686af096e1e94813844903c528265048b6a8f2f34f48e88c9288931a2422486c38aea15dc81946af8d862a741138bfd0d862a74116852d0d5e1e5c5d04a09a3a22e8a3cbc1e10f2e27a66b291d1194d1e5e0c7822f0faa1dbc3d18797204e14543988d3b1b8e14fc5418d548d5f2a74357852c8d8730c454e822726521b0c5fd8d6323a20412361c41b01962a742968c31265208bc113822d0d8628d481389e903c60a849c281fb0abe09544c586aa8d872a74618932903c214b454e822d0d86436c60782a1270a07ec4c5958e8d870b7411787d5045a2aac5d18ca9259e34f42a484b11412355c81b8f4f077a1b2436182c7230a4bbc1af4a098682063c2a081e1203e30d40388809115e078c5048dcc9863390429646af845a1aba080c48702011abea5981e28a5b2a742bf852d0a9608b451694b70b6647546758ce708e6127c6748cc70b161d843998cdb0c7e384a296ca9d0afe2dec61884b7266e1e948979177044e33a481387d50a5a2f4c663807b0d5e383c63c46af86821abc80f8ceb1cee336a707ca9d18621e9425b91770a2e14541a3920098632a746738e0f16f630c49268c78986347546638ce90c7e1cd46e688fd120e42841d893690faa4db43d18ceb186248e2707ca9d16f6089c5e981e1045e1f546b78c7921b633ac3d19027198e4b3c6744d6f868e3084a5a91db2486010602087b693b319ac5fc81e113b1352e65191d11abd27663e483550cd62fe45528aa325be357c86d8ca303420bac85991d313b12a7654e841b019633943358bf91a96357c8e88e0e9a97106c0658ce5154a2a8c517841b0196317254ec783153a106c0658ce5154a352a54ec41b0196339454e8bf903c235bc3d08d5f21b6383e6518dc5a96631726b7cbf925be07846af90db25ca328a6a5cd4b18b92a76aa7841b019633943b78a9d03de40cc62e4a9d8836032c6728aa5154608cc62e80d719564e143ee8e6925dd112638384431ade112251aca3517862a745fe4d538d42213a51acb9d044e2d223f9d39901ca0862342c5670aea11121a6c1a104da48b43f941a5834a03f49dd420b868e28c2065c0cb07360d343428cbb041628d47088cea946b082c3bf834f1463165cac9420b997631e46738a35146233a41058ceb2a761f546a98bd3043e54149cc8e0e9aa731e41a98539243622cc834873503c20664a978c351842039c66d8255081e1b2c81b8471198e14942cc879d0e361daca16420b99ce33a429c8d5304161f545e9849b2436541445980e702320fb466d4d538e7653f45e992d518631a5c350886319b51a161a680cb07361a1463c8c3125ce32ea618c0cb069a0e6c3428ceb18f232ec1a78ce90e6614e441f88b7115e30846d687f38e120954a5a81cb062d1a1665d87f319d64ba42bc8dc517a6066451886851c9e11cca9e47f38fe62f4c2a78cba8fe74ff4674434d81960d3461885971d4a2f8c86a8b030fe61f5407381191aa53aa61ab825b1ac1354e6a98d131d523aae43c805c9aa7126c2428d529d53347c691953f0b3d3a0608c802f1d020b740724ea5873629845328be303de06743e480eb00ba3a0634480d925c53586049828e986339041a6839b14c229942b68a4b945e01722b6cc890ada348a519cf45181d0d36065839b1c820d324ecc33705561d040148181156526de0d085971496564a4dac471005d0d36335834d13b226d44db8bff176a28be655855f270a1a2c34192ee941318d46ee49d993b2282c5048ca90ede54ec3ea8c0f054240cc0f888d506aa07ec1ba8d9f0f264e0403382d091ab1dbc46a90e5219527660cc8355289e0b743ea8a2f13b254bc07380f117e626740178c55270a0bcc6254a2fa5be3594a9780e701e24b0c6ab49d99ac2359424d953d01ce03c46aa899d881e1b2c95190ca869b19ac2cb877f069a553c4ce8bb487ab12cca5f434d8efe165c0f090db06aa303c4ce959284171cec96c93fd25aa14dc6b086970d4234ec7a78d5483f703641ea40cb819630c465d40cb841607ec6188347019606a41a6953319d50d362e288b3214233a49398697241e47ac3ea85c5116e217451a8a310232336c13691db05da03948bd825b198e27641a640cb83f630c41a3820b0a760c642cb8bd3031e33a42e2918f215a22dc86f8e8119d60dbc42a885305ce39e40c78a33145e14ec1cd811d25ea032c66d4e818b8a2f4c459818f0a7639c48564e7984660dca738d0a110cf219c9394e698d06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7849fb9535116605b46f8919525be25544f490db130628cc5058c9d0d2e0a841688111131125560f08ca91aae06647a282a10d7a5464a9e48d5869e068457087d5018e1244a9a816d05d62acc3a0c741066d132e4ec84cb0b2e01cc1aa959289970404039835508920e6c4ec85a90faa4fdc45a8e9110fa1244063866b09962fec5fe86790a724b2c2168bb50efa156c12a8a54899727642cb810108920e6c2d487d50922031ca9a816d27ee22cc6f884cb00e61f241aa88b511aa0664a9e80e7152e21f41cd87d5018e255254bccab05ba0a849c282d105e61b2c360802f0bce0984547c6ab057525561cd8c5512aa1b2c54e48d58b2e0e6c24880c72a6a05b49fb88b31be20b743b78a0b193a235436585150a52149460781d90d862c7ca244a078b2e1f6463049d9940e01cc4ec822d0f4a4accabb85670ad2130c3ea84490736031c080903328152766503807313b20402503c353140d2a1612a8a09a90a501415d4a078996281c03981010cd628241b941db833e076a504c22d1a962fe2503c10100e611241cd8dad0ede19ac11682291ab62fe45528aa30faa19e424981f71aa231741aa87c90d9607ce150903305a207cc4c4c1170c5600a2265c4cb24991d3e8288e970bcd132e2658073069e2622265c1010fb201ca080c0730a9e132c3a7807308920e6c5e98a0719ca08b43d29577098612ac3ea8cdb018e03c475c81011dd5281e0398a0719d6436c63c8c21069e33a429c883f116e22bc1a68dac940f1d3c03987a11fad1d3e3a7854f00e51d3e3a7807317a61dfc8e88c79069e0dcc4c4c375045a1e9a3cbc16d29fd1d3e039874f045a11241cd8ce717a633ac33c8a2d0f46159cabb80a308e6336c0fb953b0fa91d3e03984490b521f541cd80c719ca339c5e9848f0cf24c8ca9a88b502da21f47488c2125961df41aa94d48b5354ec039452d8e66124c33c87611d75040605793d7023501ce080931100e5143e007874e82030404153807289fb1b7c7b042598faa0e6c34880e112aa44320fbc0c7080e37c4627410180e604045a480870faa11241cd81f7018e09643738a0884fb12942dc425980e611243d1827d073104063c181f709fa1124039810117f6078c13e8d6323a252cc0824101889201cc0fb84fd07361f54249867903c609f415093e104b2031c2c7810117de2ffc5fe85490ec21b9c3998bc31b4a0d045fb83bd094a0d4c2af82551c663b1c35594d71cfe420a080c44900e607dc1cd87d503c609f415093e1031e2404080837103ee0a84224855f04aa517c3558c2f0571040628794f31aae355497281008a1f4b943cb427d85420d7c16e876f0f4620148148cab0a1e4fb41ba90330a2a149436082ff153e0ae415d8607016217f401f83fe84b31e0c29681f704b22fec6b191d10dce041212cc1f709fa1f5403d8449073612341e480c700e619e40f182590b5e4bc212cc2a10012200476982b904b209f4a2593808a5b0f2427e87d508920e6c06381f700e61e8c1cc850f8f46201428a90290ede40cc3658569099216c227ec08700e507de27e81f700e6089cac487a5089214b45bd850f198d14b611387a51879143e1cd87d5018e01ec75c88011ce507de5bd807309fa14b411384490736143c3b081f70faa031c6748ce718f21ccc33c84931b4a0d049678cdb198e12941a98f4683ef1d842c5844907361fb46748ce718f2336c3998679152e30ec6d2891f03ee2a12296c07309fa089c85781df03520864224839b0a1e162c6748ce7187616a2287cdbd19d513f65bd84cb09fa35bc5e990db18f113f627e80730a1e39dc675450f88920e6c28787d5018e132c5e98cdb080e11ec5038df10ef2313a287c07309fa1e94224839b045e130c9bb8f6919d639dc663847519b513f66b7807308920e6c67587a309fa1f545e98ce919ce31e40c7890109264b3c1a08cdb198e12941a98fba89fb01cc117949e899707845e9439987361a4407089551db904d6063813483e3470c2654073986214b40f884490b060e6c27e8073151e143c5d1898905ba07bc9c187d509224fdc5d088b5130621f434b8b5d270a0a8417882d1023203941cc8b9a951f2dac224839b173e07bc9c187d5018e4fdc9fc88b3173642840d68b991745295638d94f52659261e023898a80e7112427e8c3103e201cc29646298df60b02287c7a1017501ce1cd85c5116a21f416e81ef27061f54248850f130e1b3c314938505c20bc41798a5500e62aa41a992f10abe5564411c271228d01ce0c985c5116e437c45788b310864d349d483410fd637346e48723065a01cc4114a5585420b7450584fb0232039464e839984be0e624c3c1ef2a9e143e3b792df20662aac60744fd889214b42c181f109fa2e740f793830faa30c46518aa505ba0e6c6ae954f18ba4e1415082f105e6143c43e84fb023203946a8825f080e11ec8d244fb85420b4435b84fa8a1f23fc3f88d4089fb07bc9c187d507361dbc0d692df299e40cc6a884cb0d22255423d8e4283e314b40f884fd130e26245a48c3116d606648e88ba309d242b40738b5d270a0a8417882d10d2e1b2c547835310661f5227ecc3109fa07c429685c5116e437c4578c630a1e2f0c5da8d4117f9143e2e288b3214241a429d818f215a143c4f480e7181e29549394c638b8a22cc421853b17fe32a46318d65031e) (q (ReplayFast.packedGroup 6 0xcae284832a9a9715047594895973222520dcc53d0371158e2b195829a93297ca474d3d89be5662315c3570c5534ee16e8d9e89e712642794d1f86a649623c4c5410f1134261a091ce985b1e846164ceb88ea4d0a673c2471bd52a863098aa099cb12047664b39a6622ce40928e5a99b715f42a182c10576331e059953899531a241f440b5816a54e2653d38505420bc457082d0867b09bc16941dd83de15f42a1858f09ae0bac0d482dd03ba1dc481f41dd83ba1d1c19e43e38c7e14f41f14c21995630842f38529055a0764181835e99471cfc85a4bf985be2fe264fc72d2a4504de03d8481026d32761508055087e157a64ac79f017506360838ba10319324e5148650874f061c1d34c7982321af425593ca98c71ea4a084bf1a6ba2fc2627ca990bcd12ce2598c4f2535317625d9070810708740ce90ab11e2151c0c2910301060c0c7c74c558b221d1c7174c4f88264f241ce84b302fa4dea617c407185d020e0ce821d2156020a555c5cf0bc22aaa61fc6bb020e276261ed0cf0f392a361c4838b136926c654691268f1f1ec44d84217820e085c2b4818c8e9f53bc3a741dda0a207742f3474f8f1e481c8e98279063a0bac90382450e9d30ee01784af1ba130c62dd8e9e985f11d489f418383060e9a610c9892195303e255811925e648325ffc49f081e2ff608c8d0908d52fee250870097f307bc29080ea882341442084bf782fa060c0724bef874613d25e9c38d085d2f0e10e8c3e976b135c6e79082974711ac0174ba1848a091c1654b9f8986327a42bc53108ea215a5cec0e708dd15b62bf856c953b0a843e4835715392e6e01793bc97330d5c04c928a96d70d2ca944b5d8d7a29aa54bca9706212d260f08bd8963f15349974ae59b5e5402570c103277a393412f933c95631a249ef4aab8b760e2c989802e91971a8c35288ca95530a8412f82ba954b1cec96a4aa386c2011c00f80dc953f067419b433b85a20b4c15182d8866f0cdc19d82ed04ee2bd254ec09914be20ca096c1bb025a245a501c57f14052a5e8be830e94d7127c9204a6383de40ca530c1192b39297e1228243051d295639d858b00d206648324a51876a11d4443922894971e7c8794a358a62555a519c68b28dd282e0c08ab0904f4444413896e93d308649cc802f1b0508660e481190a5208623cdc7b10f3527663cd87990a5255521b4c1ef06d107de23d81f693131b2c01790b892ab15a4109400b801615e485748d5897245da437c6870c961c1a2b6c4b7248d13ee2c4854126d212041da87ef110e4fbc3c444e984da0d2492191db0c8e192c17785e7054a37621f4c7010b5e1bfa196ce1924e506c603981b103e60cb41f4826b14ca298402e82a1270a0bc417984fb01ca097c15d91470d0e132e1388dd887d301cc5f181e107d10cb6a728cba836313a426580731716348468e8d23019620fc45988b7110e22bc86f856d191237346e48cbb0c6a01c40f790eb0a2e0cb410b8e2901ce04643ea8d130fd6124406381b119f90cb603981ef21d6347441f88b32142084443740f985c20cb413180f890df49cc34b886e8adb01cc0d490eb03de32ea274c07309963c2c13544cb80e613a468e8be3099615b2274c8d50faa01cc27481f31716297c5318d211a3a2f8c0659007092207840c78ae5018e22cc45b88d901ce03a442188af21be05cc7cb823d1911235603988d51a4107ce0f980731a3d07ce03981f31a411166a7b829684b315a410a41f380e6116412c81f317c6088486a8cba83e701cc0f081f307d3132c53541f380e6096422c8cbb0ede01cc61b87d514ca29847088c8903320fa419f87c912aa0e6c4808d130d9607cc02e43e980e630dc3ea8e111912066439a83e912aa0e6a1f4c76f03c2240468986cb00ba432c150852506ca15dc238846901ce129410183e919f925565328a611495116603982591a3a1ec4065841b0b0632ec4aa819d0176348c22c8c951a2525560398cbb17c6078402e8955296629aa4aac0cb083601cc5328a610ede1f2435382a106ae18ac3ee8365106602c247dc20f0af5079e12a831505c2079c19648d580e615745f14449869228d2214c47927110e6625686cb1bf214948654259889201cc5c58a5f1a42347c644834103261cd412c8d1d019617149d4848f11da43fc45a87230e3a48640b9887d0c6e07f4204425980e634845c5844904b2348c3d4807319121cd41a08d1f08521f545b68cfd204e0e6c063852d19760e64689951329e510a68e88be3216e32ea12cc07304d63aac0398b8b17c63484224826b19121cd40c983411a3e10a43ea823116da33f48ea839b04b22404a898e051a2510a66558b8b1a42322439a83411a3e2994530805d270a0bcc71c839b085233f42a483d3097e344c655938505e638e417882a1013a157c41988d527f60a0c360938091ab10041fe852507660e34865869711f510a633c848b220223f4482906911d6489402e8429240916a62c48735068218fc23f9101076a23f494c888727e5132e5288cba820312643fb885d02011126720826b80e632ea080c54100f609aa039c8d500e6040433584cb13b211241cd8bfd0b521f540638491107e22fc1aa87e5176a36d45ff89830d2e0dd415082d101ce04cc038862b150a1bdc6ee48d588920e6c039810113b2132c2d487d50922031c3e4835511aa) (ReplayFast.packedGroup 6 0x145c0c5856913d21c6c19f8017233606340f9502ba03e2fcc64b835320ae40945488ad8a04b325c575501f97e6407c43c8c97157d407e64b8abaa03b11e485e43f1a9260fc2802cb2b268d3b5e59593d08a33047428c47c78bd61f1a5f1c07317c530c621f8ed695571794555423d847a06f21a6c35106990cae1c1832a953f2e8461840c581e2031219cc34b153d0cde19c8336994b2094652456389b2158a228ca8d08a134f620d8d3c98bf0d4c8bd4b55830a2d52549ca9318bd23b69c193b1014e15a428b818b067e23b497f816d218a01ca7fec5c5116e437c42e88af116a411c459853b0b0e125431f910129020f3a072c119005e03927fbc25f062e011c15c4c398ee630e27f5cb2b281e03ea7f2d20f04da487c1654379830e0c5a0f6c49b092a2bf20f5c7a706f1053e20784a3274a452c0f681eb029e00a2553caa7116d3c8e2a68f229acb06748c4817b030203946b24fdd833a14542928a0b01ca260457a48f58d2e23d27edc105254a34aa1e7c4d102ea25bc44f83cf03753f5e20784a32a924e947314fd58d12035c25d89549f87474463d4fbf96f61c945c04d67a0f613d2316c62d0e09100e11190c12722041c5558403281e024412d86fd1acd3ef663f91d117b13eee5c88a611a313e5e5818b1a9ef3067487842818d96470a0d2c281296a0694ab043278a5e0c9a1b4c249048e0da45104f75848e4c6c4724f6f8ad2145c0c64f6d8c6a023a7b5c1850a8e310c863838d2b4232da7aed1a90aea4ed27add00f117a33a27a5c18507491576100855c9c271c6c3928e1300e53d162cc8afc9e874ba451d85671b1d362638d87251b1201ca79ec18717df15145f74a8b85de262251dc6bb150e1e8435d92e9217626c42b38a3a874b16041d249d981ce27620dcc49900f622bc42e90df037113ce54581b721ee16620dcc1b909e53cee365811907213c8e1a581a1030202540ec4f21871e11d47ac4a5194a221ea78fc1b300e5220644c855b110133762988cdc87df522c1f74f11a89a3ae22abc3b50a7a16340cc87350aae496a6cfc63f1b3d311e62391d1181133960d491c48e9b0ed424085890a82063c0788f1119ca496c3a685569e3701940504f178d924f62032c06100ca3ef278ad2c511253c3664791d11a5d3c26586890f16213c1e29a817503753c160cc8c349e0714f48a84efb9df62e3a780c76107c93bf673184469df70d040824ef783c22f2a01cccc32a0e00e21f7cda1052e0a3c1f7862720cd360e9cc8d8289930e9c2644ef3921e323a01cc039178133a666693c919d10fb624383ec9dd3104c068856c8d671acc2374ee19632340c2468d0e8d6711b428985650b65118601883dd08c21aca76fc48f161d3b760c7853b215928ee28a8a3a9db713e459d4ecf971a0d046454eb39d9e2f925d1c1a321f12cae1c4838b17452c8e00c928080070b5c418882d20de41d400149dd828a4e2a4dac39d20cd133e1e484ce92ab15a481243ad8bc20e2c4c483ac8a33126428c484d8a2a21323edc5950fb5233e16f821a86bb0d7438b82fc919b3acc14b481994d6144c6e3407f805a01fa321c72500e5185e11089548be30f2426443ad871226d2134c3c9075908fe1ed8818839b073411c40018be2185c32188cd119e422c409826900024002001c23f0006400240cc0330bde27749c78818963b2c744dfc491137d13e627c8b2a8f8f1b443e34b1d963a123c5914b1d9656125458e4ed78c0e4a5a76ac2710d0e4142767cd2906d6322a4ecc6bb13b109f62a4827c92ab06744aa4ecd89162ca2765c40711113af6632867918993aee66080e3179524662a589189d1b32ec3928cc091131634450880711123a3248cc19d12313ad656680c717bd036e01f924f01b53ace01f8eb09d5734041c78d0c9d4b033c478819b033e398a259c18309653a7e1b58f08816b135c05a4c378f4a43ca490cb69191e30dc57844298d4210a2446d2930d4230d44a8850d111a248491c4d63a0a2358a701c7a5223d354e3b08cf6921f11fc374c53f0e761ba2464c47911911ba635083b5121d0f9631f853d09321ccc6a987f7076a1ba442e812507c9275e39986a113ae0ed470149d78e66162c31f87f7076a275a3f9c19d0ac243343f94e979a5619e46874e7f975639045d448358e8e20d2735c63f1991396e0d181eb21d5393e12a82929c871c6c392910303e52b961a8854715ca44f271cc19d238a1454505834b29de2e6471c8e42973305ec1768f8e93bf2f0c0f58107043a06748558b991c76144c4ef4e43a3ca2bd271cc34b033a06040bd8a9f0fe6039457a85250396139a719c1ef01d538be0c0949c9c334e1417982a11bb21a1c5544e138b02440a707c25510811db63b6856724ae151c0c28c4e9be3431c83d4d89830e16046c446e98c7e1ba2654cca9296d35be110854b1add37ae904808e9b8b0cfc1994db78d2e329a6d7c4991cd5367e7f392651fdd35be2bf94b70f5228324aac95514191fce0ce87f29adb3f447e585af1ea91ba635086e911ce221c8509096949b29344684d659c7a2bd26b1d33b06c9357e23d902a9abb012c89d4d5b9ba236da62ec0cf18b92e6610e8b9886f71e841bd40818bd602026abc47b1be12aae1c48aaa9aab08b495943698ede0da2359c03104f5060e2a381828d5b1acc35686b9005e179a6a8ca5f1ad9))) (q (ReplayFast.packedGroup 6 0xd4c97883230813298c2af8ed52ab10c8e03b840306a607bc9c1930925be10441918a91182e2a4441f88bf0fca22dc45788b51d2221f445990a10a721b3c100873323be49cc1b6885510a6216442888c7105a2b644e289c105ae115c070918318164e4c760818d026a30240da84092362303222bc9c1138a1ccc3b0841b20b63034194877d01021d4a194c7230e3a232a191c07708060d4c1b9841125e207bc9c1930925be4d2422b81e316ca20fc45b88af0a7207bc61c8aab05ba477c55d8b51064603845ac8491018e0ca438d872b0e5a1d5c3a985e706360c8431a827105220c1c75f432996b2259c4b2883f11664284939869715560b741948b5b0232382c9378565082e069c8aa8fc0865320fc45990a124e6477c45b88af116a21f429c86cf080e10b433d877b0eae3b1418d82d71146232c41b432392ce259441f88b3214249cc34b91df116e22bc45a8e910a72106c82d8b5b090a0c8c5ab83d5121613ba191d0a124e61a9435183230efa1d5c3a9831b0c7a0204451908e8647428493986cf0e461c743bd88cb106e20ac16b8e670e12448c0c58329064649bc7c682c31f211c2671286fb1c3d104603b840325be31bc201807703de4e0c1a9837316c6171445f87e5116e437c45a8e9110fa22cc8508c3915560b743b08aeb0e12064c39d87850d2e078c2088c510922031c3d9872b0e5a179c138864723ae0a523d9cc51018e2aac3d991b10c9e151462c903b071a13d485f947502fe061c2b38d3a8f673144622807b27aa402c073816d24de0c5c28b8d668823135c55582dd03de165482d858118b21ecc38d872d0efa19cc395841107aa09c4323933905291ece2c084ef188a01ec8058d9902da46da384d3091829134e37794df0b75056e41e881f02b5115e3b08b648813031c24885872b421a94351840708ae10b444f85f309a62312201c07722c601dc55588bb080610245238353152232042748c2888132aac41f88b5208e44d403988d9117e1f9445b88af1d2222cc850853b04021d8439991df24e610241a98a9115de0db442a885310a21ef4463882d0e121df43a987c70f66020403d818c8e131a5c543871b06763012204c83f116a411c89a8073068e53bc41f88b7115e22cc850853b15561ccc939869723b61c2490782ed0226043407291552939100e03b8aab117614ec6a98cf7147e167445988b5116e42848238e9121be230463f81930e761e1434b840306a625a40398c270676095438d872d0e561df4339948508120aec46682a51b1525a629d858702ea0f3c0dd8ccd00e2193c6ee8c26918301dc5558a3f09d2309a45dc077170625cc5c087610e6614e48ef883f116622d445b90a11d2222bc3c2869712d22d9c64b8b5306a6095445d833b0e361df43a986730c6a521420488cc86770954188831702ca061c072833a91772e0441f88b7115e22d474888bb0a7225c44ba81b11f7e374c4f788ed0efa1d4c2f9831b11ae195430988c1115525a603b8aab12e613a45a948ed907e22dc45788b51d2214e42c38725246e1df43a981f9083a020246cc22327623dbc9c146299b06041c069825f0c523faa204c2550576521405983d50c9e4e2c6ee418d8922506203bcbf3031a52c403b8c1306e2206a03bc07717e606340f79179020a21e45b08a9118d506361a9818d00ee2fcc82b8105152233ca0c6c07716fd034613882c5187901de03b8bf310f2063403b849b0b3e22d412a835301a214ec45c88eb117e1f9445b90df208e04745f9859720ae23b489a8a9103e627d44fc896911b2030406381fd00aa31d40dd82a30b0210240c581b918e638f455648d98a7604cc0739019134205b40dd88d903164ad24b4c9f913ea09541a980712632377414792610c6a189c32690cf12d123b65f9818d00ee03441a9849b0b3e415c12a853b117e1f9445b90df18fe064c47681bb02da268480c80e703fa04ca476c18d00ee126c2cf88b5148628fc5f980d106a6415c12a853b117223ac823811d0b2e01c403d8ddd051e498466686350c4e193486788ed03e625a64b48697058a37b437249698a8a09543ce852522420a9402a82bb05a202bc341811922aa4f4cab148ed89be2a5c32d898b20ba50ac7fb87151af90de6396837881a3063403b811d17e60d4c12a887920ae2e044b9897701a2030406381fd00aa52145bb923705462dec2049019134245540d3826f125a38f416986c72971102608982c322aa2ab414789a100264a22068c18d00ee126c5f98879170214e482b8b670e6a25dc4b9825506a6102480c89a102da48dc46c8b7b03be061c0d688cf16f20a8c9fc805501a22dda204cb810a7209541a9849b0b3e22fc3f288b7115e039c08c813316f201c49fc8ddd051e2ddc31a862705861d4c15d871b1f7e13bca5c407797e606344b489ed264622d4823913503e60d4c82b807705ba07bc4c294b105e20bcc54889c711d901de99188b5208e44d445b90df115e21f424d811d139230146e492cf2752373403b8c1b0e461c7431b916b2846102460e49ed97e6309c4f689f103de2614a588c1305e20bcc40d81e306e223b24b4cb532962304c40d8371130a0bcc1788c13296207bc16e896903c623b66558c390556179c12e872d062e061c698418d97e6407c8158879031a0d4c82b8b0915222bba0c6d3b12706430411188ed014e) (q (ReplayFast.packedGroup 6 0x1cc0a781770a5e4b64193835506d2513c57786430f2e23721b4c073201e1ccc45b88af2a7640f457e432780e6053c0bb83270792082c29792d9201e22dc86f88b5208e1ff4459906903c227dc4f98b6702ea23bc0c79225122e25bc1adc71f0376064405294e9006e1f3c848835b05cb0b943e2432780e6053c0bb87330a5e4b641058b671ffa31ca0bbc52f0b2e33dc96c8c6118fd053e03b8bdb159601dc5ec8bd700e654ec03b918b1685043e3bb957a817321441b7407780ee020c0bb85f5021e01dc0418597029e2c0c55794b1017206743e48369005e060e2a382e91416504a0a7c5f500ee020c0a781771971053e2fa8cc1021e01dc41f88b3110e06142a3819d05d246240388cb51b320e3427885690b0232dc61780e70435043e2fa814f0b2e01dc0418b03155e06743b7836903de0fb43e481830d72432c28a85251cb2160c6ef810e830700bc0a7808300ee1f242fa859706d23f74715414f829e17d403b8cc302ee17d41938cbb1d1a053c6618a2514420fb403b819d03061aec80c821b0af23f743ce41838bea2bec65c8485198220fc45b88af116a411c45988870a72053c661807701ce38446388735030632d4ad286410ab2084a1f6c59700ee17d404183ed16061e3c557410f9416043a1f6c08300ee05dc03b83ed0bea32fc660832715f64c8c45b885d093614e4660819d09ce32e465f8cb50c7e465c03882e887db17d46608cbf01060c9c57d8cbb093601dc2cb87b902da1a7c0bb8e8d0f6232fc6608cb5099a367a193d25100ed020e0a785f514f2020a0a7c14f0efe0b74041414f8efe17d4510814e830714e43a991732696138c31a816d067e04261c692be81070c9c2fa81091986020c08e85970f56060a193c5f5021229f46618077033a1f243158e328483100c30641098106165c2fa87ab0212053c08e818380ee5674530802f17ee04342a385f5033a1f2471981830482165c35f84c71e3207f402e8ed92a2654e2120c09517de51140ec83032271053e08480830bea01dc5128cc1297614e4399883f116622d445b90a110fa3a4445792730d2e01741208d65029d09060c28547033a046410d85690aee15e48818a9908e21c6c39583c30efa179c3398670829f3304512854709ae06742ca8cb91ed61c6c39583571c721d4c1268f790c6a383a084c083021201dc0a78a61005e35920a7c5f500ee2984ace80e7023a1afc193859d1166221c1208761029e1ccc10989828483344c065923f19f9084e2ce88b7115e22d47488587246e1c940fe81f90efa1d4c579841d16622a820a7c5f5064e1674459888700ee567407381af1a063eec61783ed1a1e084c69541098bea161c5118a1f1d1a330465d94bb11ba14e4399883f23be13446e981f9116622d445b885b21423a4445792730efa1d4c47686590c26069c2f988d7212222ac045c2411159020e03b808b0a8e17d40ce80832b3a298458180e7005e2c4458c883f17ee22cc44387c91c660e9c5878c2f161a0174a899444810717d403b8a2515f62f0c2b48082811717d403b85c70bea01dc084814f16062c644a689490faa20fc8ef87330ec222cc8509273034e253c0458af0829f494457d41098bea01dc0a78a61144a04220a7c5f500ee053cace8b0301ce2c643ea8b110e1218bc58b82138f923a0402e414f805e17d403b89df15f504262fa8077033a3a3457d8cbb196a08740848a9b042632dc2b48573029d171e7cb8cc289cf061434f433982e2171a045cf231732067419c80e515ea149404584e68e132c343ea8de7161d1afe8f79210829f15e40a746a589363b7a34fc19d231118a62428d168bf33d1458345f58a9e01da28ec13d2a390db63688fa686531e5478741e783ce376c3a48715062109ee12485d10486178c34f41e78baa34d4a1641e59ce63d040958eb8834f20fc45b88af116a3a4429c8dd30e4a27bc3a9877d11da0c6c30985ef0caa236c38688c4815b0e34a1e40778c52079c43c81e70c5201dc2cb81a7047202b45558a6305ba360c3b88e1910462aa2056c59700ee069c11c827b0b8a22d474888b303ce18a42c387ad1bc2396c53182a1275e0b743af8f3301ca00ac12f8f290652170c0f280ad10b50ca6414906f200217d42fc877c834f079c31480770b2e0ca480a81071556396c53182a105ba069c3b882d11c9a1f742dd432983ce07bc31480770b2a165c80a8e29020e0a84a8982dd0a3a1afc1688271041241540698149200909ee03b8b910b2e0db441f88b7115e22cc850823903ce18a443c8b9120122da439a853912fe25f44bc897b0b2e1eac5c992730542360c9d78f330056097c08c8e671e522e24414882b20de0ca413d875286db079c314887900ee2e444bf897b03ce18a45c987610e6620fc45990a11b6e1e120f3c62900ee0db45b98c71198217140c9873506824ea445988b7271a1c6c42188af21be05b46e68dc90c6a01c40f3463d84aa0c521b6c3190c5201dc10085970c7a14ec2e288b3116a22dc8508e91115e287c5118a25144233048108cc323be0db442a869d09d232fa34ed2731d3a1a7434c87230e3a2312351c5bd1e6a0c5a31ec07716e518a603b805c88134bc4555835305ba102222bcaab29de13a2191d0c106451046396831688070bbc3a043239556088c3149390831b401ca0e818c80ef01dc20182dd1556) (ReplayFast.packedGroup 6 0x5d440388090ffa437c096414fa5b22d9a087c8b721be22d43fe88b320d207840ba818f244a35a448b40b98b2e01dc012806f823a01f201bd41f01721f5a012c025029e4b7c039814f004a01bc01b852f09a2161c0f1900f116622dc45781a71c824d4c0878af90332227c3928dd3246e1d4c1c6816d079a4aac592410fa01e22dc45788b51166078429792d9021d069e03981e3029e0094037803706aa14bc0d381a108060da455941e380e6053c012806f006e01dc56a8ad703c62b2403b893312620c920f1cad506aa14bc0d084030b3a22d4823952d156500de0f1803725be403c45a90470a5e069c12d900f116e437c29792d9254a2b120d3cb3d25b22bda037c025029e4b7ca9d81a700e601bc1738e41201e22dc45788b5208e22cc29784d10b0e44d43928dd305ca4d241c681990ea6227c9ae83cd172d0b9e039806f201e22dc45788b51166078429792d91c82411c89a896b12da0a7a0d3d53b00e601bc80788b721be22d43fe88b320d2078429782dd034e2e9c55b8175031e245c912861903760304073807118de054437a8ca6834f01cc037900f116e437c45a90470ffa22cc83481e10a5e13442c392d91c822dbc3b08175031e25bc48b922510b606ec06080e7083e01c43938c9a80df4b7c039852f00ee54ec173859d116a411c0379135169d01be039852f2a76167445a90471166428417380770e663904037876123be374c9399135070225840d34325a3be1d84399852f0b3a069c4ac42e7aa7601dc60180730a5e01dc2c38b4d0b3a22cc45a88b7208e437c4b7838d0dce2f1c919873b079e2fc2037c0770b8d0096012814f00e614bc268858705ce0d543e48345201e22cc45a904702ee01bc5f9876f064a066439a90ad113e039c1d983ad0c5617d64c08d3a875b173c1d64325829e01cc012806f05ce0d54192923702da563456c445984aa2a3a037c073068a053c0128d4d064a0b9c3e483550a5e2cf457b895d0ede066485680e70c5634ec0cf8e3d00dd0da60b68e4701822bac9c282a1060a0ae21a2c073029e00946a6832505ce1f241aa807715a62b5449a8ad715921dbc39a87250b322b3c73d904729064dbc0b6838d0f8634ec04a92a1254e09fc62f4325940e0b9e03b859700f9096e89a8abc806f01dc01b8ad483c7165c03b819184664932087c93b127a0a7a052c25b01261164717403780ee165c1198ab902ea171445b924d21be06f45644025aa760d4c0a780250f0601cc91b816d2b1a078a012c14f1a9a390403985f5201e22dc86f88b5208e1ff4459906903c214bc268858705ce06648fd90ad17e61dbc6e0802502ea23bc48b896f25fe06ec0c88037014a17dc192836929d21f3c3e887df10c203dc0878396804b00944c78b63054220ca173d00f116a411c3fe88b320d20784268858716de063c4778917244a25bc97f8777006e0d1442d884b083e0b9ca0f45f5aa76139c03980770bea18bc1a9860c8c5f300496d8b4a8c1b01cc2fa852f00ee167445b88af0c1a1cd45488b4f12c61dbc6e08725207a1d4c5a38635013a3542306c0730f06009403b8c03137a2d34306876f11de004c38d83ed06c208240f1460d80e601dc6018b4d0ede23bc3c18dc10e3606246fa83168beb01dc5e385c7a0922d02273c597068e2b7cac944c78716382401743ed862644b418b82f305e2096c69d93bd010a09bc6a882d30596188472b42e5a01e22dc86f88b5208e1ff4459906903c214bc50c8a1b16e205d48c7818f11de489448b896f03220dbc3908037014a215441e82e50f7505de1248243152d053e0bb9163029d05de0a7807302ee078480788b3116a22dc45783ed16122c2c4a2894127fa0a7e39990a10a5e13442c38725246e49cc6e987610ea605c430985ef10b623b432c88d7212222ac14f88ac87db54ec80788b5208e0fb43b08d53226a2e0a1f6d00f116a411c45981e10a5e13442c3885b07da374c20e9135071a2ddc938832687db22dc86f88b5208e1ff4459906903c22e040ba818f244a245c4b781bb01ce030420f80710e4e335a0bbc077159601dc5ec872511de54ec5a1414f80e605dc80788b7115e0d54297953b16121c9491b8dd302da0e340a78aef0e6a17e41cac75306b718d495f414f829e38440bbc17700e6403c45a9047029e0e541ad8b09226a2afa1cacb7f226a33ca1adc35b06a601cc0f0900f116e437c45788b5208e1ff445990690a5e13442c38327072a05d4477918f031e48944b788f3122e06ec89a877701ce03040388c7f10b60544192841f06d2335c25a8ccc872b2e045b392370e6a09540b6903d254e2dd404e8ddc86b707841a38073201e22dc86f88b5208e1ff445990690a5e13442c3835b02ea23bc0c7922512de245c0dd91350eee039c060807110b6054420f8cd7096a299a1add00f116a411c19394ef12ee0692193cc27226a2d4a0bbc07300ee2d0c0ba923717b1053e0a7807302ee0c9c5228a4916160e541e483ed201e22dc86f88b5208e1ff4459906903c214bc0ba88ef031e489448b896f037a0d6a1caccf500e6403c45b8ccf072a0fb6a9d8b82872b18fc4778ffd0e964662193c073029e05dc80788b5208e14bc96c8327160e04141a383951996287489a8b7e872b14bc399900f116e437c45a90471166161c1b4944f16fd0ce68f3833907290da60c783ce864f)))) (q (q (ReplayFast.packedGroup 6 0xd1c4b98977107e22e447588b710ba22bc45a87fd1166221c29c800d0b0218fc24a825b02da061c0bf946901822d4c07f8b79076a0f7c9de838d11ea114207fc40f09463f5c07f891108d9096e31f897312ee096a172c17100ee20fc45b88af001a2f5c5a18acb05ca2efc8b594e717990b960068347042601dc5eb883f116e437c42e8539001a16045e688910c7e1254a408207037601c45d580d7290a39446ee868b04ea194214fd1db1516483a12dcf1d074a145c20188352745084e2a293c9073a13bc25a8309229e4e82103c4950c7e224429c84f2829f053c5c1417182e254ec584417182e22c245c0807717b214ec0c790ad01ce28fc521800d06a6081c395872d13120b4c16882710bce0a946134207947e290c61380d700aa095435141958b7a45520b8c00d02e206549358077161228fc25d822902ee0d3c0d08ea511e203f40a941a78452388a0cac17100ee00345848b8117b214ec0c790ad01ce0654666839d24e2309a0cad3f119c212ec61380d724e205441c68f1282e3165c3d3807725ca05da0accc1525b231ba05cc355014901ae16082bd04c21c2a012c7c9013e193c14a82971aa209c4993400d801a01ac96f806b0d9e02e41aa800d004a01cc297837505ba167445988b720d222bc720815903c2065496c8199215a30d407380ed02e20a849c282d105e6134a0b8c52f09a2161c637909f0e4a05c46e9419580e60d540ac8195182e0b94659419580e614bc012835506ea167445a81e1116e22bc74888b321420b743e48761032a0a849c2806905e6134c9c082d100ce039c856850d0f0a069c392875304261df431a84732475069e50b8029022202bc65093951e9a1a2464d41958a5e1674459858709a21d8442d8385116e22bc45a8c1513820a7a0acc07306aa01dc0ac81950542069c12d8c02834f0a841aa837505ba4e1417984d305a2039c039852f004a167445b88af116a3a4445990a100ee1d8439d878500d2069c392875304261df424884971541069e150835506ea0b749c282f309a60b449c080670f9226f401480af0411065603b8bbd00ee2eec4cb8993064905c63a9889f0bde0f3430a41598a5e167445b88af116a22cc03b899f13362f245e3829f03f248da035c0b9001a0094039852f09a2161c5f987d9034e07842ce88b3116a22dc83487fd115e01ac0ac8105033242b461a80e701da03a417389e713ca31ac91b87251ba61cd40b887530fd2227a0acc02500e6078429783550b3a22d43fe806b116e22bc45990690fb213442c38159032a06648568c3501ce03b417382070e4a374c39a81970ea6227c31b863b07764c1a173c2dd075a1dbc3e48355270a0dccac6818103960c149308d3a840f31444ce8c58832b126c3bf8207246e374c0b683812b1a270460582e7032a3f8c60642e79ba60e0424d877f138230240ca903d181a1cc4432420785ba285c60a8a2f1935069e00680b917e61f643b787c906aa01cc29780770b3a22dc45781a71376300408287250e6a1d4c31a862b1aa2022469d41a7801a02e43ec876f06aa0094039807705ce069c103903303be056419c8de3246d069e01280730a5e167445b88af05ba1dbc03b81a72066077c0ac8339032e26bc5178bec86730b744de8a2f17e90b9e5d48bc705cb0a8412dd23702da1162103c52f0b3a22dc4578077177648dc3928dd30e6a05b41c68394834f2eec5d781978e6a40f20acc49b0a5e167445a887d02b10656834820727fe30d4206836f032e06548ce4159818e19e4965852f0b3a22d474880c70cf235cc270932c80d3060412f825a801b069c05c835500e600340ac8db50a5e16740f088b7115e22cc83484d100ee161c3c68177246e1c946e9816d05ca01a40cc873510da1d4c1e6939f199d0b966e983810a5e167445b88af116a22cc4f9829f190105de7de8cf682b301cc297859d034e078400680b906aa22d445b88af06324b9c1b98159069a411c2978177148613a216cd14704c2097c2dd85e708a20a946ec82bd04ee44920acc52f0b3a22dc45788b51166309c4e689c9053e30a2006c0730a5e16740d380b906aa22dc45784d10b0e0b94173800d19e6041491b87251ba6066439a816d10da1d4c1e6939f199500361aa8073004a14bc2ce88b7115e22d43fe82e703c228c4035811d0936056491b8dd302da05c41c0825529324e7c31581fd0cb61aaca4585e9141201c420d8daf15e60e5c51380ed01d200320acc49b0a5e167445b88af116a0b9c0f0904702ee2174748887d116641a408e84d10b2e161c5208c7f147a290c0cc90ad186a039c07680e919c21b2c16982d105460d1490a846d03e211c424e92ed0a2614941d98ccd14161e7444f825500521d7c39c873d152e056416c83b3255e526403883e107261c6c3be867506710d16202840f222e335a173c52f184e309460292370e4a374c39a816d071a40f43a9835b18350b9605c8355136d096e18b890b0575078e7089592834f02e41aa807300ee069c4d389a317b2078c5df83251b6a2f6a0f1c07300ee2f6491b89a3134e14bc2ce88b7115e22d4459831925ce078c0fc829e834f01cc297859d116e22bc05c807717b22f5c5d5923702da069c5df8735207a4e7c5e641a780e602e40d38e1103c701dc5ed41a78a5e167445b88af116a3a4445990a100ee2f6495e8bd6825b) (q (ReplayFast.packedGroup 6 0x214441682d50dd601fc01b83d318ed057e07380770b2e01f4613887d005a00341a98cf3148628fc07a8ce10d960b4416982a505460704138915681eb09542de848f080e4fe48d280c1054a0a8ca42915508221a32079cb7719ae301c63a40c9818a0d1c6da80c500ee03245a98977068e53bc2cb8373034a08ca064cd7102f222cc83488b7018a0324912407f8fa619e44599069244a063c29d88b721be4fe407980f5098a0b540dd86eb00fd03261a380770b2e39e418c877f231e0dbc42a80e7068e069c61289cd139203248d38c1e8193063c0f093f901e603d406487bb098a476c170815e834f53bc07383ad089105e6062802d068e01dc2cb8e79068e307451594ef034903160628d71116622dc45790df02f200cc037918f1c3607843c6835320d248940738ba117e6361403b8177214200341b9837503da0b4416982a50546081c0d382050d6a179c39681c0840f1cac0e0c25504de0702102cce323a231da0d3d069244a039c850837503da0b4c0c7884301e6069c5248a4519022e540de41a788ee41a491280e7174236140f08761258a069c411948483db1a5c35e86f50dde49cc6408ce30682404c23b877b1f7105e606281790415069e0608149028a54d471881b71af505e61a394ef1ae222cc0f0800d00ee165c1b9823302f230ec0d393b503d2042c35a85650aea105c20a8513078a40fc8aa8c4e834f35c4459888720d2069c39686af17022d4c5bc826108ee101c334831106f2039c17684508383455418b41a7987653bc6b888b3110e41a43578b8116a62de423b84070cd2039c16882d3054a0a8c13c82770bce0bbc8ac417986321a5c35e81a70bd205e487382051705069e1a394ef0b760bbc8ed4179a14205e4671927319c105e64438477238e24bc1c183b90ec21d8c3b28a45210e0dba062c02d19b22ddc66b91d10a76063c2e28c75215a39c445940ad90fa05b427a838d1c0100b60568355001a06148ca93c90b02440c395871b0a8e13c401680c524d63d2c0d381e102f220fc45b81c114760e343c686890b76426c24b92c90c6a095416084390e01070601680c5015a00349358179107e22dc42e88af116a3a4445990a1034e078429c85470b02440c38d818509e20e340d7841b0632540403881c1092e0f84964850921621d5c1a1884910962144463836f0ec249cc040877c838302b40068185018a49ac1aa9195279213a460d417980ee00340c284df1eb633a445b849710ba309c3448179001a061426f8ce90a6e16042a384f1071a0d548ca91030e563d2ca8080710b760f9c6cc863517f633820d3c00d030a16042a384f1071a4f24881872b0e363d2c03b8bd9179a20fc24b88b7259218d45d582550d120b0415d84391b3a1c020bcca3b02ed0316016800d0b02135c05685471e960d54881818509e249ac38d872b279246541c680c503c205c40bc81c10a7220fc45b885d03da069c6658105092e4b2439a81990c6a2a0c8568ddd19be039c4c48071081e46b423841a7907e22dc45788b320d214e400684d70a8e3d2c0c2858122061cac9e4817903c213c41c68355232a1c6c24d943d18e61cd40cc8753215a30d431a80e7198a26246d68e0f081e069a0f6cc05183634cc61241c1801a4f246668f5b18fe14dc459819920d2221c856928501ce33844c4840f05a6069e16884710a4a03420bcc59306aa46543a28b350cce540448d863107520f1a0b8c3551461031603b8bd917ae2f3441f849b0c7e4b2445b40ad805a01be2cb807700dd00ce5c191d116cd00b60b885390066167445b88af116a3a4445990a1001a00b493580ad2a76053c57785470b023d2c7098185279213c457e838d0189053e96c8a3b161503164a185392a0230b40388b0b1b321ccc3b0927316021d4c3be869709424912056c1710a72167445b802d001a54ec58385470b02384c0c293c909e22bf40f680ac806700340168077034e2b2a016c0c502e200b4019814f231e00340bc89471476386a0bcc3531522301406b8689290900ce0628171005a01dc0a78597068e39e41a394ef107e22cc834922501ce00342c08032829f20fc45b88af0a7201dc07f87e7177d03fe03b89a9134a13a45d540c582e201dc0168539001a25dc5a18abf018a28ec0a740c5897601dc5a181e112e625dc41f88b710ba22d445990a10a7200349738b830ec249cc9f8869716f2114c0628b7508fa2d4c344927124061c02062d3c9079605fc5568e63082621aa019cd8506ea13a490794590dde1ac462e82ae805b00cc1728171107e22dc457800d005a03145838aef22d6539c57e40c5831e20fc45b90df10ba22d43fe8539001a1604062803706a62a44082820728d206ec0608071180a521412a8ddd0d16528c14740c5907e22cc834922501ce063c45b90df116a1ff429c800d279212d40b69469037603040388150806f301c639402d85ca00cc5f98171231e0c6441f88b320d248940c788b721be22d43fe877f0a72106c0629469037600b401b40c5868e4894073800d02da0e94a77829e80670b940b88bf3157e25c44ba8b7f107e22dc42e88b50ffa22cc20d800d09be03fc5b38735033254bc07392f516f200cc5ba93c9096a02740b681c102a100ce241952f0a7218fc2cc83b52246468439183df09aa05e401980c528d103fe5bf800d068e03fc1098b7481ff) (ReplayFast.packedGroup 6 0x1fe03f835325e20b7417687a680ff0d4c6da87830ede08cc16e807f0c56157c10490332b1a02c40e58a2f087a37749be94a680ff0d4c6da807e85ff384411942eda70a55642af82f304e21bec3778dd1228d0b9e12a8353062e05b494f8073030e0b9612a8353285a13bca218a8485b30c5c0b28310855f061465242ad8222045c8aa429fa3b223f214ac18f1012437c7834277805a33ba12fc76f063a0d9212dc1e10e661d8480d4229881e5282109c7a52821082e5848ce1111a33da103c10523163202102cbd51f8633c20f5c223064607aa0f6c25f0022150c2be81ec806700cc5a141ed874e03220f1c021002a090c123949101ba1a2415d41a7821600bc5704195886e334a0c8c0f10aad053e3998761029d05e64ac883e82e3201c48e8c18829f1c9419a89ee81ff008c00c8011003e03fa064d5391c6d02e60588bb481030c1c3898d48806f032405c86cf006e0d540068185232a06bc01692df2a7639040a781590e361cac39685bb01020664a9780e705a62a341388a9e810320fc45b88af116a3a444598539182e42843b08733250648e43be87530686184c32a884910962b6446188c70d52355c0404159830a46542a38c43062e0c4c1c380250149053e0f08c1521b631ba064c0b9006e00340168355030a46542a3837505424e14a89953b05e6440c27884d317a20c1c168868928120ae205cc037001a00b42cb8bf3012732aca9d876f06aa06148ca87c90a8e024c17492af0a52067c86586cb005e4f4c6a891ab1a7615a44868c9281271dbc0498089013e34ec2e783890bc20e2c017926b1312512203fc355030a46542a384d7270a0dd4a89953b05e6440c6c78a990f4e2f441838c211956244c519938b017100de016803700fe03240a78159005a003415093852a260c0c18082ff218a13dc15d82b90a8a30c20acc0c900fe00dc0168171029f4b7c0a740c986a600b42cb81711dba039c03f8037001a01dc96f8373046636140bc8071019202b40b681770d2e171445990a10a7605641a0819082f3165c0b88edd01ce01fc03b83730466361401692df0b8a22cc850853b006e00340bc90e302da05640bb8a910d2e06469398c1682f305e476e80e71b0a0dd416e853b001a06dc72380c102a21bd416982d104de0aac8aa817682f33b740738d8506ea0b7400680ad02da05dc3798295052e0b1412e835f05e616ea0bbc2dd05a60b44138826f05560ab48ac82f305e20d742f3872d07d905c603f802d0b2e01dc0afc2dd06ea0dcc36182a1270a08cc9da82f3005e134c653407f8b2e01dc03f807c829f2d448e88b6481ff0b74589407f86a601fa079c2dd0ede01bc6e08d3a819314ec0c787f90b8903160cc952e81730ae416082a90d1902b629d818f21c21712052c3051be213d203fc02d001a165c1ba87a700fe022e3958dba80ff0b740378cab00fe0aac15685e70e5a09740ca912c80ff01bc3b78dc11956135c9f089132776354403f82cd051e09744c4407f84de09fc8aa8029062e511480b406f805e042c1d64069981647446294037805a00dc03b8597032200341a382eb066642cc16e82eb23a60aac15682791b46456201bc4e7005b01dc01b8bd90a7200b45e7800d107e22d445b88af175601a45df873500de2d0c2a3818506aa0d64565807f0ce60294542407f818e124443e80ad1c9101be5df883f116e437c4578d4080d300dc07f83470b2e078c2cb8077249a08cc03b803717e62eac03b89a9134a069201bc00d006e01bc7a1806f0d9e01a400680370a8e0784016807702ee14e441f807f116622d445b9069110e42843fe88af0f1a54ec0628491018e3a3c8a680ad0ce61de43bd86770cf602e464089f713e61ccc93987530c261aa4471883d01162312062caef128e053a037c069006e0d540068547005a01bc06280c9107e22d4a9d80f30ffa078456d9423184a12448a680f58cf202b2079c83f116a54ec45b88af0ffa14e41aa800d030a151c0f080f30922031c8a680ad0ce619e408280b98e6a02e454240ad9d2221f49659045015903ce577825529321cd44d0871b033646242fc40c983c2165c6798c7f091e19e40cc859f2a7a22cc45a80e720d2221c43e944f1612031c747842d19c2101414040c580de01a40068037030a00b42cb8cd718ea14e441f8735033222dc85688af01ce54ec57f8c1d01e202e4a4c8cd1150a1cb436591c3082a1a3203fcc7521b63362034c0371c2200b40378069001a38448dc8229030a151ca80807f0a7220fc45b88af069a20fc45f87e5116642840388adb284630a42488867026501fe0d08355080620d400681850a8e540403891b9045246545218b0927ee12440638a0f184e22fc670807f0fca1af439681330bce039c9364069801a38448dc8229034206141aa91951456335c66c883f183a1d8445988b521423a44201883524e6451c34b807f0e5a179c15282bd05a201a4a03407f86aa068441a8185232a100c5aa831705da0b62037c171006f03148b180c9018a00b40068d71116a21f40798037170201bc4bb8b7f12e62d4c5b38539157e1cd40cc8353215a039c07a8b7907a61b2c5ba82d105a61664151871b038100de6b888b5005a032407988b320d20314912815f00ee165c03e88b721be22bc01b81051a82309201bc11d231e1dfc33c8353152227dc4f9836f10aa))) (q (ReplayFast.packedGroup 6 0x271c4e1818f0a821ccc1038105111a30343c192f10b5e082c11788af00d2039c08881170406534c403880f0e363a444928e9c80d3078460b8105111a30341de811d08d640dc0e1869101c2460c9348068845f202448f9225267e48e2105c733023a150c2be8c4700f606e424c8009123e40e491c928901421a5c19e4207a62201720afc1e1040a01742a1857d23a22d94509880928ba316c0af8c6d0f4a12ac2d8415f8afa150c5098809244a039c10291d103c2517462d88e90682017408e92cf188e40dc81884a511be314c070869702be0eda102d32900b907b602e87a3100a40a496f85430afa16c439f82dd023a4fb44c481eb8e5a2a4a0f3c07300b9059e0b381a483a701dc53441c1aa3a3ed47fa86e31fd906ae0d58fa31f561b4c7d641ab83561b7436b8fb083570db47d241a59b1a1b6c3708ff082cf1b643718fe882bf057c09081291d8d057e77a812f1d4502c62e98c55083102b603880ac814f00147f240a5860e029203ece41005901361f581d2800b0014026835329de02c2002c005009a059c03e815f034a0c8c102407d814e01f20afc167000a01341a9815f06f607aa0afc02d00fb0d4c026816700fa057a0d2d1630099059e026800506a608bca3c40a789ca0012026c00506a6029c02640f588f2407435088e70dc903260858b9a812f0a549b8407daa760012026c005010e0132037c34122c10136aa7806f009a4ca413b406f80de00141a994ef15be01f49948a39034902063b5903e80fb2b7c016406fa65201f4026808118f62f541a08735000a458451c8a3719da01cc0378071013a39ac30e406f86821cd412a800506a63774147863504c601bc378871b05c242a4a394081809a01f4994800506a6513c5be407d809a00b2037c25503820b641518832809b1dbc6e082dd000a0d4c150806f106501060208b1d16423b3459d4041937e146469f848d1a9d00ce0b686aa800b0d4c00280330082150c2be825500fa36cc0d98081186e03d466d86f9009902060d982550a86135c2c781ed0172409c64f8eb107de0184a5281ab22c901f612a8005006601043d281ed0172327c3d282550afa150c26b858f06a60dcc11685af00c201f47588c93294a09d40d580a11ca101f6277839d06120ccc8a783fb050a0fe2030c4d7062e4f24a458eb1014206aca524041800a00cc12a835323b60dcc6f294cd045a0102019c00506a6025c12a807d010200cc0d98061030e032407ac1b30afa150c12a8c37223e336c37c8d1e8193061c1a9837d044e06cc2a184d704aa163c05c9027193e06540b38da080c315f42a1825506a626844688a990026065491a83f11bb900ce1a98005012e095403e80810a86135c2c787a503da02e464f80c90066089c34a91d507de347ca52806122c900ce002809700fa03d42c7854306a6095404087a503da02e464f80c90f46135c0b3803303ce45ac5ec91d119ed079e6408105177e27d44fc8aef03c2223463b82ad206d059e12a83531a3e52940e2948a81eb1e940f6835304aa02046d0942d05ca17548338d1e8193135c12a8353061e26849e48167294a347a040c543045a0aba03ec35306ea00141a98883000a025c03987a3019200cc3d2807d0e36257c449906901022d2467b8bd9201a31fa040d1c9040d01f61a98005012e095403987a301921e0c0408033284e1d642d687a50b1e0c4403e942d0a360b8426d8ddd051e17340278635294a098ca7080f5169233cc1058bd881eb1bc41034081800a025c064858f06a609543d181e70f0616b46bf87a500e60c3c18b871b28ca0204038803302ea23dc0c78193177d03261a9827b0f4a0954116854b1c76329403f817b01922b0c01780292afe0a8c02a40c984aa0d4c542944328be50b205cc57d0a8602e400880c8812f001407a931104aa0d4c04b82ed0a8615f40f68d1f1926188c3138f1b051d0bb612a835305da377449688cd22ca1aaca4242ed84aa1edc93282d906c2082204bc2550a92025c0f680b909de0e7429140b98afa163c66d80b91c6d025e12a835305da377404b82a1270a262c54742ed86a61edc9c2898704110b9e83c8443056e0c7a046c08d2849076e828831d00520d8c17d8d6281eb0d4cacd800480ff02240ed407d84aa0d4c18b831122ce4594172898a800b0d4c002807d06ea415c3d3835308ad01f603f802d19de01f403f802d195a00141a98c7b160a28dc678954f0a9e2df41a0916100e603d46e48de90fde1c6c8509569067503d6038807b1bba193c664407d80fe00b4677800506a60dcc10f807f005a458c63d8b0519da2df439a92cf03260d04664916105ce01cc38d91490a8a404c8208cd511fe031c24980f4800b01fc0168005040a01f40f1802d147213a2058c25525e2379427486fd0de6374203ec02d18c20812002c00505fe4932002c07d22c601fc0168cef0f0601fc016800502da06140e58c7b00e6377439a87251ed900163c1807f04aa00141a9919529320c3c4d0871309b6007c013819b2312522c0e780b10e5a529470782710bce0a9415d82b914664e2a058c78304aa0d4ca4c807f1342066c8c4948b039e0c3c0b4801309b60dd401680730f6e1aac5478d3909a2383ca428a85058a31ec5828ced17aa332439a903d0b1a066424c863f11fa363444f843308760ecc447407f80fe4bc443c84090f4d) (q (ReplayFast.packedGroup 6 0x27844f188fd120e41a41d88203231a308c073816d0ede022c0bb83ed0e5a2622006c08700ee009401b8b3f06824e340b6883f116e22bc6e690df1b92404c0c9805d005a1cd44598843001a056c41888af1b9a18d486f8dc900e20d040c98735108601a42b3856901f244e2034c8af20261c6c1a090df0b0e017450984f70a8a0e345d780691a960b541a98e14810f01dc03e8ba9006f00dc02e402580c201f402e8025182201dc01b8ba8804b018404381e7004a01740168c22804b01740c2835906aa465439a80610cd6024c06d86cf01de14e401b883f132e26644c98bbd116622d445b91070ec205e474888af02b21a5c012871b175e1df494187530ce617ac32a831b0c6a18e44518701114e22ac47088d70d5219f4227946a81df2edc8e88c6881b7553c02e409386aa36d404940878e6a01741aa806109a2137c2998725001a278c611866b0f922edc0f081eb18d21dbc4f587a118ca18ac04388fd1126065c3a9948309c6310431a816d0211021e0cc858d20d2227c10183b301ce17d2030c07d00ba021c03084df01b603bc1aa827b02be0df439a854b00c2137c06d85010a66134402e87a30f4a07b46368c292abe065c3358c5311fa2ef456181992246316a0f6c7350a96018426f80db0a021c94299805d0ec207ac0f68753011e23f447f816d21423a4410289190efa2b0c5024205805e54a45dc91e1176507b61e4863f1d6e19ac61241eb83320dac12d415f8a9601741aa806109be036c280875d182e1ccc1bb87a5020a557c81e8c0b115e2b0c3fb8c0c81df01740778b51180a057c3988733182e1e8c402415f80c244d482388ff09be036c280805d22c240f419f9479020903be03084df01b61404392853300ba1cd40779013032e1d5c5b0833f28f103be077873500c2137c06d85010a66134447e88ff2142411c87a92730a0e0c9c89a8b3f0d2e2d6486b8dfb0316448c5ad40ef80c2137c06d850100ba03bc47f90470a0e0c9c89a8b5916ca15fca4440ef8e6a0184392853320261d5c5b2833f290d021e03e8c15010e309c06d81e700ba03bc5dd91d11b5631ba077c50100ba19ac6de90d716c6427c28b818b02ea03bc805902481df140429884d10fde1fc4891904718b24d3c5618c50810f01f460a805d0afa309c0af8b63010e03bc5dd94890a02084c7738c6f18d61d84487811918b1021e02e808715d630548e881ed18dd057e02e875d0cd631bc8e88bba81df017411380db1776137c030407d80fa390407780db09be018461340ef80ba0d1c070c37300b901f6720805d00fa308a06dd44100b9028eaa882190b5e3cea034c07b117a125c553405380ee0174987806900ee017410f8b5f15ce30441a0916b189a0384063805318d2308ca58881b06e21e8475e86911d91014e03b8c110ec2028c6118567182227844f1913927c2370402980a785562fe2029c18707462fbc38d83071bd201c402940a3a2d6313406383410e6a064c2a28a130ffe21fc48a80a302da4314278871b071a37a43be94eb00e23af4a108c56814741040ff871b0ab61dec5e990be80d301dc620805d043e2d7c03480a301b6029c9878c10814f0174573807b06a615040c98735259e4da41a08de918ca1fbc6bb8e831aea362489187892552315c1d98228814701a403b8c410146308c03b805d043e2d7c2a08ae713c2278c98493e31822064c39a92cf26d20d0463287ef195e0d4c62b912309f6048470a40a380d201dc02e821f16be2b9c620807b13c2278c611930927c63044967834118ca32bc1a98c571b360ed4077406980ee31340708c2300ee2b9c063805d043e2d7c620807b13c2278c98493e318224da41a08de90fea1c6c3f1835327aa39740738b2322ce233a030c1e700d2082c030808700b9018602e80610a02029c574869508e6028c55d8adb1b7a2bb43b093091dce2b643748cb080d3079c030805d010e01a456340a3810e0184a1c8aed04262ba434a84730a020f242a189d72b2e2b0c571406995b60184043806915da47447208ad880d301840438939126e150c2be87a30ede16c451d80a303d61a9a030c20500c201a42a1857d00ba28b46aa822d177a2ee4280876107920f940af8bb2840b0184110819d221e0172030c05d00c2140403485430afa089c59f8baf1c062ee410285af045e2ec433c8206845f45ac73f4207977204743488bb101c220742498ed2840b2ee42d890270d22456c98f406180d2018402e8dbd167e0d4c5d59143175236d49678bb880c301a40308205040e2ee2102c2a700b9029e113821280c301a40308b3f014e017408c8ee716a5018631f86cf00d204742be807b040a06e430e891f045e1ccc080923916da1a5c19f805d044e2ecc4cc89951752483c8ed8111022e0184a69422f977a082e113805c840b1b3c0e1d4110f061ea2053cb651e022d6a034c05d00d2029c3d192e4814f01a402e921700d2029c7208c28814f01a402e81c3068e272c4e781e1023a4b9413691db0f4a30944468c1f00c2538c1568455014e0a6c59140618a8615f42c7872d06120c1c4688d6b1bca3edc81c806083873904034c20500d2017411685010a7a15f46aa854303c2070c0cc91d1213e31b45418c5b15863a9c62941c3845a14041e4857d1aaa150c60b81050ec20f94606815f9586565a034c20500ba07840af8b51182e) (ReplayFast.packedGroup 6 0xa8c006425584aa003218ec68100190b06344800c85730b0400642618d0e0032109c2610019074615c800c819b033400640d381a600320dac31b036a03e40f9814b03a234b43b0857f0f5228345f381e11d3e0c7408241d1997e34b45c782131a562e3c2bf8d2d0b161ccc8b087a903a20cfc96385b0842714d40ba84d1093e12c468b8d010eea0ed45f38323020a32fc17591531a560d7c16187331b8a45820e8cb8f020a064c2688d2b1fb63bec3f787cb104e1e24484838d0766373431a83cd1a02152425883f8836b07cc193831b01f234b45f3800d1a561ea439981d1171e45840da8efa83a329bc2a5822104260742193c0f9064b34b40f0800d21b606d408243238b161cec0c990d920150c7e71b800c836b52cc65f40d781ae0032035c06b0019052e07c831b0f522c5c6958d2d029606d41158b8e836b052c0718b8f10ee2f9a0a5c73302964ddc9b680e3063e1c945f387ed1a1a3aac6808d1722c224ac1da81b508ea3e2a18fd41103e5052e112831f03e6150c2be81b311aa552c0a58be723a238d4a668104863f1ccc0d791611df60c767208cbe863703e46924313833a0d5c50581d700fe05ec07280fb965a00a206ac0d501f5029e0f0818f0a821ccc2c5834106d63a7c33f92ad108e32342aa87690ece23f40b7886d0eae1d6c2f6832a800b001405341db800a076a035c00500d50c36002912a860b0014abf42ff800a4e8a0c1c00503050bee0028f7481a3001406842ed800a360a172c00528190b7e00288ce857f001425942bd800a1fca15dc0050e9d0abe0028ca6842f001410b41dd800a0772156c00514650a9e0028d468543001419b429b800a2a7213bc00516d509d600284e884bf0014625425b800a28ba075c00501d508ce0028e32845f00149dc422d800a26c2114c0051319087e00291468427001444a420b800a0b7a103c00519cd081600286a683db001469d41e7800a534a0e3c0051a9105de0028f9882bf0014726415b800a240a0acc005125102de00280b6823f001418e40fb800a03ea084c00522a903ce002912081df001486740e1800a414206fc00511c9032e0029052818b00142f34029800a00a205fc00504bd02e60028efc81270a840064061800a14ac3ed8211017d01768ee93cd1629014e3d89028805f014c017805d08f612146a7405d9db6014e59780530906121c5944053965e2c9c24d8d42805f356427c84911a89009e9c2800c80475244006401d8576003200bc005048e4c6a002c00501f22892002c0f9000a29b402e8053005e17842f285cf002e1ab4a868a8d01ce009c4d680c51401005e07c8005005e1eac0498a61000a03e4030894f002e008c00e80dd046e3ae40638a568127001407c806100ba0074017838b047238746dc402795560172002c06100ba03e4002802f07160e248f6802709561a54a508119046101866d1805d803a03e4029802f0bba175c2e7868d00ba131c3288a5314ae29c4245863f0cf23f847f984ad0f61017607c800500ba47b43d8894f002e008c00e80dd0b9e17743468a57249629c202ec01d000a0e1c02e88d11b420c3405c800c80bb03e43d885cf003a17743468a5714e219e411c8f76803b00142c0926b01f200bc2c8838b09b20e2400e854314d63e6c0798dc7158611743d482310f2223ea00ec00524d603e44bf8581005e0e1c00b838b003a29b403080cb00ba111434484a3093a1ec44a7823901423ae4739811f0125032e03080f914da0014935897f087a2cac073809380ee3b744d6406181f200142c0926b005e0e1c0e388730f6208e4030405d800a00bc1c3838b0bba173c2c0809280a703e453a4027800a53ec017400581f200148e58a74800b017401780530196037c00280f914ad001602e895b005e005c2ee80270bca0e242e7857f12a6127c7cd868f000a03943d487c109da371a06fc05d01de032c02e85e10b9e1cbc2ee8a570d1a00143d189db1ff5032e20d80cb01be03e407040df8b9e1774346805d005e0e1c00b838b00463654a7084a5205a4bac6e882c7010e0a2c06f40e194ea2994529955f14e1032e02e802f1cee12ac6e88697019603843d28a7514ca29f452992731076141a070c0cb005e0174255841b0bc2173c39783870bba3f7c7f784211ff61a4c0028b36819700bc02e84ab1ba22cac20d83870b9e5384975944d0dda1bcc211405d805e0e2c07c810900ba29d45328a570e4a2a6c5298e1d01f229d4532872500ba295c2f085cf0e5e177434687b121ba29c202ec05d0836042407c85e10b9e1cbc3d88a7514ca01dc0658f7d246e08dc0708d968197042407c80cb0e4a29d2084ca6d01f3001400640f3805e014e255805281df00bc2f085e50712173c4c48a6a81c3052409d8b2a81b70f5c7444093a5fa1114250868e810f0af4006407d8f5a00e47ab406980723cda030c953005e3d047bb894f14e229b424d86df1ed23dc424e94a680bb00bc25080538d7a374201bc43d22ed00b615f800c804b1b24535400d80c200346338077006e2eea006c06100fa0034608802516be0d0439a916103ce00b4029805d06a60382029c05d0446014a016c07d00c20034608802516be0d0439a916103ce15044f1805d176e07848e88c69147631941a98783046600b48098dcd29ce1c6c31a8c411e7a526c13780f3184500b61a98c110326))))) (q (q (q (ReplayFast.packedGroup 6 0x28482d8093044e002465a84811971028615f83b902e205f46b7808d01b20474050801b0576078c16082890afe12dc13a809305be15dc22182e70b9a327c30582fd284e0c52173c289077205c40be8d6f011a036408e80a100c6078c15d82bf05be0b4c16084b70afe15dc22181df012609d415c80c1075e16ec2a18f1b2ada05b46388b731982284c3ff81fe85bf0df416f42bf82e2047415d81e306fa0b0406c8289096e0ac44aa82de857704740b881e306fa0364144820b2782037a06cc2c101b102361be82c1051215240b8811d096e193c04681e301b24064014428985820a2415d83d4851305c408e82c103c6083c10884b70ac60a242d6870305770b1c12a801c85130ee40b8817d1ade047416080d9251243cc14482c90de60dda144c1710226416c1dc817d1ade047416080d9251212dc2c787010512191c4e940d981b20e8a144c1710226416c16084b70e02192c323811d03c60df41dc817d1ade03940068255003a0b0c152828f018a0cfc38a870f1f1e079c0b682bb001206c414484811a364d4468c42bb877205c40be8d6f044d0a2668193511a09089e5b9807b1969076e2ea85c9099505f6113933682e305c408e806922e203e416082bb003a078c0ed857f081e0d7406c84b705ce152c5ae92c30d7a0c341b7817d05160a2495742bb896e04742bf83a483b71e9435e82311bf505c61dc817101f20e2c7208cc082e303e40b883b9079e330a0b8c3d3078e03c40f0811d0afe12dc3b0873323a205c438d872507a2076c16083e1090214f4541884f0a0a1a5c4448701080a0d7422180d9142a55e20edc71b09de3a34644834b05d63c8c15d831122ba076a0b8c3d323a20f1c078876103c2163408e857f096e0b040f183df07c2475411882bf07ca1a5c9398171123e248c82388af101a080c0c584ff0a0a48bc450833f080a110c1c6839f09c616ec6448c4919750f9616094c087bf1ccc0788481076a14f4541884f0a0a1a5c4448701080a18d4221838d07bd0f867a48cb487bf14f456e43d381f20b0419b8bca87a312dc0d883b104621a521e7c2c1066d0f1e1e383cd81f2321c7208cb8878f0ee41e383cb81f2346a1e3c1eb01f234621ddc09300390ee69858a4a817302e41a143b18f4a3c7a1d4c6270c5907e60fc9482802f017c00b41dd83ba0ea4750812f1dc50ea60949572824f049c79c8ee5024a39ba1d2c5b109da16da1d1c257057101a635e84ab00d211b42bb846f0a4e086c25586bd00d20e5c3d283a301262f2a1d1c6bd00d212ac1cb87a507461af403484ab072e1e9473b809319850e8e0f090db0126483c638438b9e1a2fa208bc21b046101a6152825502320b0c08586bd0956091c03483a30786191ca2386330aca14541d485b280d3024c08c83a504aa0b0c08581170d7a17341d880f91cee00e425586cf07721a541c580691ea63cac79283bb078e532414992eb1eaa2eb400083d71ea10f1e327828d21da39b47a8813107b22c321ddc28f05224a9c327916487170d5c754957705221bdc1c543b981f208c401d8379163e0d5c75481cb292a4a9a1d8c5cd01f20b046fd8f4f140608c41d6c72b14290ea607c884104610e9612382748747087c062864b0e01076e30481da872f11bc236851325e50e56057806700510e4e08f8366870701dc693432588ea3f6217dc077191509f603b8b14845f03cca87822e8447072c11c41dd9e723abc0908ee480bb088c0ee805c8447088c58a84930635088e248848f162d077611181dd1e9e1a9468641dd83ba18a458b42238636342c7a781dc836b1b3c0da41dd83ba34542438b1483bb126c2418b10836b38842418d0683571aec16841a584da0b3a0b3c0e7234d035613e8650806300c432b40b9848602e411182ed01aa360205cc0b90f51033e0d581670dbe069205cc2430976041c160838303ba0b7c25d82430032007c0678c5d017205442c081b483bb0124021815083b7180c38041b5813a41e20a5c18f11ed020e07c8b8e809f03e46968d2b009e020c5f38539197e4b647208104809f34b4537831b029606d41928be70f5232fc2be8a0d171e06cc3b08543023a34ac0ed81051426247c48a92730d2e013c38d877d0ce60cda027d4e31b42013c0bf80e5064d076e2be8543035207748a9872d15262a6485981151b42013c0bf82fa801b076c00642e785ce00320f1c1e300190c16182800c871728240064195832a003207fc0ff00190e2631e800c870f3fdc006438589a600321c1cfd500190df6774800c86f7547c00643799c1e00321bbce4f00190dd672f800c86e752640064209841200321b8ccdb00190abe157800c86df32a4006436d993a003202ac05500190da6554800c855b0ab400642a7854e00321b1ca6300190a6e14d800c86c32ac400641a7834e00321aec56d001909d613a800c86b721bc006435990f200321aace69001907ee0fd800c84bf097c006425b84b600321a9c9b900190d3e291800c869b1edc006403b8076003210fc21f00190d1e8d2800c868b4e04006434387a2003219ed39500190cee99e800c8673544c00643378abe003219ad4b500190cce921800c86571144006415f82be0032193d03500190c8e341800c856f0adc006425784ae0032158c2b100190ad615a800c81b3036400642b385660032152c2a500190aa6154800c8547) (q (ReplayFast.packedGroup 6 0x42dc65a421981f2126c5ee8481170a03e46818a4f043212ce67e84a3a25232d41a08f48843303e42a18695044e1ea410c84c913d1126e07c8d0309022e140f08cb5093633f42be854309461c6c72094e3190605b450987ff03fe030410444a381f212045c28d03196a126c67e85430afa293c2518d050116390464183410e6a284ca39880902da489454c80e713120c9a251c0f90945126e39280f908be3d22240c0f9084208d45c2849b0901128e8e88f48893703e4233842117ba340c07c85c5116641a40f08edd01ce063c0718b0d186a39042308c83064e4b5c3658d04890303e465a446781f233fa230c0f919f508e607c823888bb03e48b44459831e12149cd8c3488af05d40d343ef8a8615f41f7831e80171e7c0054455a8f6163ca2f86050afa03bc05a445181f21ea2021c03f00860ae2210c0f90841112638b87110629111607c851e88870a44162801c83b7024c0ed8362804b0f0c012419f86c604642ba8e0a80db067c03641d9833605ec0ec443b831e444a219c0f90f6110c643e8430884709c4165442180ee33fa0c4c3570311107e0f783648833074421e801c882b0f0c78b441384920c52208c08f03e510363b58ca2881303e406c879f01f2036407c92dd15f505de325817705f10fce35d870280af015c23043ef8b6205242da420585ba08121f6d4b103de1dbc2c984d7122615ec6e0866f03d6028c1d3841887170e2c68c43e7a7ba2fa202ecdf900b90f960c58991245d0dde01f80af06ed0f7e03b831a87ab1b847a043d387a63fd47f986d51f5d086e0ce91f704360b0c42043d39ff23ecc36886df1f690f462e885df0d1a05721e7c51524f50f1e175830e877700e403b8cbc81b7036c7438fc507b63f2a06dc0db1d0a0f747e340db87b2036a1dcc2f100510ec63c9846687470784782433b80ee2e32189c09927150be6079879c84fb0c6c58b8d1727ba2f9a002c1ef1b8200141b2424d88f60e8a07ac7610cf203d20f5c20b01d5069e0638a35269e0e3c440415d8486091c00e411585ba1dbc6e08093004e0bcc08a8989042605740d3833b059605c6137815e82bb009c17982dd022a262410983390ede03fc1b180f9046e08c42a58357066e082412d8dcf1ffe1aaa08ac0f905ba0abc3b783630462432c29485151b82282c0f6820904b6143a089caf115f62c640378acd03322c5406c952f01ce0be2086c73b1b4903660b88b1b00de0ee205dc2210a960c4a037cafb04fa01bc3ea80d916362c643da837d01764d94578833f2609036603787d504fa2c6457d87250f6a0df489a904711fe404c8a28af080df09f40378b1b02260df43da8afa80df0364578877f04fa04340ae8b1704fa0df40378c628227044c578914515f5044e13e857d15f6304c0378b17011a3252037c06f04fa150c1d3811316362bec3b794b11b820012089c27d0a8601bc367877f0ec21ea46e390271e11043613e811304420df40868afa822707aca08410d86321dfc58c85430afa135c2ca894b1426247c9398697068a31e4013809305e20bcc168821102260434072824d0212511205dc34126c901be13e894b09ae15f41d88b1b15f602eca6785af122601bc0f3800f022a3b5a1d8c27d161e0ec44648b10876309f4110827d0a8615f41be83b1123e284c58c43b18e762bec08c92390d2e382c2ba836282bb2c6c58c8afb01b2057457841eb844e1a520aec7b503d62b320acc6cf06fa09f411c8afb07622b3445988b5116e42848238e91115e437c3d891350faa057438d815902da0eec194415d962a15049d48e9d15e2057458d43bb9efa1dec7bb82b527c2514a0acc541231a06f419f8af102b2460215ec221057901fe3e4835700fe38ec0f6430386722bea037c27d16321cd418187d515f61ed4037837c860709f458c87350d9e164c38d8b0f0d2a15f42a1822106fa19e40c9834115f64104a58898503de07f46638303176a3b221dcd1d115990ec641f8b148747031c6af8d5702da21ec526430d861a356a1cfcd0701e22f7a1caccf908f633ea1c5c08d08f6343a1c2c66d0cc200721bec0f915810dde02f802880e70d9417e404180e62e2a017c473005e0fcc02043718df20ae217cc09303550aee01382f90575076e0ed80e086df4d3c2d1843086bb0ecc23740b18ade02c2002c24700090646240819083b717640ed434382064f02192c13b1cc10c46122839485d7092438980c485cf15f45f142df88f63b2a150c0810ed904ae0d482a0824311ec1c7812102560494528903a814312ac08c80a083bf077c8f942bf871e0c92090c8570242337215dc26d03b63764144c21f04260072113c5430afa023426186fb097a38d41b8417d8ee20e1205cc02701260bcc1c282d081431af41cb408d811a02e405080f91631028604680b9096e02840be82270762095457d82c10775089e9b2834101f205c20bec08d077203e458d80b984aa0d0a050c0f9011a0ee405080b928ae2b3458d91d102e32bc406cce4115f502e60468ac106c22dca050c08d077215fc6b78ac101724412046c3b902e205f46b7808d296e145c05090d716e5028625b808d0d2a0ee40b8817d1ade52dc28b81b123aa028403d822725a6036464890091985089e86b8cc081b306c40ba935125a60cfc86b827b04ea31c2050d0d7196902360468171077205f46b784b70576) (ReplayFast.packedGroup 6 0x32ac04980c2824303e453994e5026e048410c8be9012605f41b1412181f2048409a8be8824303e4051808d1a1e1ed485b806f01422e440638d190716050c25e803700f614fc0908e951a420e346d08543069d050e07c8b9103663b646908aa3151104de07c8a73026a2fa4049802705a20bc4072836904c2076a09ad4e50431028e07c80a3026a036410b82f6826b03e409a8c8f067a454c07380f90286067c0468d0f018e04740d587b528a22e4468c8137080e221c89f837a826b03e40a1819f011a343c063811d035604d41408d19080e0aec5f487b5172204dc443832701ce56941bdc45b006e0ecc2a484bd2ac63b0a133c0e7064d04de06387e110f604dc8b694192b4200dc0738071071a152425e826724dd0aee6ab9192850303e40cf8143014634bc63c91d117d1067e07c828116320aec6878d2b014634bc0cf8ad11a31067e09a819f067b03e405182f6857703e40a1813501460cf415d8d18867b03e41408b19014634ac697833d17d20784446433d81f234ac0518d2f02861ed41b18b910f521d7c81380371c823bca15dc7a910310a0607c80a31a56050c0d581351a5e0a046878863097234643508fa6850303e410b8be9014634ac0a181351a5e024c14086a11a322a5408585750aee483c1678367191e098c3a8428181f2085c0518d2b1a5e29cc140414381f206ac09a80a31a5e0e0c6938be905760cf43d7878b191e3d040a18fa8867b03e415d838317d2078469381ab026a028c697833d0762323c1b08d0f06f60e521d8c0f907062fa4693878b1a5d0e5607c8fa7095e130468c8a5d006d0dee07c837b0b161e042cf88b3116a0e5468c93b5095e101470f885a872b221c2298db12a210dee7ce81438286483a19ec0f903c23ce479f8dcb097612bc2608d0f1a3200dc29b859b11664b143c08f36857703e41c1823701461eac7a041ab81f204d405184730356349c19e8d0f06f62c642428497057634621bdc0f9014606ac09a8d27067a343c4318d1909060d84695433d81f211cc23b84910912346406c89d1006d0aee2078e55006d06ae07c80a30576343c04681aa857703e405182bb05ef08645f442bb81f2106c2398135216e01bc770847b205e3462144c0f9011a15fc3e0421981f2085610c8d2e835734ac3d480f908e615fc81385b1006e144c24c847f01b247d468c413581f21a5c09a86bd1a3206ac04683610706349c1f38b18835704d434b81ab01f2085c5f480a31a5e29cc10a82ba842f03e485b8382835703e468781350d7a346435b80930d2e29cc58c80c708f6140c5f4841f0ee20a24070413581f21a5c0518d2f1a5606ac687821716320edc47390a124721cec09a42178356028c049821685032fa414082bb954a323a140c0f906f6009c073810b02060bdc68c815f085211e419e88870ce6208210bc0f91a1e34ac3d486791f2a3ecca3d944b0cc21b34304860702163e0c7d08ef1047641f49a041ab81f2028c34b8d2f0356085c85b8be90433474409a421781f21a5c0d580a301262c6407c8d2b0f52409c01b84991f52095420c41ab81f2028c697838317d22a9409ace41191d028e07c8a7304b603e410b8d270ede024c1b2857706c62fa468780a3163204d407380f103560a0468c40a381f229cc051421781f2539469582171a1e1dbc1b18be901260d942bb8a731d2e0864139c0a31631086607c81e10ede124c06381f71a32546c43286cb191e14940cc906b08e1085e19b80f914e6009c65582f3055905a608a854b00fd028e049876f004e0d0c1b28169017e057c051421581260aea0fcc0f908fe11d468641c9818e355c1c7887b29d5038e07c80e2837f095414b40c384aa087c00e40a384ae0742005c0f9006e01dc005835915f632f466080a316e6030c65f92cf18e206a40d6c0f9259e558463840c381f22dcc6608e770f3e32e4a788c7113b213ea051c0f9006e0884051808d1cee1e7c65b8cb92822031c6758cba814703e465f80c3014632e2061c0f9006e18fc24c819d0a960884510853d0b2621dc4f48215279e15a42b98579076243343ce8e8d19761cc43a9808f120a05b443a8273102d002e07c800b160642dc785400b81f201dc01b8cbd24a2002c5e28c70801703e4660800b197e18fc510822516e634240d88543042d002e07c87ed1972162466082252186030c00581b11d1a2dcc638817503261cd41a081be824704640e481ad0d96048a0f6c2551341029682381f9083900de01b80f903da0f845ee848101f20f845ee81ed014a12d458640a581f232d407c81ed011a33e41f08bdd18f211842038395170a009c04993e11c82320c68180f903da128c67e8543014a284c43f8346806f00dc24d8218806f03e468083e117ba07b42c78d03196a07bc3da8093170a52c49f08d05231633f42a18337041200dc5da449b81f20f845ee81ed09031ed465a43e181f20f8407c81e10902436c682448181f207b424d854b196a119e08a84218ede01fa0f6c0f907c203e4233842117ba340c0cc93fd2a5e341465a80e7090203e43b78e2b0a2a14a42928a0b13021f240f6421981f2340c5c282190965128e07c84a2843303e424d8bdd090208641128b0d0b4e16b46818b85149e32d47208c83142621fc1f680f90f52023463c809319f238d42308395080e0d1a10cc0f909362f742408219096b))) (q (ReplayFast.packedGroup 6 0x1dbc3ea85431426022c404922501ce097c05a820888430da4210811501b1108608980d90a9610841b441598c6a18fc7688036822703641b484e11c82044c24d81590021138603783e1046e0da471d876f01fe082412d80dc87db150c2be83ec89b7152401b44d9a9b600da24dc02509350f7e16381d0871f017c022800c80d30614a804025809e01a40ea802500d20f7c0ea4069814205ac027811501c5007e034801e80a306c4008838f0e4a1ccc0284181902e385c0c08028871f09fc058839680a33ab4047838f02ea0aea00fc01f00a200721ddc2212a4903e607c83ba89ab03e477b427d81f209f2269c0f91d650cee07c833a899703e42c2439f81f20e7a181c0f9060501be07c806e81b303e406c415981f20562089c0f902250bee07c82fa844703e411144c981f22f92029c0f900a506d607c81b4898f03e465e407d81f201f225bc0f91a1512d607c88b0896703e45f544ab81f2157201cc0f90071073607c81cc894703e4767449b81f22c5a240c0f91d1911b607c8eba88c703e475a425181f20942230c0f91241116e07c8ae488af03e480a444981f21e6a21dc0f90f8110c607c8510885303e49cb442781f238aa211c0f91ce9107607c8610882f03e452c423781f208da20ac0f914dd104e07c8a5a881303e453d43e781f229da1f0c0f912950f5e07c89aa878b03e4534423581f208d2118c0f904610f0e07c897a876f03e464843b181f227fa1d2c0f913f50e6607c89fc872f03e4688439581f2341a1c5c0f917bd0e1e07c8c84870703e4686437b81f22bc21b4c0f915f50cf607c8acc866303e4689430d81f2345a17bc0f917110bd607c8be085e703e464342ef81f23452175c0f91a450b8607c8c88859703e468e42bb81f22e1a144c0f917190a0607c8b6884ff03e45c9427381f2288a131c0f9143d090e07c8c70843303e465b421781f22dca10ac0f91441084607c87aa83f703e43d741e981f229e20eac0f917cd074e07c8bc0835703e45e5419f81f22d120b5c0f91a5504e607c8d28819703e466140a181f232fa024c0f91915007e00f84ab00a2531a00fc0690d7a007c13f82ce803f02340288069010e1af4255824300920c3400f810b01b9014607c81390956014437b86ed019602842d08565181e4ed4118413982d6028409c80510dda12ac2b284690a4e1bdc06585a1202105ae04684ab00a21bdc376839701960c940e9413980a21bb4255856508d20f1437b80cb14220e5c0d9813f0272072c8b2413985160a3418b828d0516417418741179f920f647e740a181f212ac02886f70b62144c05081e90749014602892fa819716e42db851308c502c6246845680a30954028407385e60e4a028c19f01f21bbc255816b08d2159409c82b700a2045c05782b5011a032c10f81ab0b6604ec1928ba52a720cbc18b831500e60d5c11840738aee15d410880b100e506ae09c80510196087c28a841481971bbc255816b08d215dc73b8139056e014408b82b504c23a4c01b8c31052e17541a481d5019603e40d541d581f20bcc17781ab823200e406d416b81f204e415b8051022e3a4c61886730956023428983c3043e05ac2b485b302760c9410781fb046105ae7498297067e042c2938513015e030401b8e77095602342048fff11a2112421385a703aa00440d88d3d0355045e25581390dde11bc23686b3078a0f0c2ba8577082e014410f85250a4e0adc130831d022e057c14b82f506160bac0b5411781f2149c0468fff022e07ee2898527202104e6255808d03a600fc97d86ef027251345d281e31ab504e609c81450d65074e12a819e835703e40a78d10833f01a40e8417d85e60d7a0a1c0f903a5026e04d8036826f0ff401b41358ba2090c2f1872f0825048607c8cb8821b3dc47b483d71ebd027e04f80368147475401b409783c24ae410184ff0a1644642cd4035806a0a2203fd371012e201c1ec904712dd017607c8d6f006b475400540258016089408384bf1bfd004607c8cc101f200440128be8802303e401a80111c82323c0908d2b14e6048c85b8bff023249bc6978b191a1e145c39d80c701260d8c211832727c21ea40708697066e3a5c91c94f31b9e247401b84311a41009607c80350022028c7208c8f024234ac0f0805d1a5e0dac33f8aa51d3e21ec34b86db0db21b546b6807f1a1e009424f8f4f29723f3203fd2cb0182024c1a2827f03a1017607c8e41191e06640f0803500220484539876f07321b2c4328b1901261454292834527c20d941688a6b066e09bc08f80e7022a01fc02a8455040638145c88387101200dc19f90df087500d607c80110146390464781211a560e0c6938be9033200d469786cb10ca1494086847300b9043636582672a7900d655286db0f15004607c80351a5e29cc0088272806b03e40088b19042e2fa468c8e41191e048401a8d2a802303e468c8e41191e04846958a730126009c00882e105a2108c165826304de04345f481ef296230e4366410d81f2066419889011a5e343c0fd80be802303e40908d2b004e047468c8e41191e29cc008810d17d206641d189012526343c12d8d2e821b03e453982f101c9004607c80931a32323c007801104ae046c0e8801d29620d8c0fd80c10ce634bc3af810d1a1d048607c812107062fa409a92dd042904d607c812114e61eac71580c38e7e) (q (ReplayFast.packedGroup 6 0xfdc944819b09ba0a3415182a5039e072c312805f01c7192c1e382d880bf050402192891aba017c9c580e3238208846fb40e38282133408c844481bb06bc255806f0e9a1fac1e640db8a9a00da05ac21304c2007200dc00d03a20234287801d04c2078c005801b0df21bb40d982cd0506189c953804700ad006e006801b06ae0744046850f003a09840f1800b052e0a4401f807384e2015e06280e100e5006e00681d1003a078c046826103b608c4218936b0b8200dc40080c8801b006c05a805727ea003416e8056801b007413081d1019a034c1a1800c80af074400e801b00ae2e7c71f84310b820f740e8801d0036015c5cf8e3f0862170400f801104c20b0405a800b01ba04ec0a280db01f60854062840d0072039206ec5b701c60b9c1c582bf05e9036e08b81d080af00440e8805701ba036c08bc1452999036e01b8011003a006c16080e310e2036c35e810b0349037600e801b058202d472580dd01c621c426482f51a6e0e2a06ec1d10036051432794f880af074400d80b5023a037401b81170276051432780570e0a1aec07c40578c9e3a2c7e88ef91f0e015c7e741179be60274327829305921c1206ec01101ba03e400e81d1079230c400d80b5022e047c376810c823f1c14166828501c9045e00e81d1079230c405a814501c903ee1d493c281cb045c74540dd803a006c13082c1016a002c0e886bb187e3d7420680db01c604ec59982cf0752031206dc4c905ea0e2c6f7847d080e22d443e8346816b07440a3801d0036130461886f9006e0524064401b801600740e8801b016a10f40a48147097e4fec1f7803722fe032205ac1d101ae009400581d1003a4fec05a8145005d02d600e800b27f6006c01281d1003a06cc2e083fd006e04741be82d5106241bc008863f1d3600c47c4401b8016074400e80d7019a4fec1e8801b13ba04ec149829704de057c80c83570469006e00e800b03a2035c346860727f602d40a3801b095200dc064c9b31ce5006e0e880d7001600749fd868d0c0e51ec00d80b5028e04f43668eeb1e823dec7398f71047e3d7a05ac025005f3d047b486e31ee1006e00e800b03a2035c9fd80250036070436580c88037074406b83d101a627a400e800b0d1a4fec06680250182051c14b833f005e1b2c00880e30716006c264402f88e6181430390ef2052131c1e880250022038c0e98735269643fc392803703e6523408495a680170e1400582d080374fe417a400b8016174c2ef85db003a087c01282ad003602d4331838503a20ffc09e813b020e00bc3ce8799079e0044219803710be038c1c5955f17c500be2e985df03a2002c083810b027604f400e85db043e0094156802f01f60322017c5df0bb600742e982ad043e172c21980250d2a004439780e307162f8c17a872508f23d9a00dc00b070a177c0e8801b291a057a00dc01d0cc600bc00d80130bbe047c1b240c9836a3da2017c01d03a2177c18e800b004a10841c2802f08820374072803905a204f409d810b019215f42e080db08a203ee9bb947c81cb004c00d81a301ca01dc263402f803a074418e800b08420e14168813d0276042c0838039004a10ec01780c983f606d47e740b5803a02d426e81630192107484040dd87fe0b42064c5df0bb600742e981d1016a1104064821f0016009400d80470cc605941c9816108420e142e5845102fe1cbc2c182d901ba0396083822501f5037601c82cd05a23f4c141851c8193177c05a81d1003a198c0b184dd02da002c33283850bb6174c2e580c10ce6164c2bd8435043e009406482d1237e0ffc09e813b020e2134008817f006e038c1c5836f17c5032627585c0816b002c1c281d1008e177c0648171059d00be06b81d08017074400e8663005e049405a85c1070a10840e6800b174a0c742ef845103e2037407286172852062205ac5430169062600e81d1084200bc09281cd0bb62e94331841f05fa06220f8c01d03a210840178125039a176c5d28663083e0bf4023804b031323440c4400b974a176c331841f05fa0c742ef82d1001639842a48455071107360e881250a1e2e9400e831d0ba600bc1c285cb059a0b4405783ff1cc2502408d831111a2538401b81cd03e246fc00894b90e624b0414b833f036244a4aae82ba83e300dc00e831d0ba6013c008845126e90736468862b046106260e88125174a176c00e8421065e50b418a8047031102d62c7857d01690496191801c805f0074191801d063a10cc0e88ba5003a0c7403784210cc619941c2823903e200bc77f8fa91ed2049411b8e99083e073411189a08473074421084e1174a007418e85df0cc60e1432985cb1cc25024172804f0472107c11b8f5f1e523ccc6c9823a847303e44d08f9f1fa60d5c14186d904723dc2270c385059910861c281d1003a53340d283ff864651321f0cf631eca1b5479c43d59ed20f547bb4313803a02cc18943dda6ba00da1dec64f006d036e06d813686fb3ea473e83dd1f5d0dee079844886d31c940f942ef87fe00da0dac1b5096e11e4177433d8676067a06cc2b90c0a03620eec15303ba01ba0a6c14d167201ba181c0830cf20aea12fc4c1006d052e0ba814a81f72e8c07d411387b600da06cc2b928fe0742045c3bd006d01be0378e4106d101be08980d900220dec210837d068201bc39a833d07c2163c1b4830322c2) (ReplayFast.packedGroup 6 0x1b40a6811b043a06ac128824327fa032c1ab803b00aa095414b82a5058a0ae41b885fd06f501a62a3806884a3026419a406d815e131c00885390132030406b806d019601dc0c581ab02da4ff412195010a8e05ac06d406d813202bc03580c101ae034c0668251043201b428a8529202101b626380110a72167445a85930b0e085414186bb05a61e743af80a504d6151c147857100d90a3e014819b05d10a0e263804708924fe4365812084a3131c008853902da062a0eace110485062e03b8e470355025e06b806e80d701ac08381ab021604840738011015e131c04c883f2a5e22cc2858199110e5444121821901ae01bc2398251012e1a5c0ea842880d702bc26381070356042c09080e7042a04ec008883f2a5e22cc0c5850b0332221ca88824304320d2c2018835055a01aa0f6ce11019507660ec81ec84fb022c9af40af84160864057847302ca08f411f80470242101c1da80110a7a18fc33c955f1cca0e34135857d186502be02f854b013208540378155015e034c0818e170051082e02f8245185505ae135821909022a6a0b4c0d7088d04b6216842b0be60e04a01411781ce0532082c20b005204b495d40a1823247ca041c0371c5a083a023c0470141013e0898116808f05a4023915303de408c0274047809e04140b48c99008e020c20a843302d60fb48e481f282d305a418d804f004a0282133c08b08d5075621990ee82d3126c0ea8267020a066402781e101421dbc0b48c3504060c3407386cb10ca1494238857701260d920b4c04f04ce0414050876f101222bc86f815f02d2020a137c1e31865099e02787450142099c432830c84cf013c05095030d2e07540b5849b04ce020c0c7874d04de0e0c203847b03c20b8a137c4db0936099c2bf811f02ae16ca133c04f0fb2028208ec11d18f9097e08e85f0846f04742674231823a08da0abc11d046101be0ab806e82a7054c037415582aa01ba0ebc1d700dd097612f806e813b0274037409b813601ba06bc0d700dd094625d806e848b12e40374241895e01ba11fc4ad00dd05260a4806e827704ec037423d898601ba0a3c14700dd0246048806e8217042c0374107820e01ba112c22500dd0216042806e8207040c03740cd819a01ba069c0d300dd05160a2806e843b087403740fd81fa01ba09fc13f00dd011e3da8046834f12340d3422f85ba08ba05fc2dd017d043e29a810e801b01dc006423987920eba115c3c9075500de200803684470fe401b420f87f600da106c49d006d07c6253803683c70e7401b41d7895200da04ec09d006d073e3248036839b191401b41c3874200da0d2c64d006d060e1fa803682a30fdc01b4095812a00da096c3c1006d044e1df803681ab14d409640d1803e0352035c15d00d5021e12280d080cf024c1b3405382263a62006ce41001a0544012804f00ce021c34b86bd00a6060c0d2847714ba167c01b88b30a8a221c90583b31115060e0068025009e0d8403340879c8205440068025010e014c033804f06c2069423b932103c2101c23b82671b4d04464439069040630bc0cc8386810f019c085832680cf165c11b806f001a0544012804f1c82070c34b811100a61214078859f2a7a22cc0cc8d57070e0b040498345010e0b440338df6822301bc0e1869705ba024c16880e702223b74008952f0316066414087c90305070e027859727ba014c35e82111ef5014e1e591d105e500962cb80c3004a014c34b86cb04f9030e16e859701850546006859707ae07540a880c38186109a0a8c4b30b2e3904008821102f21a5c1eb8093004e0ce41a282af05a20bc411b81510a8e061419493c7062100360068010834b0e5c8e88386801b165c72081a507ae20fc45b88af116a3a4445990a10a721b3c00684b302f23a7434b83390e360abc8818150834b1b3c2cb81a5001b10cc2138515040a09743b782dd0126096c19c80ff04120034a9c41a58b2e20fc45b88af116a3a4445990a10a721b3c72081fb034a0e641d883a5076e1a740bc88290d2e1a640499003055e08dc79941a58b2e39042118189030a069438d829b0b3208dc0e0ce0d006d06960c28372831314e496c840907ce09fc0bdc5970b8a22dc86f88af1166210c76e81992b2212ac0b9806f01d208f20b8d23702da09020a0c01102820da2028c0110c7e01420b2c037097e01ba0b1c4bd006d058617d81d281330264037415f802204f4809861f03790546037801103a613240cf85c5275256443f588b50e3609440b6803710fa13bc2a28463071613d424888d2828315f4721413d835e004495281b0824b070c0f9411f896200da08dc15100dd045e2c987430a55037e10680de82273f9c1ed8fd881bf083c06f40fb87fa044a072c69706b9038e0c2845a816f4ff4008407d894a00da02fc22b00dd011eace94b1058e014a005c2a50015010e0238a5f051e4984161831104e202dc005801d09ba05942fe835f018a010c192813b096a10d43b5947705b1010e52f828f24c20b0c138800b008e0c440b2835f1ad60bb4021835f08d9010e52f801d0bfa0314023828f0622137405b82c9015e046c2c88fff058210d46fd876b00f9005e0ae804302820a3414583f7050a4a2415c801d06ee0a9404982c7002e0bb40bd819b03ae39142a5844d00be112403e405f8c8e038a00bc28b05720a7402180170282)))) (q (q (ReplayFast.packedGroup 6 0x1b2c090869700d200440b282451c0e0862027c06902461b3c03585430afa013c0d982450292095418f404f80d2048c112806b0a8615f410a85af010e013c0a580cf14520504079815901de1e720acc1cf019d052e3678dcf0d1a050612a800a809f150c2be84d703c6327c46890bf01fa1cac06b83550d0a046c06294d1038a013a05bc67302d1021e0268069024608940d580110b5e135403585430afa08540a08219193e021c0a5867304aa035c15c4087809a063c10a80b710121ffc91281ff01ce030416882d306aa03cc04340b7809a150486f8a13016e06ea0a5c63f0a8615f42a0816d29c613c438d838d029622bc42e87550ea606dc28483e2829724543be80d706aa1d7c17c4141809a18fc367854104e6098c20d86790916095418f80c1028a0024a66807504861cd41a08a1321461ffc43f82d503fe10b4418840b0989048e367806b0a8615f4034804d0022150434a847302ca091411f863f0432048433c8407076a39941c688d1217e0c2c454872b063e002c0a381c680d701a4091822500d6011c046801f0f3e08f410c81211ed216e423a84da80d701a40918225009a06bc0d8801100d600d410c955f09b616cc39281410ac20d041214141809a06bc0d8806b00d2048c1128011006a0864aaf867909b616cc2b082432026050447f85511b51048e02681af036200440d587250245050639284d10e6a404c6f4892711fa01c4143838d0f120ecc1074123809a117c0a580b7848601c419a406b80d200440b282452abe0862034c011009a06bc034806b036244d444e87cb254a415c121406b80d200442c7804d0afa150c035879f008e02dc09192cf035a06a41214123871a135c0918121042a01340f181c30432568443f8a13048606a43a2808105fe044c29540b7802201a402685430afa234485f8a8102da0c2438d85a52442090a035c5430afa08540348123045a06cc5148dcf26f2327c396825f03863682034c04d035e06ac0ab8095282201340d781570356025434a80110f3e011c0358069259e090a04ac04d035e06c4240932a80d71e7c023804d035e055c0d580110afa1a5403481b90e9a20240908167244901a6026807d023e048484a8218809b085c02684c7012a011c00f812100d2032c3cf8011042a01aca7886bb10ee090c20681ab0322058c1f98705039a087a04ac217009a131c035816b0432025433c80b7024205040fb81aa828309641dd40b7842e0134263816b043201a406580950cf2004405b86cf00d605640ea82430302031c0a087cd0246201c0d584d503320764101808b1739075610b804d098e01a4065801102b205ac10c951b0e8a085c0d080b7009a131c00882150a9615c42b583b30116389c62a82a104d5025610b804d098e05ac10c80690196004410a8095024201f40ac955f04d607540ec82430342423415094d083b319e410b804d098e004429e80b70d9e01ac39a80c702821f348dd41d5812a04840c0c0690d96032a04ac21700d602540d5816b043219e40fb4095842e0134263816b00d2032c10a854b033a08840c089e923e202520c0c2170d9e01ac091825e82d7085c02684c702d6047c24f812103aa06ac02ec22100b905ae10b804d098e01a406580110afe1b3c1dd81ab02d614f431f81d50242103c0c082430e6a066426a81410ea60a7c92f41d5842e01a4065801100d606440ea416b842e0134263857f077606ac0c0824300d601a4065816b024203c424383a3100e202c82387e3042e0134263857f0022152c03581d9290609bc13541d982da07f4099807106ae07620c0c21700d207b20b5c04d098e022c3658a6a812b003c04a8180816f085c02684c700d6124c23d8047003e0482034c069009a131c10b8215017501a6034824323a206aa034c011009a131c034808d003e1d8410c812102d609ac26880b7042e01ac0d584d505bd029613585330e66162c24080a5237505ae10b804d098e0854035824d057a06aa034c0690c6a0cca034c217009a131c0b582210356135410e821700d20614108421d842e0134263826b0a66011c3bf854b00d61144240888d0f0e048433c8dc704310846023877f042e0134263854b00d615f46198a9908a222342d88121093e0fc20b5c217009a131c023854b23722094135816d1b7d02de10b804d098e085413b404d842e05ac0268077066a06ac06580b70485013603b806b0356013412182110332004409080f12a5d01360358597046205ac008806906960134135421180d606ac0c58597046205ac121819900220844a97857501ce11c42898527246108462cb81ab00d6062c118816b0f3a1454294923083171a5c36593dd024105ae03b816b1c22062a0b5c18b06a205aa0b8c4d5265905ae008859700d608c40c580cb237209ac80788b7115e22d474888b3214214e40d0809f092e0844392898302e23a747be816b0d2e011c82e83748317090c2cb80770356066426a806b046200449fe883f2a5e032c45a80e701e21ff409086cb072210cc9618219229a05b40c5854706ae0954652418b8b2e01ac03b81ab03320044a9780f10242039c9fe80cb0d960e4421992c302d6027a0a6c08b03ae11ba08bc23f048a0484464821881fb03f40818108815f0894083814c80db085c2638077031606ac11a80c1022e3b72035c099015e131c10a806b0022) (q (ReplayFast.packedGroup 6 0x32c16b40dd9e720ad4158805b048e002c04982c70586081c7b280cb00da3cb47a9861b008e112c0bb83190071016e7728f3901420ac415a8f271ec6093c4088813211620bc06e8f2d00b651b41328f61051a3d1c1908f5281bb0a1406e82d681d31c64037409180de0274048826881bb1b8427e40cf805e1c1c02340cb87c22ad479f86e11ee502be05985be815b3ddc3bd8f7c814b390402240a1824e055204bc261045d01b60678701008d01ae04581d7041d013e08f84d8809b136c08f85b2808b0114263804d035e01dc0d5823509aa3b74073804f00da01ac023827d0242116404b406b80da013c02284c7009a01dc0d58edd01ce06bc11a86cf01423da403580f10242022c237818b03f50286036804f008a131c026807703563b74073848f09060864090840f04cd01ae036806a812f02740aa406d809e011402684c700ee06bc11a806d0d9e125404ac4331ed101b6026806d02e605bc0278045098e01dc0d58edd035e08d41398263012a125c91e90891e710256026806d009e0114263807703563b7407381af046a054c06b821909123ce416d8831105a41bc83a93411e6220546e18f6304a63c9a027c045009a131c03b81ab009e02540368097008e090406e8010812f1b3c026816d008a131c03b81ab04e6098c0d78097066a00440bd8242812f06bc03b8235028e10cc194406d808a131c03b81ab009a14ec0d780ad00d90256027804d008a131c03b81ab0b8a22dc087826b012a1b3c11b85810372004204ac04d008a131c03b81ab1dba03b4074826304e6063c02785c5116e437c80584c5106203c4090807b008e128410c82d70319013e02284c7009a01dc0d58edd009e011c12e81f101e20482027c473008a131c026807703563b7407385c5116a21f429d8263009e01ac087818b01e203b40748121011608342388219080a05c4063816f02e604b2035c011008a01342638077035609cc13181af02f602bc121404f8196013c2398045098e013403b81ab1dba039c0c785c5117223ac45a887d116642844439069116e14ec2c3827304c6254408780ed01d20484045820d043205c4063816f02e61efc09688f90ab210142a9925d08e219e443686970f9a1b9439987370bda1ca2027c045009a131c03b81ab231e02bc07c4045812a0294090804f00d61b3c26d80a101de011402681af012e055c057c09d06690296022833300d6013c06580a10022029447e90a123c1029631a804f01960044399804d0a8201ac367875308a206cc24040a1812a013c065801100d6059408f807d043214b409040818666054419a4045812a01ac0088081009a090c022847302ca047c03e8219024218746e484070fe21fd443e87e3018e506436f842c808b090c04a84db00d6013c008808101960854026861d1b9218d43f780a1214201148f08120808b022c08c8223006e011476b40a184860044040804d1b921fbc02780cb035600e482c409580d60044040804d0c7e025430e8242812b0254050804f019601ac008804d0d9e11440d9918b04d5028603580110c7e013c0658245047e086407a8120812b01ac008804f0196085402681af0202048404a849f043202c4135857d0a86095419a8333001640e4514811d0452019204ac04d0022013c065806b020204840d780970356055c34a8094812f339405081190a4a4d5a043c045045502060528087035608940404087809e032c008804d00e2098c05383350485020603880a5012e0864026808104d605d40358011042a021c05781070486034c0668ba3068224fc08240ef88a216e204bc245012d0296040826b00e2013c065858b009a01ec26d801109a2013419a824303260d0495288270fde1f2c1c6878912120ecc6e6863505dd020603586cf009e0134040821901de091405240ef80f6047c052c4510365021e11281071bf9020603586cf009e032c02688c908a204840d9811700f601f2035c04d008e023400f8219024201ac040857d0a86021c0088227014a01c403d83bd066a04dc121838d142621fcad040a5810e0204023804f0196089c035801f0242023410c824d0356031c00885430afa11ec3b0804d001240e4052838d2b4221ec43f888512ae284c3f28697048604cc07390190655029604085430afa011c00f8121011a0864035847b010e089c0049039049a06ac0088215009a42fc54088a90e361cac3968de90016090c06287470255021e008804d008e02040d981630a7e01ac03d81af0862007c090808d043211ec0638e95071a23440b680870fc21fbc3fd8133037a453407381df0485021e04085430afa013403580470366058c03d853f011a086400f8121018e3a541c690bf0e36221c61789d501ce1a5c6f4920f04850206040804680d7011c0358081809a09ac0468219009e032c3b08011014a472431a80ee80d7011c02780cb047a085434a82250356135486d8275048501a62a088af21be4a0c30f918c809f01a4035804f008e1e7c11e81b2809f1b3c0358011009a013c34b86c70d960484040808703c626d42d480ef8666090a043c081042a01ac02785430afa42fc64f872b13110206027806b010e06cc3c98791042a1b2c09086c10d2e1b3c0348011009a0864703867908f203bc34689890e56553404094e304860c041a08fb881df150c2be8a290386027409b4087809e) (ReplayFast.packedGroup 6 0x47241e6401582163e6a002c005002a000411293af008900560838005808a000400c84db000a0054019839b0afa0094367858f006900ce0128049002a000400c84db000a1b3c052858f018e0114019857d006900ce33c800105c20bac1b1873b0ec215d46d280510661005600a800500660aec052838723920042019c045004a00cc0ba83630ebe19e444d80108067031c00c8005002a009436780a500020a04019827f0e7601141b183030ebe15d46d282f700a301f45fe4033802a0d6410b402d8002150c2be803304d100660228005004a1b3c000858f03de00642a1857d005900d60f7802d976a0cda00cc005002a00941ac8050800b00d400080150b1e015c0d884d70a860e9c016871b29c605fc02281ef000a0b740f580eb0aea006415585270a520c14030402d802a015c0d880250d9e015402280010a860e9c002876f08a245dc049834f004e10dc21c83070059015e00884df0e4a015402282dd03de34d41b18093004e1dc407082f1065e0a9c1a9405580aa0954022809308310156012805709321b3c02a8fee80af00042bf804f004a1b3c02ac45100930d640224035800215fc0268015004a029401a849f00aa0bdc02482f280ab009402a80a5002a00042bf804d09321b3c000801108a20494211863f282216d4392903d0a2e104447e8175112e09fa02acc13008901269678010802b000402e819d000208848f8801501760002012c025008d00ce6e7860f003a02bc15c4025808a024c05a8001011a00840ed80448043008400ac0150b7e008a006c5b30006126426d4001801a137c00880a5000200941e283eb0269000602a800d00221c9429980010066036c2688161009216340f0900f246e374c45988b5116e01140b6838d115e015c118809b022a01ac1f28423076e0bcc44f876108a605e202bc00d002248dc0b6803303820002012c00d00221c9401980010e6a009404f8357038205b412a8dea804b004439a800d0e4a14cc00084df00ae403c45b88af0049015e02a84c903c2436c022811502710156000803301b6050c0ce80450f92282c119403380ae003400887250002137c12a8357008a015419b8033011d015e00680110002137c31a863f008e18ac12a835700160a5c02c827b0112011404980b500ad00963a986350049015639887330e6a109c72083b6804b0d5c12a862b06f20a5c03181cb01321aac118801d01be086a000c055001a0a2419d8235004a024413f84330002011410293ed05ee024c10981d10832030415d83031af1024602a800d051214bc19e92d900ef01147208280804b0094008405b866e0112012c055067a0a2402280c31c820624140400d80aa00941448041001a085a012c0250596016c264854701c601248e8813908ce131a02dc547078a067450584c70f9208ca012c04500ee00340f986cf004a3904265405580aa171445a9047002206bc89a8045001a06c202ac1af078a016c26485950022131c049845708ba07bc9f080550a2e068c17d8337054e47241658dcf03b62ed202dc4c70126016c048803f078a390402491d102721dbc12d80bf01fe16fc04240918412131a02dc1af040208d41e2833504aa002c02d84d3008a024c19b8cab04b605f404b80c50866109c9fd86070a2a149406482ee80b70cd40248255031e06bc9b88809115e437c4228011037a128c39a909280a702341ca403d88a2014a017c3d30dfe011a015c25503a2024c02240078216054a000c001000e011c0018f4106b60ef402d8f29005e3ddc160802b01223d7c2fd803d0531024613480d30121016e7a080030516095c739813107b201bc7af80d704d100be339815d0002001c02383bd0c8e0d6c7a080030496007415c802f1ebe08ec409882f0d8900be0598003009608e4134869501ae04c409484971ce63bac1c784c68003001c000804705821c1a000c007008e000c7a080cf04c200ac000806f0122043404e400180063d040158047019e09843828f71056e034c794802f0002027479782c9014100be134810c805704c4094812f1ce63c44775400787aa00bc02d86cf0056512c9fd8665000d00ae017800308363d0436d8f7b0c4200ac0558f290d363d7c21f8183012902ae14582b70129001e1bf8011000e1b3c00181b528f611a4015808a812b0794037405b8bfa17fc056402b8022001c3678003093212542459433096e17f430080b71eed001e00186950b6e16e42b2857f0a26136c31f847f09163dc41ca839b08d21c943108f7d0bfe0342001c255000e0744793805b1eb208ec40890750006011c79880951ec200ac008863f0d36106ca2690731dc9025612a8007003a18d400180470ce63c9c02d8f590476204483a8f311baa375c80185c31cce197c32e80ab1ca61b92001c2551e4e016c7ac85fb000e3cc43678f39003a3da437780031ec9016e12a800700b6007421f81d080b7001c12a801d00b6180412a8007012a0744025826907790256003825503a2170434a809480b7001c12a8f271ec23ce400e81d10c0e10fc025826910d23da47b286ef289500ae7b08e6f01f63d62003c02b000e077407482c700b5001e0158f271d5e3ce40ee80e907be0b0c7a994631eca3cb440888130c36422c417800705ae3d1c36c952080b70acc145806c80573ce415a8f6305623c9c06e802b210a204c417805b058e))) (q (q (ReplayFast.packedGroup 6 0x360048007000a055c12a827f002200040238499001a01dc0f0800103223a7c33f82f70ab2011443d849f01260d1c15d4009800e06bc0048015016206c40038005035e055c004801501621234001807b0036005c02380250022008c967803d09a900960f08023800e00140d78157000215f42a18009002a02c4246800300f6006c00b8047083600440dc87ff04aa45340b68a9911a20c7c0258268802f000400f80170661006e20d8007000a00042278a0f04be2f8c00bc227282100560008009002e058c023801109b6001c00a9095007e1cd41a08407000e42540638005000245849808be305ce284c43f40158002001c00281af02ae002400c801505e9005e0008007000a06bc0ab8019018e000c00b847b03c20bd200cc01f00fa011c2498002802b00040038009018e106c00281af02ae078400b816300fa00940d78014802f00440d780010d2a410c0d84009800e00140d781570002002426d80a30716005c00c839500fa022c2d98d9101dd00660038005035e055c004800101460e2c00b8047031e07842438c350006202445790df02be02041c34017831e078400080a3003e058c0298695000630d406a839a801300440038005000200249678047011a003c3a6838a801f003c00040098022001c000803f0e9a0024023800f803e014a004c007035e00140ab86cf0932000c008803f0e9a00040048019093e00a2004c25500160004004849f0d960e1c19a833304da4fec00b82d280130954003825f08260bcc20c826d06925584151844d02b60e9c00a4007802200e40048001000e017c15d80050716003c011857d09b600a441c8027072d0026000800f02ca008c0d98033008e1e7c00481e90afa136c00d90c501fa02e4022401b8046003c00081650066011c0d9879f001207a400d81c3002200c4003871b0e5616ec01a8307006e1bdc0e680c5008a1dcc15491bd00cd00de0f4800102ca136c1f4821f0566044c01b8071027e37a41678279076d00d6011872b0e36003c00081650066011c0d9879f001207a400d81c3002200c426d800b018a044c0e6803700e237a405283b6803715f426d8da111521cac396800b018a044c0e682228013000400780230066011c004838d1502027401a4009801e00cc023801b00120cfc01ac3bd037d00260228001001e0594011801b006a1d8400484070afa136c02182dd10fe2454217877d01821c6c08d80fd2189010e000800f00460044018857d09b6284c034803c807f00f40224035801e02743398001001e00cc0238007006a1a5c1de83e8806b000401980470ec2003c0b28023036600440188009080e15f426d858924e6247448f89230ffa284c0228035007a078403481ff114a0cfc0db8d870de606fa01ec0051c82074a01ac0c1084a046c073832c8067000400781650d9e008c0d98013000d008e000800700be06c40088039000a1c94011838b0576117c014402380660004003805f036200440048005006244d444e87cb008a04f472083b703a60784011403180660004003805f000a067c13f81e121b601da011c4d1226a1d8478a401b801e0272009c02708a1003e003803104aa00e4000805b0036150c2be8dcf001e0334069803f04d22a0452f400f800215f426b8255001600e4004844f000e017c002858f0046074410480bd054600fc007801303ce07d406c857b006a51da00dc02b04aa002c00480390002001c09d814901a6170415a8045022a00f400d86ef04c21bdc59982cf28e201ca01ec1f927f600f201fc03f04d223445409261021100fe2be85430e5a28a4a3881e68073035c01540098002001c02f800905ee00e4020803f04fe1344085823f000a067c0088533008a39042308a5501ca2a9201fc001003e011c085823f24be1b2c008840f029a557c15d4039800e009c000800700be002401f82f6801300040198009007200fe11f81b3003e114201cc03300310026019800500120bd419883cb002201149928e4105e5002600380090063051401540098002007c023810b047e00cc002811b066a035c069803f006200e4004403f89b6022c0414031800208fc085811b01ae0cd400f80470066001403a8079006200e6245838b070e0e6c1cb836b00fd00c612a83350216000411f8005007e0b547c08eef006220443ef80f701523e4c04980391f3900fe418882d20de1f7c32b8eed01ee02a47bf809300723e1201ac0010f3e10c2019c007004f04540224019882e001417a80110796029c1e640078002001c122823d008e08fc0b28027072a00cc00c839a80670044002838b0052134429e8735032e06649b14029814a0e1a013c001000e08f40238165004e07ccaaf8010804f00040038245047a009600080198afa150c12a800b14fe016a003c0010032001c06680d302aa040c0228027012602fc05286950049009e2a595251c2e159c2b48521005100960d880110846009419b833f0ce645840a7827e804b095414b804306990066003803f019a0114042802704920ee2003c06f000e027200ac33100320042003c06f00e2054c0738007002a000434a8005004a0264000869500660e6c1988475000500ce0198035052a489201ac2bb1e420bda019c2f510ae0e2a012c0870456034c0374015800215fc2d98513002a1a5404681f3008e0134008820b003211fc001401985ee) (ReplayFast.packedGroup 4 0x340c2818702ae0f0c2da86950016089c0088a811b421cac3968451038e03cc032811c802300040078007000a00340c281570d2a061c12a81950059003600b800f0012001c00094e311a2004438d838d0036011c24c943d10fe24542d58045002a0f0c00682ba802b003c00094e311a21cac2a1857d1532135c2c78357232a005200dc00f000223442a1857d1532023413493c70055005e000800f0afa150c26b8009000a163c0cf83d718660eb40c28a99002b09541ab800b061e031402c82710c4a35840d0819b04d20db417e400f8012001c0028001001e067c5f18015011a0e2c0d3816d002d005600880050012003c0cf835704aa011c5f180012abe0e2c00d816d0029006e00283d71b7e12cc12d8044802b4a9c355844308ca01b42d7802e801f004400480070002005400f808d0036005c0b6800f0736357c198400f8002023400f800703c2001451a9483001e0e7c44980a50221006e000808d003e010415d81c905ed005e12a8357069a1aac14b83130571005612a80110012001c02381f32abe00540b6801705760d5c1b986ab0c56007405780d8802f001c00a816d026a0954022800d06ae1aac02d400d800215fc12d800c802b00440f98725008e18fc24c81e1290610444498899113a1434284906910ea200c10190991e05)) (q (ReplayFast.packedGroup 2 0x3142ed800d001e0954001809f052e4fec02d4003801e00340048007000a00040ab819f0576006417b8d5f141e11ec12a816d00e2000c0058317061e058c38981c6801f00340048007000a00041ab8157033e0aec00c82f708f60d24001828102c606644808046801b0954000800f0afa150c0048007000a) (ReplayFast.packedGroup 1 0x1a0004001857f009a0234009804e80070014006800f00060ef404f81be800b003400782550006027c14b81a50076189c00380210282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43861 : (runProg 6 (evenMask 217) (s43861,get4 s43861 0) p43861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 54] [40] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6637 := (m.poolC false [33, 53] [40] 0 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h62 h64 h78 h84 h87 h88 h90 h95 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1539 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R Z4476 u32 32),Z724,Z724⟩,⟨Z1888,(R Z5307 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2551 113),Z6384,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3675,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1023 84),Z4596,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2056,(R Z5662 u29 29),Z2056,Z2056⟩,⟨Z2764,Z6842,Z2764,Z2764⟩⟩,⟨⟨Z331,Z3860,Z331,Z331⟩,⟨(R u90 Z1336 90),(R Z4852 u29 29),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2216 43),(R Z5757 u32 32),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),(R Z7169 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u90 Z499 90),Z4088,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5009 u29 29) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6008,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3226,(R Z7428 u88 88),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z810,(R (R Z4514 u29 29) u32 32),Z810,Z810⟩,⟨Z1955,(R (R Z5458 u22 22) u29 29),Z1955,Z1955⟩,⟨(R u113 Z2602 113),(R Z6472 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨(R u87 Z1070 87),Z4672,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2078,(R Z5690 u124 124),Z2078,Z2078⟩,⟨Z2795,(R Z6885 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z356,Z3884,Z356,Z356⟩,⟨Z1365,Z4871,Z1365,Z1365⟩,⟨(R u107 Z2236 107),(R (R Z5776 u32 32) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 Z2952 62),(R Z7292 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4208,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1771,(R Z5044 u124 124),Z1771,Z1771⟩,⟨Z2474,Z6084,Z2474,Z2474⟩,⟨Z3299,(R (R Z7672 u64 64) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4543 u29 29) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1989,(R Z5476 u22 22),Z1989,Z1989⟩,⟨(R Z2650 u20 20),Z6657,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4741 u32 32),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2094,(R (R (R Z5714 u29 29) u32 32) u124 124),Z2094,Z2094⟩,⟨(R u87 Z2828 87),(R Z6972 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z386,(R Z4005 u29 29),Z386,Z386⟩,⟨Z1423,Z4925,Z1423,Z1423⟩,⟨(R u43 Z2252 43),Z5817,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4321 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5248 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2495 49),(R Z6188 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3324,(R Z7765 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z927 90),(R Z4566 u32 32),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2032,(R (R Z5496 u22 22) u124 124),Z2032,Z2032⟩,⟨(R u113 Z2708 113),(R Z6730 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3820,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1254,(R Z4805 u22 22),Z1254,Z1254⟩,⟨Z2175,(R (R Z5735 u29 29) u124 124),Z2175,Z2175⟩,⟨Z2856,(R Z7036 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z4962 u22 22),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2313 109),(R Z5857 u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7383 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4350 u22 22),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1859,(R Z5270 u32 32),Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R (R Z6289 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3392,Z7833,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z749 u16 16),Z4490,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u45 Z1898 45),(R Z5445 u22 22),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2555 113),Z6424,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3682,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1030 84),(R Z4612 u124 124),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2060,(R Z5666 u32 32),Z2060,Z2060⟩,⟨Z2776,(R Z6858 u95 95),Z2776,Z2776⟩⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,⟨(R u90 Z1343 90),(R (R Z4856 u29 29) u124 124),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2222 43),(R Z5762 u32 32),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7182 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4100,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5014 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6020,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3235 u64 64),(R Z7482 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z820,(R Z4520 u29 29),Z820,Z820⟩,⟨(R Z1964 u46 46),(R (R Z5463 u22 22) u29 29),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u113 Z2612 113),(R Z6484 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1077,(R Z4684 u124 124),Z1077,Z1077⟩,⟨Z2082,Z5697,Z2082,Z2082⟩,⟨(R Z2810 u23 23),(R (R Z6920 u16 16) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z363,Z3926,Z363,Z363⟩,⟨Z1377,Z4878,Z1377,Z1377⟩,⟨(R u107 Z2240 107),(R Z5782 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2970 u26 26),(R (R Z7306 u16 16) u64 64),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4212 u29 29),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1778,(R Z5210 u22 22),Z1778,Z1778⟩,⟨Z2478,(R Z6100 u64 64),Z2478,Z2478⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7677 u64 64) u88 88),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4551 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1993,(R Z5481 u22 22),Z1993,Z1993⟩,⟨(R u84 Z2664 84),(R Z6669 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u14 Z265 14),Z3773,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u87 Z1193 87),Z4772,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2098,(R Z5720 u29 29),Z2098,Z2098⟩,⟨(R u87 Z2832 87),Z6997,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z394,(R Z4009 u32 32),Z394,Z394⟩,⟨(R u90 (R u84 Z1441 84) 90),Z4931,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨(R u107 Z2273 107),Z5824,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3047 u124 124),(R Z7357 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z597,(R (R Z4325 u22 22) u29 29),Z597,Z597⟩,⟨Z1837,Z5257,Z1837,Z1837⟩,⟨(R u113 Z2506 113),(R Z6236 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R (R Z7802 u64 64) u95 95),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4570 u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z2043,(R Z5502 u22 22),Z2043,Z2043⟩,⟨(R u113 Z2718 113),(R (R Z6767 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z302,Z3828,Z302,Z302⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z4809 u22 22),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2179,(R (R Z5740 u29 29) u124 124),Z2179,Z2179⟩,⟨(R Z2865 u64 64),(R Z7066 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4064 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1518 u95 95),(R Z4992 u32 32),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2317 109),Z5956,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3119 45),(R (R Z7387 u16 16) u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4356 u22 22),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1864,(R (R Z5274 u32 32) u124 124),Z1864,Z1864⟩,⟨Z2522,(R Z6304 u88 88),Z2522,Z2522⟩,⟨Z3403,Z7837,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z755,Z4498,Z755,Z755⟩,⟨(R u109 Z1924 109),(R Z5449 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2575,Z6444,Z2575,Z2575⟩⟩,⟨⟨(R u84 Z179 84),Z3688,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1037 84) u88 88),Z4628,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2064,(R Z5671 u32 32),Z2064,Z2064⟩,⟨(R Z2784 u126 126),Z6869,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z3874,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4861 u32 32),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2227 107),(R Z5767 u32 32),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2924 113),Z7251,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4120,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1743,(R (R Z5018 u32 32) u124 124),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3239,(R Z7568 u88 88),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),(R Z4530 u29 29),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1969 u46 46),(R (R Z5467 u22 22) u32 32),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u113 Z2617 113),Z6545,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,Z4708,Z1127,Z1127⟩,⟨Z2086,Z5704,Z2086,Z2086⟩,⟨(R u87 Z2817 87),(R Z6927 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z372,Z3981,Z372,Z372⟩,⟨Z1386,Z4885,Z1386,Z1386⟩,⟨(R u43 Z2244 43),Z5790,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z7326 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z567,Z4224,Z567,Z567⟩,⟨Z1782,(R Z5214 u22 22),Z1782,Z1782⟩,⟨Z2482,(R Z6124 u88 88),Z2482,Z2482⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7682 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R Z4555 u32 32),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z2006,(R (R Z5485 u22 22) u124 124),Z2006,Z2006⟩,⟨(R Z2675 u124 124),Z6692,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z3795,Z283,Z283⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),Z4778,(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5725 u29 29),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,Z7022,Z2841,Z2841⟩⟩,⟨⟨(R Z402 u88 88),Z4016,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u84 Z1447 84),(R Z4954 u22 22),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2304 45),Z5838,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3072,(R (R Z7370 u16 16) u95 95),Z3072,Z3072⟩⟩,⟨⟨Z610,(R (R Z4329 u22 22) u32 32),Z610,Z610⟩,⟨Z1843,(R Z5261 u29 29),Z1843,Z1843⟩,⟨(R u113 Z2510 113),(R Z6265 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,(R (R Z7811 u64 64) u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4576 u32 32),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2048,(R (R Z5653 u29 29) u32 32),Z2048,Z2048⟩,⟨Z2731,(R Z6775 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z309,Z3833,Z309,Z309⟩,⟨(R u90 Z1286 90),(R Z4839 u32 32),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2203,(R Z5746 u29 29),Z2203,Z2203⟩,⟨Z2869,(R (R Z7117 u64 64) u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z466 14),(R Z4077 u29 29),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1670,Z5001,Z1670,Z1670⟩,⟨(R u109 Z2323 109),Z5980,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4360 u22 22) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1876,(R Z5282 u124 124),Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z6332,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3433,Z7843,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z775 u95 95),Z4509,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1939,(R (R (R Z5454 u22 22) u29 29) u32 32),Z1939,Z1939⟩,⟨(R u49 Z2587 49),(R (R Z6464 u88 88) u95 95),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3712,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1063 u22 22) u23 23) u29 29),Z4648,(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z2068,Z5683,Z2068,Z2068⟩,⟨Z2789,(R Z6873 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R u87 Z346 87),Z3880,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1360,(R (R Z4865 u32 32) u124 124),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R (R Z5771 u32 32) u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7282 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z531 43),(R Z4196 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1755,Z5030,Z1755,Z1755⟩,⟨(R (R Z2456 u46 46) u64 64),Z6061,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3261 u95 95),(R Z7647 u88 88),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z829 u78 78),(R Z4536 u29 29),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1982,(R (R Z5472 u22 22) u32 32),Z1982,Z1982⟩,⟨Z2636,Z6637,Z2636,Z2636⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z4734,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2090,(R (R Z5710 u29 29) u32 32),Z2090,Z2090⟩,⟨Z2821,(R (R Z6931 u16 16) u64 64),Z2821,Z2821⟩⟩,⟨⟨Z380,(R Z3992 u22 22),Z380,Z380⟩,⟨Z1410,Z4893,Z1410,Z1410⟩,⟨(R u43 Z2248 43),Z5802,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3015 43),(R (R Z7337 u16 16) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z586 u16 16),Z4236,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u43 Z1801 43),(R Z5218 u22 22),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2486,Z6156,Z2486,Z2486⟩,⟨Z3320,Z7755,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3612,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z922 84),(R Z4561 u32 32),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2017,(R (R Z5491 u22 22) u124 124),Z2017,Z2017⟩,⟨(R u49 Z2693 49),(R Z6708 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z292,Z3811,Z292,Z292⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z4801 u22 22),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5731 u29 29),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,(R Z7026 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,⟨(R u84 Z1456 84),(R Z4958 u22 22),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2309 45),Z5843,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3076,(R Z7377 u16 16),Z3076,Z3076⟩⟩,⟨⟨Z615,(R Z4336 u22 22),Z615,Z615⟩,⟨Z1850,(R (R Z5265 u29 29) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R Z6273 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3373,(R Z7822 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z156,Z3660,Z156,Z156⟩,⟨(R u87 Z980 87),(R Z4586 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2052,(R Z5657 u29 29),Z2052,Z2052⟩,⟨(R u62 Z2748 62),Z6812,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R Z324 u23 23),Z3847,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1293,Z4848,Z1293,Z1293⟩,⟨(R u43 Z2211 43),(R Z5753 u32 32),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2878,(R (R Z7151 u64 64) u95 95),Z2878,Z2878⟩⟩,⟨⟨(R Z483 u26 26),(R Z4081 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u95 95),(R Z5005 u29 29),(R (R (R Z1675 u88 88) u94 94) u95 95),(R (R (R Z1675 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2327 109),(R Z6000 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 (R u30 Z3167 30) 62),(R Z7395 u16 16),(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩,⟨⟨(R u30 (R u14 Z677 14) 30),(R Z4472 u29 29),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1884,Z5298,Z1884,Z1884⟩,⟨(R u49 Z2531 49),(R Z6348 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3439,(R Z7850 u64 64),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4480,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1889,(R Z5311 u124 124),Z1889,Z1889⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z172,Z3677,Z172,Z172⟩,⟨(R u84 Z1024 84),Z4600,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2057,(R Z5663 u32 32),Z2057,Z2057⟩,⟨Z2770,(R Z6847 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u87 Z332 87),Z3861,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1337 90),(R Z4853 u29 29),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2217 43),(R (R Z5758 u32 32) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u88 88),Z7170,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5011 u29 29),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6012,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3229,(R (R Z7433 u64 64) u88 88),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z4515 u29 29) u32 32),Z811,Z811⟩,⟨Z1956,(R (R Z5459 u22 22) u29 29),Z1956,Z1956⟩,⟨(R u113 Z2603 113),(R Z6476 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨(R u87 Z1071 87),Z4674,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2079,Z5693,Z2079,Z2079⟩,⟨Z2801,Z6891,Z2801,Z2801⟩⟩,⟨⟨Z357,Z3885,Z357,Z357⟩,⟨Z1366,Z4872,Z1366,Z1366⟩,⟨(R u107 Z2237 107),(R Z5778 u32 32),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u62 Z2957 62),(R (R Z7295 u16 16) u88 88),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4209 u29 29),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,Z5046,Z1772,Z1772⟩,⟨Z2475,Z6092,Z2475,Z2475⟩,⟨Z3300,(R Z7673 u88 88),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4544 u29 29) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1990,(R Z5477 u22 22),Z1990,Z1990⟩,⟨(R Z2651 u20 20),Z6658,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u14 Z256 14),Z3767,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 Z1186 87),Z4745,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2095,(R (R Z5716 u29 29) u32 32),Z2095,Z2095⟩,⟨(R u87 Z2829 87),(R Z6976 u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z388,(R Z4006 u29 29),Z388,Z388⟩,⟨(R (R (R Z1434 u20 20) u26 26) u32 32),(R Z4926 u29 29),(R (R (R Z1434 u20 20) u26 26) u32 32),(R (R (R Z1434 u20 20) u26 26) u32 32)⟩,⟨(R u107 Z2269 107),Z5818,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3042 107),(R (R Z7352 u16 16) u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4322 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1827 107),Z5252,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2496 49),Z6208,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3325,(R Z7768 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R Z4567 u32 32),Z936,Z936⟩,⟨Z2035,(R Z5498 u22 22),Z2035,Z2035⟩,⟨(R u113 Z2712 113),(R Z6732 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3821,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4806 u22 22),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨(R Z2176 u46 46),(R Z5737 u29 29),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨Z2859,(R (R Z7056 u16 16) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z4056,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z4963 u22 22) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2314 109),Z5859,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7384 u16 16),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4352 u22 22),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1861,(R Z5271 u32 32),Z1861,Z1861⟩,⟨(R u113 Z2519 113),(R (R Z6292 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,Z7834,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3464,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z750,Z4492,Z750,Z750⟩,⟨(R u45 Z1899 45),(R Z5446 u22 22),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2556 113),Z6428,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z176,Z3683,Z176,Z176⟩,⟨(R u84 Z1031 84),Z4620,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2061,(R Z5667 u32 32),Z2061,Z2061⟩,⟨Z2779,(R (R Z6862 u64 64) u95 95),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z336 87),Z3866,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1349 90),(R Z4858 u29 29),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2223 43),(R Z5763 u32 32),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2908 49),(R Z7184 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5015 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6024,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3236 u64 64),(R Z7485 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨Z821,(R Z4524 u29 29),Z821,Z821⟩,⟨(R Z1965 u46 46),(R (R Z5464 u22 22) u32 32),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u113 Z2613 113),(R Z6488 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1082 87),Z4692,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2083,Z5698,Z2083,Z2083⟩,⟨(R Z2812 u23 23),(R Z6922 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z365,(R Z3930 u29 29),Z365,Z365⟩,⟨Z1383,Z4879,Z1383,Z1383⟩,⟨(R u107 Z2241 107),(R (R Z5783 u32 32) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2982 90),(R (R Z7312 u16 16) u95 95),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4214 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1779,(R (R Z5211 u22 22) u29 29),Z1779,Z1779⟩,⟨Z2479,(R Z6108 u16 16),Z2479,Z2479⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7678 u88 88),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z4552 u29 29),Z883,Z883⟩,⟨Z1994,(R Z5482 u22 22),Z1994,Z1994⟩,⟨(R u84 Z2667 84),Z6676,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),(R Z4773 u29 29),(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨Z2099,(R Z5721 u29 29),Z2099,Z2099⟩,⟨(R u87 Z2833 87),(R Z7010 u95 95),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z397,(R Z4010 u32 32),Z397,Z397⟩,⟨(R u90 Z1442 90),Z4933,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2275 107),(R Z5825 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3056,(R Z7358 u16 16),Z3056,Z3056⟩⟩,⟨⟨Z602,(R (R Z4326 u22 22) u29 29),Z602,Z602⟩,⟨Z1838,(R (R Z5258 u29 29) u32 32),Z1838,Z1838⟩,⟨(R u113 Z2507 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7803 u95 95),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z960 u20 20),(R Z4571 u32 32),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2044,(R (R Z5503 u22 22) u124 124),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z6769 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z304,Z3829,Z304,Z304⟩,⟨(R u90 Z1281 90),(R (R Z4810 u22 22) u124 124),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2199,(R Z5742 u29 29),Z2199,Z2199⟩,⟨(R Z2866 u64 64),(R (R Z7067 u16 16) u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,⟨Z1591,Z4996,Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),(R Z7388 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4357 u22 22) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1866,(R Z5276 u32 32),Z1866,Z1866⟩,⟨(R u49 Z2523 49),(R Z6320 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3405,(R Z7839 u64 64),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z772,Z4499,Z772,Z772⟩,⟨(R u109 Z1925 109),(R Z5450 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2576 49),(R Z6452 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3707,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u84 Z1038 84) u88 88),Z4632,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2065,Z5674,Z2065,Z2065⟩,⟨(R Z2785 u126 126),Z6870,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z343 87),Z3875,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4862 u32 32),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2228 107),(R Z5768 u32 32),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),Z7272,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4193 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1745,(R Z5020 u32 32),Z1745,Z1745⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6044,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3242,(R Z7572 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3548,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),(R Z4531 u29 29),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1973,(R (R Z5468 u22 22) u32 32),Z1973,Z1973⟩,⟨Z2626,Z6546,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3758,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,(R Z4712 u124 124),Z1128,Z1128⟩,⟨Z2087,(R Z5706 u124 124),Z2087,Z2087⟩,⟨Z2818,(R Z6928 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R Z375 u16 16),Z3983,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1407 u95 95),Z4889,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u43 Z2245 43),Z5791,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R (R Z7331 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z568,Z4228,Z568,Z568⟩,⟨Z1784,(R Z5215 u22 22),Z1784,Z1784⟩,⟨Z2483,(R Z6140 u95 95),Z2483,Z2483⟩,⟨Z3317,(R (R Z7684 u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3608,Z87,Z87⟩,⟨(R (R Z908 u22 22) u26 26),(R Z4556 u32 32),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z2008,(R Z5487 u22 22),Z2008,Z2008⟩,⟨Z2681,Z6696,Z2681,Z2681⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z4780,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5726 u29 29),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,Z7023,Z2843,Z2843⟩⟩,⟨⟨(R Z403 u88 88),Z4020,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R Z4955 u22 22) u29 29),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u45 Z2306 45),Z5839,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3073 u64 64),(R (R Z7371 u16 16) u95 95),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z612,(R (R Z4330 u22 22) u32 32),Z612,Z612⟩,⟨Z1844,(R Z5262 u29 29),Z1844,Z1844⟩,⟨(R u113 Z2511 113),(R Z6268 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3353,(R (R Z7816 u64 64) u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z146,Z3654,Z146,Z146⟩,⟨(R u84 Z970 84),(R (R Z4578 u32 32) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2049,(R Z5654 u29 29),Z2049,Z2049⟩,⟨Z2734,(R (R Z6778 u16 16) u64 64),Z2734,Z2734⟩⟩,⟨⟨Z315,Z3835,Z315,Z315⟩,⟨(R u90 Z1287 90),Z4843,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2204,(R (R Z5747 u29 29) u124 124),Z2204,Z2204⟩,⟨Z2871,Z7122,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z470 14),(R Z4078 u29 29),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R Z5002 u29 29) u32 32),(R (R (R Z1672 u88 88) u94 94) u95 95),(R (R (R Z1672 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2324 109),(R Z5984 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R Z7392 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4469 u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1877,Z5286,Z1877,Z1877⟩,⟨(R u49 Z2528 49),Z6336,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3434,(R Z7845 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z776 u95 95),Z4511,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1943,(R (R Z5455 u22 22) u29 29),Z1943,Z1943⟩,⟨(R u49 Z2588 49),(R Z6466 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z185,Z3713,Z185,Z185⟩,⟨(R (R (R Z1064 u22 22) u23 23) u29 29),Z4652,(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z2069,(R Z5684 u124 124),Z2069,Z2069⟩,⟨Z2790,(R Z6877 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨Z1361,(R Z4867 u32 32),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z5773 u32 32),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,Z7285,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),Z4205,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1756,Z5036,Z1756,Z1756⟩,⟨(R (R Z2457 u16 16) u46 46),Z6063,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3262 u95 95),(R Z7648 u88 88),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4540 u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1984,(R Z5473 u22 22),Z1984,Z1984⟩,⟨Z2639,Z6640,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4736 u22 22),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2091,(R (R Z5711 u29 29) u32 32),Z2091,Z2091⟩,⟨(R u87 Z2822 87),Z6940,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z381,Z4001,Z381,Z381⟩,⟨(R Z1411 u95 95),Z4894,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2249 43),(R Z5804 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),(R (R Z7338 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z587 u16 16),Z4240,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1807,(R (R Z5219 u22 22) u124 124),Z1807,Z1807⟩,⟨(R u49 Z2490 49),Z6160,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,(R Z7758 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(R Z4562 u32 32),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z2018,(R Z5493 u22 22),Z2018,Z2018⟩,⟨(R u49 Z2694 49),(R Z6715 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3813,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R Z4802 u22 22) u29 29),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5732 u29 29),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z7032,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z414 1),Z4036,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1509,(R Z4959 u22 22),Z1509,Z1509⟩,⟨(R u45 Z2310 45),Z5853,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3077 u64 64),(R Z7379 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z616,(R Z4340 u22 22),Z616,Z616⟩,⟨Z1853,(R Z5267 u29 29),Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R Z6280 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R Z7829 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3671,Z159,Z159⟩,⟨(R u84 Z1017 84),(R Z4587 u32 32),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2053,(R Z5658 u29 29),Z2053,Z2053⟩,⟨(R u62 Z2751 62),(R Z6823 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z328,Z3854,Z328,Z328⟩,⟨Z1299,(R (R Z4849 u29 29) u32 32),Z1299,Z1299⟩,⟨(R u43 Z2212 43),(R Z5754 u32 32),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2880,Z7160,Z2880,Z2880⟩⟩,⟨⟨(R u90 Z488 90),(R Z4082 u32 32),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1676 u88 88) u95 95),(R Z5006 u29 29),(R (R Z1676 u88 88) u95 95),(R (R Z1676 u88 88) u95 95)⟩,⟨(R u109 Z2328 109),Z6005,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 (R u30 Z3176 30) 62),(R (R Z7396 u16 16) u64 64),(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩,⟨⟨(R u30 (R u14 Z679 14) 30),(R Z4473 u32 32),(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨Z1885,Z5299,Z1885,Z1885⟩,⟨(R u49 Z2532 49),Z6352,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3451,(R Z7851 u64 64),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4484,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1890,(R (R Z5443 u22 22) u29 29),Z1890,Z1890⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3679,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1025 84),Z4604,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2058,(R Z5664 u32 32),Z2058,Z2058⟩,⟨Z2772,(R Z6856 u95 95),Z2772,Z2772⟩⟩,⟨⟨Z333,Z3862,Z333,Z333⟩,⟨(R u90 Z1341 90),(R Z4854 u29 29),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2218 43),(R Z5760 u32 32),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u88 88),(R Z7172 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u90 Z501 90),Z4096,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5012 u32 32),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2382,Z6016,Z2382,Z2382⟩,⟨(R Z3232 u64 64),(R Z7462 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z812,(R (R Z4516 u29 29) u32 32),Z812,Z812⟩,⟨Z1959,(R (R Z5460 u22 22) u29 29),Z1959,Z1959⟩,⟨(R u113 Z2604 113),(R Z6477 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3721,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1072 87),Z4676,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2080,Z5694,Z2080,Z2080⟩,⟨Z2804,(R Z6901 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z359,Z3886,Z359,Z359⟩,⟨Z1367,Z4875,Z1367,Z1367⟩,⟨(R u107 Z2238 107),(R Z5779 u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z2958 62),(R (R Z7299 u16 16) u95 95),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4210 u29 29),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,(R Z5048 u124 124),Z1774,Z1774⟩,⟨Z2476,Z6096,Z2476,Z2476⟩,⟨Z3310,(R Z7674 u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3575,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4549 u29 29),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1991,(R (R Z5478 u22 22) u124 124),Z1991,Z1991⟩,⟨Z2660,Z6660,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z258 14),Z3769,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u87 Z1187 87),Z4750,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2096,(R Z5718 u29 29),Z2096,Z2096⟩,⟨Z2830,(R Z6980 u88 88),Z2830,Z2830⟩⟩,⟨⟨Z390,(R Z4007 u29 29),Z390,Z390⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R Z4927 u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u107 Z2270 107),Z5819,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3044 107),(R Z7355 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z593,(R Z4323 u22 22),Z593,Z593⟩,⟨(R u107 Z1828 107),Z5254,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2499 49),Z6216,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3327,(R Z7797 u95 95),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4568 u32 32),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z2038,(R Z5499 u22 22),Z2038,Z2038⟩,⟨(R u113 Z2713 113),Z6742,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3823,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1276 u26 26) u29 29),(R Z4807 u22 22),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2177 u46 46),(R Z5738 u29 29),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R Z2861 u64 64),(R Z7062 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4061 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z4965 u22 22),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2315 109),(R Z5861 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7385 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4353 u22 22),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1862,(R Z5272 u32 32),Z1862,Z1862⟩,⟨(R u113 Z2520 113),Z6296,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3399,Z7835,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z751,Z4496,Z751,Z751⟩,⟨(R u45 Z1905 45),(R Z5447 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2557 113),Z6432,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3684,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1035 84),Z4624,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2062,(R Z5668 u32 32),Z2062,Z2062⟩,⟨(R Z2781 u126 126),Z6863,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z340 87),Z3868,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1353 90),(R Z4859 u32 32),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2224 43),(R Z5764 u32 32),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2916,(R Z7186 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z516 43),Z4108,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1731,(R Z5016 u32 32),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6032,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3237,(R Z7502 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z822,(R Z4528 u29 29),Z822,Z822⟩,⟨(R Z1967 u46 46),(R (R Z5465 u22 22) u32 32),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u113 Z2614 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1083 87),Z4696,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2084,Z5701,Z2084,Z2084⟩,⟨Z2815,(R Z6925 u16 16),Z2815,Z2815⟩⟩,⟨⟨Z366,Z3970,Z366,Z366⟩,⟨Z1384,Z4883,Z1384,Z1384⟩,⟨Z2242,(R Z5785 u32 32),Z2242,Z2242⟩,⟨(R u90 Z2992 90),(R Z7314 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z559,(R Z4216 u32 32),Z559,Z559⟩,⟨Z1780,(R (R Z5212 u22 22) u32 32),Z1780,Z1780⟩,⟨Z2480,Z6112,Z2480,Z2480⟩,⟨(R Z3314 u126 126),(R Z7679 u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R Z4553 u32 32),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1995,(R Z5483 u22 22),Z1995,Z1995⟩,⟨(R u84 Z2670 84),Z6680,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z276,Z3793,Z276,Z276⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R Z4774 u32 32),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨Z2100,(R (R Z5722 u29 29) u124 124),Z2100,Z2100⟩,⟨Z2834,Z7016,Z2834,Z2834⟩⟩,⟨⟨(R Z400 u88 88),(R Z4011 u32 32),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u84 Z1444 84),(R Z4934 u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u107 Z2277 107),Z5827,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3061,(R Z7359 u16 16),Z3061,Z3061⟩⟩,⟨⟨Z608,(R (R Z4327 u22 22) u29 29),Z608,Z608⟩,⟨Z1840,(R Z5259 u29 29),Z1840,Z1840⟩,⟨(R u113 Z2508 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R Z7804 u95 95),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3651,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 (R u84 Z967 84) 87),(R Z4572 u32 32),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨Z2046,(R Z5505 u22 22),Z2046,Z2046⟩,⟨(R u113 Z2720 113),(R (R Z6771 u16 16) u95 95),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,⟨(R u90 Z1283 90),(R Z4812 u22 22),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,(R Z5743 u29 29),Z2201,Z2201⟩,⟨Z2867,Z7076,Z2867,Z2867⟩⟩,⟨⟨Z459,Z4075,Z459,Z459⟩,⟨(R (R (R Z1593 u23 23) u29 29) u32 32),Z4998,(R (R (R Z1593 u23 23) u29 29) u32 32),(R (R (R Z1593 u23 23) u29 29) u32 32)⟩,⟨(R u109 Z2321 109),Z5964,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),(R Z7389 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4358 u22 22) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1867,Z5277,Z1867,Z1867⟩,⟨(R u49 Z2524 49),Z6324,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R Z7841 u64 64),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z773 u95 95),Z4500,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u109 Z1930 109),(R (R Z5451 u22 22) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2578 49),(R Z6453 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3708,Z182,Z182⟩,⟨(R (R u84 Z1040 84) u88 88),Z4636,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2066,Z5676,Z2066,Z2066⟩,⟨(R Z2786 u126 126),Z6871,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z344,Z3876,Z344,Z344⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4863 u32 32),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z5769 u32 32),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),Z7276,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4194 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1746,Z5023,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6048,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3258,(R (R Z7577 u64 64) u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z826 u78 78),(R Z4532 u29 29),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1979,(R (R Z5469 u22 22) u32 32),Z1979,Z1979⟩,⟨Z2628,Z6549,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3759,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1131,Z4720,Z1131,Z1131⟩,⟨Z2088,(R (R Z5708 u29 29) u32 32),Z2088,Z2088⟩,⟨Z2819,(R Z6929 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z377 u16 16),Z3984,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1408 u95 95),Z4890,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u43 Z2246 43),Z5792,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),(R (R Z7333 u16 16) u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z573,Z4230,Z573,Z573⟩,⟨(R u43 Z1789 43),(R Z5216 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2484,Z6148,Z2484,Z2484⟩,⟨Z3318,(R (R Z7686 u64 64) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3609,Z88,Z88⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z4558 u32 32),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z2009,(R Z5488 u22 22),Z2009,Z2009⟩,⟨(R u49 Z2682 49),(R Z6697 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z286,Z3800,Z286,Z286⟩,⟨(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R Z4781 u124 124),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1222 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5727 u29 29),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,Z7024,Z2844,Z2844⟩⟩,⟨⟨(R Z404 u88 88),Z4026,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1451 90),(R (R Z4956 u22 22) u32 32),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2307 45),(R Z5840 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3074 u64 64),(R (R Z7372 u16 16) u95 95),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z613,(R (R Z4331 u22 22) u32 32),Z613,Z613⟩,⟨Z1847,(R Z5263 u29 29),Z1847,Z1847⟩,⟨(R u113 Z2512 113),(R Z6269 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R (R Z7817 u64 64) u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z150,Z3656,Z150,Z150⟩,⟨(R u84 Z971 84),(R (R Z4580 u32 32) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2050,(R Z5655 u29 29),Z2050,Z2050⟩,⟨(R u62 Z2736 62),Z6787,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z318,Z3837,Z318,Z318⟩,⟨(R u90 Z1290 90),Z4845,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2205,(R Z5749 u29 29),Z2205,Z2205⟩,⟨Z2874,Z7131,Z2874,Z2874⟩⟩,⟨⟨(R u14 Z472 14),(R Z4079 u29 29),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R (R Z1673 u88 88) u94 94) u95 95),(R Z5003 u29 29),(R (R (R Z1673 u88 88) u94 94) u95 95),(R (R (R Z1673 u88 88) u94 94) u95 95)⟩,⟨(R u109 Z2325 109),Z5989,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),(R Z7393 u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4470 u29 29),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1879,(R Z5289 u124 124),Z1879,Z1879⟩,⟨(R u49 Z2529 49),Z6340,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3436,(R Z7847 u64 64),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,Z4512,Z808,Z808⟩,⟨Z1949,(R (R Z5456 u22 22) u29 29),Z1949,Z1949⟩,⟨(R u49 Z2590 49),(R Z6468 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3715,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4656,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2076,Z5687,Z2076,Z2076⟩,⟨Z2792,(R Z6880 u64 64),Z2792,Z2792⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1362,Z4868,Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R Z5774 u32 32),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 Z2947 62),(R Z7289 u64 64),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R u107 Z545 107),Z4206,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1768,Z5042,Z1768,Z1768⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6076,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3263 u95 95),(R (R Z7661 u88 88) u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3557,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4541 u29 29) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1985,(R Z5474 u22 22),Z1985,Z1985⟩,⟨Z2642,Z6648,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4739,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2092,(R (R Z5712 u29 29) u32 32),Z2092,Z2092⟩,⟨(R u87 Z2823 87),Z6944,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z383,Z4003,Z383,Z383⟩,⟨(R Z1412 u95 95),(R Z4902 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2250 43),Z5806,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3019 43),(R (R Z7339 u16 16) u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4244 u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5221 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2491 49),Z6176,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,Z7759,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 (R u84 Z924 84) 90),(R Z4564 u32 32),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z2020,(R Z5494 u22 22),Z2020,Z2020⟩,⟨(R u49 Z2699 49),Z6721,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3817,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R Z4803 u22 22) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32),(R (R (R Z1226 u20 20) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5733 u29 29),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,(R Z7033 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z420 1),(R Z4040 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1510,(R Z4960 u22 22),Z1510,Z1510⟩,⟨(R u45 Z2311 45),(R Z5854 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3078 u64 64),(R Z7381 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,(R Z4344 u22 22),Z617,Z617⟩,⟨Z1856,(R Z5268 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R Z6284 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,(R Z7831 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3672,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1018 84),(R Z4588 u32 32),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2054,(R Z5659 u29 29),Z2054,Z2054⟩,⟨(R Z2757 u22 22),(R (R Z6828 u64 64) u88 88),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z329 87),Z3858,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1306,(R Z4850 u29 29),Z1306,Z1306⟩,⟨(R u43 Z2213 43),(R Z5755 u32 32),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2883,Z7161,Z2883,Z2883⟩⟩,⟨⟨Z489,(R Z4083 u32 32),Z489,Z489⟩,⟨(R (R Z1677 u88 88) u94 94),(R Z5007 u29 29),(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u109 Z2356 109),Z6006,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R Z7397 u16 16) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4474 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1886,(R Z5300 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2549 113),(R Z6356 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3452,(R Z7852 u64 64),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3462,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z4488,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1892 45),(R (R Z5444 u22 22) u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2554 113),(R Z6404 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z174,Z3680,Z174,Z174⟩,⟨(R u84 Z1029 84),Z4608,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2059,(R Z5665 u32 32),Z2059,Z2059⟩,⟨Z2773,(R Z6857 u95 95),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z334 87),Z3863,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1342 90),(R Z4855 u29 29),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2219 43),(R Z5761 u32 32),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2892 u88 88),(R Z7181 u16 16),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u90 Z505 90),Z4098,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5013 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6017,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3234 u64 64),(R (R Z7467 u64 64) u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z813,(R Z4517 u29 29),Z813,Z813⟩,⟨Z1962,(R (R (R Z5461 u22 22) u29 29) u124 124),Z1962,Z1962⟩,⟨(R u113 Z2605 113),(R Z6480 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨Z2081,(R Z5695 u124 124),Z2081,Z2081⟩,⟨(R Z2809 u23 23),Z6911,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z360,Z3898,Z360,Z360⟩,⟨Z1371,Z4876,Z1371,Z1371⟩,⟨(R u107 Z2239 107),(R (R Z5780 u32 32) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 Z2963 62),(R Z7301 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4211 u29 29),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1775,(R Z5055 u124 124),Z1775,Z1775⟩,⟨Z2477,(R Z6097 u64 64),Z2477,Z2477⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7675 u88 88),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4550 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1992,(R Z5480 u22 22),Z1992,Z1992⟩,⟨(R u84 Z2661 84),Z6664,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u14 Z262 14),Z3771,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 Z1190 87),(R Z4769 u22 22),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2097,(R Z5719 u29 29),Z2097,Z2097⟩,⟨(R u87 Z2831 87),Z6995,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z392,(R Z4008 u29 29),Z392,Z392⟩,⟨(R u90 Z1440 90),Z4928,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2272 107),Z5823,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3045 107),(R Z7356 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z596,(R Z4324 u22 22),Z596,Z596⟩,⟨Z1833,(R Z5255 u124 124),Z1833,Z1833⟩,⟨(R u49 Z2505 49),Z6220,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3328,(R Z7798 u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4569 u32 32),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z2041,(R (R Z5500 u22 22) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2714 113),Z6758,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R Z1278 u26 26),(R Z4808 u22 22),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2178 u46 46),(R Z5739 u29 29),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R Z2864 u64 64),(R Z7065 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4063 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1517 u94 94),(R Z4991 u29 29),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),(R Z5906 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3117 45),(R Z7386 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4355 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1863,(R Z5273 u32 32),Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z6300,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3401,(R Z7836 u64 64),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z752,Z4497,Z752,Z752⟩,⟨(R u109 Z1918 109),(R Z5448 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2558 113),Z6440,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z178,Z3686,Z178,Z178⟩,⟨(R (R u84 Z1036 84) u88 88),Z4626,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2063,(R (R Z5669 u32 32) u124 124),Z2063,Z2063⟩,⟨(R Z2782 u126 126),Z6867,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z341,Z3873,Z341,Z341⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4860 u32 32),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2225 43),(R (R Z5765 u32 32) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2921 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4112 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1742,(R Z5017 u32 32),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6036,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3238,(R Z7563 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,(R Z4529 u29 29),Z823,Z823⟩,⟨(R Z1968 u46 46),(R (R Z5466 u22 22) u32 32),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1093,(R Z4700 u124 124),Z1093,Z1093⟩,⟨Z2085,(R Z5702 u124 124),Z2085,Z2085⟩,⟨Z2816,(R Z6926 u16 16),Z2816,Z2816⟩⟩,⟨⟨Z369,Z3976,Z369,Z369⟩,⟨Z1385,Z4884,Z1385,Z1385⟩,⟨(R u43 Z2243 43),(R (R Z5787 u32 32) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7319 u16 16) u64 64),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z565,Z4220,Z565,Z565⟩,⟨Z1781,(R Z5213 u22 22),Z1781,Z1781⟩,⟨Z2481,Z6120,Z2481,Z2481⟩,⟨(R Z3315 u124 124),(R (R Z7681 u64 64) u88 88),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3586,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z4554 u32 32),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1996,(R Z5484 u22 22),Z1996,Z1996⟩,⟨(R u84 Z2673 84),Z6684,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨(R (R u87 Z1197 87) u88 88),Z4775,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2101,(R Z5724 u29 29),Z2101,Z2101⟩,⟨Z2840,(R Z7021 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z401,(R Z4012 u32 32),Z401,Z401⟩,⟨Z1445,Z4936,Z1445,Z1445⟩,⟨(R Z2294 u124 124),Z5828,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3067,(R (R Z7361 u16 16) u64 64),Z3067,Z3067⟩⟩,⟨⟨Z609,(R (R Z4328 u22 22) u29 29),Z609,Z609⟩,⟨Z1841,(R Z5260 u29 29),Z1841,Z1841⟩,⟨(R u113 Z2509 113),(R Z6253 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,(R (R Z7807 u64 64) u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4574 u32 32),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2047,(R (R Z5507 u22 22) u124 124),Z2047,Z2047⟩,⟨(R u113 Z2726 113),(R Z6773 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z307,Z3831,Z307,Z307⟩,⟨(R u90 Z1284 90),(R Z4838 u29 29),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2202,(R (R Z5744 u29 29) u124 124),Z2202,Z2202⟩,⟨Z2868,(R Z7112 u88 88),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z460 14),Z4076,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R (R (R Z1594 u23 23) u29 29) u32 32),(R Z4999 u124 124),(R (R (R Z1594 u23 23) u29 29) u32 32),(R (R (R Z1594 u23 23) u29 29) u32 32)⟩,⟨(R u109 Z2322 109),Z5972,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),(R Z7390 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4359 u22 22) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1875,Z5279,Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z6328,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3432,(R Z7842 u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u95 95),(R Z4504 u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u109 Z1931 109),(R Z5453 u22 22),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2579 49),(R Z6456 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3710,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z4640 u124 124),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2067,Z5681,Z2067,Z2067⟩,⟨Z2787,Z6872,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z3878,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4864 u32 32),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z5770 u32 32),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),Z7281,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4195 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1754,Z5028,Z1754,Z1754⟩,⟨Z2435,(R Z6056 u88 88),Z2435,Z2435⟩,⟨(R Z3260 u95 95),(R Z7646 u88 88),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z827 u78 78),(R Z4534 u29 29),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1981,(R (R (R Z5470 u22 22) u32 32) u124 124),Z1981,Z1981⟩,⟨Z2633,Z6629,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z231 65),Z3760,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1140,(R Z4728 u124 124),Z1140,Z1140⟩,⟨Z2089,(R (R Z5709 u29 29) u32 32),Z2089,Z2089⟩,⟨(R u87 Z2820 87),(R Z6930 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z379 u16 16),(R Z3990 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1409 u95 95),(R Z4891 u124 124),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2247 43),Z5797,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3011 43),(R (R (R Z7335 u16 16) u88 88) u95 95),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z579,Z4232,Z579,Z579⟩,⟨(R u43 Z1793 43),(R Z5217 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2485,Z6152,Z2485,Z2485⟩,⟨Z3319,Z7754,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z921 84),(R Z4560 u32 32),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2015,(R Z5489 u22 22),Z2015,Z2015⟩,⟨(R u49 Z2688 49),(R Z6700 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,⟨(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),Z4783,(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32),(R (R (R (R Z1223 u20 20) u22 22) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5729 u29 29) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,Z7025,Z2846,Z2846⟩⟩,⟨⟨(R Z405 u88 88),Z4028,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z4957 u22 22),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u45 Z2308 45),Z5842,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3075 u64 64),(R (R (R Z7376 u16 16) u64 64) u95 95),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z614,(R (R Z4332 u22 22) u32 32),Z614,Z614⟩,⟨Z1849,(R Z5264 u29 29),Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R Z6271 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3372,Z7821,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z152,Z3658,Z152,Z152⟩,⟨(R u87 Z979 87),(R Z4585 u32 32),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2051,(R Z5656 u29 29),Z2051,Z2051⟩,⟨(R u62 Z2742 62),Z6800,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z323 u23 23),Z3840,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1292,(R Z4846 u124 124),Z1292,Z1292⟩,⟨Z2206,(R (R Z5751 u29 29) u124 124),Z2206,Z2206⟩,⟨Z2877,(R Z7146 u95 95),Z2877,Z2877⟩⟩,⟨⟨(R u14 Z477 14),(R Z4080 u29 29),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z5004 u29 29),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),Z5991,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u62 (R u30 Z3165 30) 62),(R (R Z7394 u16 16) u64 64),(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4471 u29 29),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1882,Z5292,Z1882,Z1882⟩,⟨(R u49 Z2530 49),Z6344,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3437,(R Z7848 u64 64),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3501,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z809,(R (R Z4513 u29 29) u32 32),Z809,Z809⟩,⟨Z1950,(R (R Z5457 u22 22) u29 29),Z1950,Z1950⟩,⟨(R u49 Z2591 49),(R Z6469 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3716,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4664 u124 124),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2077,Z5689,Z2077,Z2077⟩,⟨Z2793,(R Z6883 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z354,Z3883,Z354,Z354⟩,⟨Z1363,Z4870,Z1363,Z1363⟩,⟨(R u107 Z2235 107),(R Z5775 u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2949,(R Z7291 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z547 107),Z4207,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1769,Z5043,Z1769,Z1769⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6077,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3298,(R (R (R Z7666 u64 64) u88 88) u95 95),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4542 u29 29) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1988,(R Z5475 u22 22),Z1988,Z1988⟩,⟨Z2645,Z6653,Z2645,Z2645⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨(R Z1146 u94 94),(R Z4740 u29 29),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2093,(R (R Z5713 u29 29) u32 32),Z2093,Z2093⟩,⟨Z2827,Z6948,Z2827,Z2827⟩⟩,⟨⟨Z384,Z4004,Z384,Z384⟩,⟨Z1413,(R Z4922 u22 22),Z1413,Z1413⟩,⟨(R u43 Z2251 43),Z5807,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3037 107),(R (R Z7340 u16 16) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z589,Z4252,Z589,Z589⟩,⟨(R u107 Z1818 107),(R Z5247 u29 29),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2492 49),Z6184,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3323,Z7761,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z926 90),(R Z4565 u32 32),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2021,(R Z5495 u22 22),Z2021,Z2021⟩,⟨(R u49 Z2700 49),Z6725,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R (R (R Z1227 u20 20) u22 22) u32 32),(R Z4804 u22 22),(R (R (R Z1227 u20 20) u22 22) u32 32),(R (R (R Z1227 u20 20) u22 22) u32 32)⟩,⟨Z2155,(R Z5734 u29 29),Z2155,Z2155⟩,⟨Z2853,(R Z7035 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z429,Z4048,Z429,Z429⟩,⟨(R (R Z1513 u94 94) u95 95),(R Z4961 u22 22),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5856,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3105,(R (R Z7382 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨Z618,(R Z4348 u22 22),Z618,Z618⟩,⟨Z1858,(R Z5269 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R Z6285 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3382,(R Z7832 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3674,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1019 84),Z4592,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2055,(R (R Z5660 u29 29) u124 124),Z2055,Z2055⟩,⟨Z2763,Z6833,Z2763,Z2763⟩⟩,⟨⟨Z330,Z3859,Z330,Z330⟩,⟨(R u90 Z1335 90),(R Z4851 u29 29),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2214 43),(R Z5756 u32 32),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u88 88),(R Z7162 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4084 u32 32),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1678,(R Z5008 u29 29),Z1678,Z1678⟩,⟨(R u109 Z2357 109),Z6007,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3211,Z7417,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z4475 u32 32),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1887,Z5302,Z1887,Z1887⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43861 ok43861)
