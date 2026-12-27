import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s25202 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 57727649128487) (lf 8265042163909842763828) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832771213) (lf 93469494558756) (lf 14832771213) (lf 14832771213)) (lf 139104396091627)) (node (node (lf 79791760605869320014209028) (lf 1597456) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400999) (lf 139654083887216) (lf 1400999) (lf 1400999)) (node (lf 9002984002601856041108) (lf 8707800052675719594040) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1990771)) (node (node (lf 12013756563) (lf 12885426192) (lf 12013756563) (lf 12013756563)) (node (lf 3825623079) (lf 1153011673687425032) (lf 3825623079) (lf 3825623079)) (lf 6510321693) (lf 9445872513900345131228)) (node (node (lf 1269787) (lf 1008905279020367900) (lf 1269787) (lf 1269787)) (node (lf 141300197630113) (lf 8707655914397899292686) (lf 141300197630113) (lf 141300197630113)) (lf 16443580645) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 92919941079177) (lf 123157785346106) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929465358) (lf 17181212708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194347)) (node (node (lf 2885804043) (lf 13087801408) (lf 2885804043) (lf 2885804043)) (node (lf 7583834161) (lf 14161313828) (lf 7583834161) (lf 7583834161)) (node (lf 1728711) (lf 17181868148) (lf 1728711) (lf 1728711)) (lf 139104664576213)) (node (node (lf 99516071190675) (lf 10200776728) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703129) (lf 1153029265873731592) (lf 106115288703129) (lf 106115288703129)) (lf 2089183) (lf 141304359002353)) (node (node (lf 10551960965571011592206) (lf 14227767324) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 8707610881700160389140) (lf 117111478853765) (lf 117111478853765)) (lf 16040927463) (lf 3162407))) (node (node (node (lf 10000375941) (lf 3309935) (lf 10000375941) (lf 10000375941)) (node (lf 128104984289417) (lf 116561118134336) (lf 128104984289417) (lf 128104984289417)) (node (lf 62128917192783) (lf 101166478721066) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913457)) (node (node (lf 9887580933094851559428) (lf 927825091356721168) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837768498751226002) (lf 14966882372) (lf 837768498751226002) (lf 837768498751226002)) (lf 5973286937) (lf 974951)) (node (node (lf 188435) (lf 7379562404179991855128) (lf 188435) (lf 188435)) (node (lf 12550758555) (lf 6493992581253686394892) (lf 12550758555) (lf 12550758555)) (lf 843877) (lf 3195139)) (node (node (lf 123158188531870) (lf 8855392005370522796062) (lf 123158188531870) (lf 123158188531870)) (node (lf 48933166948361) (lf 7674728321559367811092) (lf 48933166948361) (lf 48933166948361)) (lf 13282160193960348811304) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 7315218469) (lf 9371900865823608832078) (lf 7315218469) (lf 7315218469)) (node (lf 16175079633) (lf 8560172052492199690288) (lf 16175079633) (lf 16175079633)) (lf 141303419363505)) (node (node (lf 44531361898509) (lf 10603446288) (lf 44531361898509) (lf 44531361898509)) (node (lf 11363716797751741530148) (lf 720654014831771656) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 1827037) (lf 17114816699)) (node (node (lf 88520954929289) (lf 138548666662936) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 107761535320076) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3244301)) (node (node (lf 1026919682362613922) (lf 109962437656616) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8560262138234951729288) (lf 12349341752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742763) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (node (lf 31339370061861) (lf 116560312827956) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906414733) (lf 8707655926492527198244) (lf 15906414733) (lf 15906414733)) (lf 16175177957)) (node (node (lf 92919001325701) (lf 1335324) (lf 92919001325701) (lf 92919001325701)) (node (lf 1958059) (lf 14161084424) (lf 1958059) (lf 1958059)) (node (lf 974937) (lf 17181474884) (lf 974937) (lf 974937)) (lf 16443662515)) (node (node (lf 29138736029715) (lf 1080977167783411728) (lf 29138736029715) (lf 29138736029715)) (node (lf 1396180759429300246) (lf 8707610875103090622472) (lf 1396180759429300246) (lf 1396180759429300246)) (lf 15101305045) (lf 1139548161054703836)) (node (node (lf 10671579283) (lf 12482723868) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 17181032462) (lf 1614019) (lf 1614019)) (lf 15906676933) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 139650460008506) (lf 128104984289447) (lf 128104984289447)) (node (lf 131405666967695) (lf 1153052357497307172) (lf 131405666967695) (lf 131405666967695)) (lf 17114734831)) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333628944) (lf 14161330214) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023647) (lf 1153052362060709992) (lf 2023647) (lf 2023647)) (lf 139104664461493)) (node (node (lf 117110136316053) (lf 6641584554839210524696) (lf 117110136316053) (lf 117110136316053)) (node (lf 105565532881064) (lf 1153055654153191432) (lf 105565532881064) (lf 105565532881064)) (lf 12986944728738600517712) (lf 141304358904001)) (node (node (lf 88521357615247) (lf 16912449564) (lf 88521357615247) (lf 88521357615247)) (node (lf 1630279) (lf 9002803822876323872788) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3326247))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 131954281152576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750363153) (lf 129753781469226) (lf 53331750363153) (lf 53331750363153)) (lf 62129722499121)) (node (node (lf 9961376916589078724614) (lf 1143997876691730448) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1089973376418857106) (lf 15973638254) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 15101272265) (lf 2056315)) (node (node (lf 10671562903) (lf 9371810764144247308312) (lf 10671562903) (lf 10671562903)) (node (lf 1126002723126591642) (lf 91268860657676) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 843843) (lf 3293443)) (node (node (lf 352291) (lf 9298239963929923944478) (lf 352291) (lf 352291)) (node (lf 99135754527523827993837576) (lf 1153035863748902932) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 128108608430249) (lf 3506491))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 7315267597) (lf 139651802185806) (lf 7315267597) (lf 7315267597)) (node (lf 1745107) (lf 1153049059767681072) (lf 1745107) (lf 1745107)) (lf 141303419347153)) (node (node (lf 26939175837705) (lf 1080956277062172688) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702591025331) (lf 81372987424776) (lf 134702591025331) (lf 134702591025331)) (lf 1810587) (lf 2072701)) (node (node (lf 101715631349909) (lf 10603446300) (lf 101715631349909) (lf 101715631349909)) (node (lf 21475369008) (lf 130851279847436) (lf 21475369008) (lf 21475369008)) (lf 1876069) (lf 3293455)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 15570567272) (lf 1695947) (lf 1695947)) (lf 16846266603) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 139650057355316) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062963874826322060) (lf 8560118002699601379364) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1957999)) (node (node (lf 900803497552822404) (lf 10603749406) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040386703) (lf 14161133582) (lf 16040386703) (lf 16040386703)) (node (lf 581655) (lf 17181573200) (lf 581655) (lf 581655)) (lf 2007157)) (node (node (lf 46731190542357) (lf 16107044880) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 8707655911099364409352) (lf 3825639465) (lf 3825639465)) (lf 16980353237) (lf 1720444884832075870)) (node (node (lf 12550627467) (lf 1080969471201902620) (lf 12550627467) (lf 12550627467)) (node (lf 46734143692805) (lf 1044923084413141012) (lf 46734143692805) (lf 46734143692805)) (lf 15369543845) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 101716705222821) (lf 8265042170506912530496) (lf 101716705222821) (lf 101716705222821)) (node (lf 8191291231262545068174) (lf 8560118003799113007142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16040911055)) (node (node (lf 11476885643) (lf 17046683683) (lf 11476885643) (lf 11476885643)) (node (lf 132504104607913) (lf 950357389721616432) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023575) (lf 1153055660998295662) (lf 2023575) (lf 2023575)) (lf 1135041812513980596)) (node (node (lf 954862087250813074) (lf 7084360455804573614104) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 864792845361676440) (lf 7674485122781442850828) (lf 864792845361676440) (lf 864792845361676440)) (lf 141302345474209) (lf 141304224555201)) (node (node (lf 8191075032088930599054) (lf 8855247890182446678046) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 9002839851673342902292) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3178869) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 116561655005256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12396716473473078771728) (lf 101166881374256) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 13577312604388730732592)) (node (node (lf 10671480971) (lf 105557411463184) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864371) (lf 2097375) (lf 64325255864371) (lf 64325255864371)) (lf 761931) (lf 8523833451)) (node (node (lf 31337759285257) (lf 109961363914776) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581215) (lf 93467883945996) (lf 1581215) (lf 1581215)) (lf 1925349) (lf 3547567)) (node (node (lf 1400995) (lf 98967321215016) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 1044925284241702948) (lf 114912455598217) (lf 114912455598217)) (lf 1080992019110461608) (lf 3408193))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879669903) (lf 9372026969911710318676) (lf 11879669903) (lf 11879669903)) (node (lf 1744981) (lf 129754318340146) (lf 1744981) (lf 1744981)) (lf 141303419314353)) (node (node (lf 10035389090457605750796) (lf 12080021520) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025317) (lf 792721504474628104) (lf 134702591025317) (lf 134702591025317)) (lf 1728667) (lf 1711436586065690716)) (node (node (lf 119309428072601) (lf 927833887449874460) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526433) (lf 792721504877281294) (lf 12953526433) (lf 12953526433)) (lf 7047258149) (lf 3457297)) (node (node (lf 1035920284480454790) (lf 139649252048936) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15906513099) (lf 2097312) (lf 15906513099) (lf 15906513099)) (lf 16040943819) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 9298059835337991585850) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 127554355527716) (lf 1695823) (lf 1695823)) (lf 13503584177088541573198)) (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 4362477609) (lf 1728672) (lf 4362477609) (lf 4362477609)) (node (lf 1827033) (lf 130857722298476) (lf 1827033) (lf 1827033)) (lf 64328208916533)) (node (node (lf 83417800140907063963435012) (lf 17046683664) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825541145) (lf 114358336749576) (lf 3825541145) (lf 3825541145)) (lf 1040479) (lf 17249067255)) (node (node (lf 1279072873654468620) (lf 13422362652) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 14295834821) (lf 140748226986004) (lf 14295834821) (lf 14295834821)) (lf 7986864231) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3162479) (lf 9463472261) (lf 9463472261)) (node (lf 128105521160357) (lf 8265069192104676802624) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 17181229094) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 15944059559947) (lf 711652306021711888) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031319405306755432466) (lf 140751649767472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 5973385289) (lf 1135041811574325428)) (node (node (lf 1677910035) (lf 98966247473176) (lf 1677910035) (lf 1677910035)) (node (lf 11585104749883086422042) (lf 936836692819181580) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9445746397716005191888) (lf 1157564759124213952)) (node (node (lf 123708011454617) (lf 9297996769550045495326) (lf 123708011454617) (lf 123708011454617)) (node (lf 8486430125394151096454) (lf 129752305074196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282160193960349040712) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 3288686629) (lf 9372026963314640552008) (lf 3288686629) (lf 3288686629)) (node (lf 123709085573321) (lf 129754184122416) (lf 123709085573321) (lf 123709085573321)) (lf 132507192107185)) (node (node (lf 13892837519) (lf 131948911755280) (lf 13892837519) (lf 13892837519)) (node (lf 31339638464533) (lf 720652915320127496) (lf 31339638464533) (lf 31339638464533)) (lf 1007691) (lf 16980599019)) (node (node (lf 84628054252196339615170568) (lf 123155503644696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 2089147) (lf 7231916387398939181068) (lf 2089147) (lf 2089147)) (lf 1925351) (lf 3293449)) (node (node (lf 99517145063557) (lf 7822284270745919422504) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035209) (lf 11812470832) (lf 128107132035209) (lf 128107132035209)) (lf 1080992018976014504) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 92369915805712) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040468647) (lf 131956428636256) (lf 16040468647) (lf 16040468647)) (node (lf 134704470204565) (lf 127555697705016) (lf 134704470204565) (lf 134704470204565)) (lf 9445818464107210014896)) (node (node (lf 1812127763) (lf 900825483422728208) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319140) (lf 6125057697579801018376) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9224371956932425629850) (lf 141304224768237)) (node (node (lf 7969822190145161576596) (lf 1134999473395925020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 17248559265) (lf 8707610878401625505806) (lf 17248559265) (lf 17248559265)) (lf 7852564549) (lf 3375385)) (node (node (lf 22542605918217) (lf 7822284277342989189172) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906463885) (lf 91270471270436) (lf 15906463885) (lf 15906463885)) (lf 9224444023324234301610) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3391829) (lf 90117) (lf 90117)) (node (lf 31338833174537) (lf 109963242962996) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513037) (lf 8707628904894762926116) (lf 15906513037) (lf 15906513037)) (lf 16175177963)) (node (node (lf 92919001325703) (lf 10200834072) (lf 92919001325703) (lf 92919001325703)) (node (lf 11476983951) (lf 9372081028500401651824) (lf 11476983951) (lf 11476983951)) (node (lf 9003002017000365523092) (lf 1153049060304551992) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7852679219)) (node (node (lf 7748434236364146507923) (lf 1135012667535654928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396146674166186006) (lf 6494001586253917896712) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 8389369941) (lf 1153060609606975724)) (node (node (lf 2080612379) (lf 12080021532) (lf 2080612379) (lf 2080612379)) (node (lf 1153027619828400288) (lf 8707691943194918322190) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 15638241477) (lf 3375389))) (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 128104447402149) (lf 131953878499386) (lf 128104447402149) (lf 128104447402149)) (node (lf 100949364644900102929432590) (lf 1153029267752779812) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735783)) (node (node (lf 5033287691) (lf 13423370312) (lf 5033287691) (lf 5033287691)) (node (lf 7583703057) (lf 14966620196) (lf 7583703057) (lf 7583703057)) (node (lf 2023635) (lf 1153052359644790852) (lf 2023635) (lf 2023635)) (lf 139104664576181)) (node (node (lf 117108257235091) (lf 1143997876691763224) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716973658265) (lf 1153049057083326472) (lf 101716973658265) (lf 101716973658265)) (lf 1826975) (lf 141304359002337)) (node (node (lf 1288081172555055126) (lf 1135023662652096540) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 15369674949) (lf 93468420816916) (lf 15369674949) (lf 15369674949)) (lf 16577798375) (lf 3211559))) (node (node (node (lf 11074117765) (lf 3342703) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 8855446067257749012544) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 107763548586026) (lf 53331750412305) (lf 53331750412305)) (lf 62129856716849)) (node (node (lf 9463480452) (lf 1080947480969019408) (lf 9463480452) (lf 9463480452)) (node (lf 1089973376486105250) (lf 15570985064) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 15101272277) (lf 17114783987)) (node (node (lf 253975) (lf 7600923333064909127704) (lf 253975) (lf 253975)) (node (lf 16845856939) (lf 90169349013516) (lf 16845856939) (lf 16845856939)) (lf 876645) (lf 3227907)) (node (node (lf 123158188531864) (lf 116558836432926) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259970569) (lf 1153029266679037972) (lf 57729259970569) (lf 57729259970569)) (lf 13282160193960214593576) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 7315218445) (lf 131955220676686) (lf 7315218445) (lf 7315218445)) (node (lf 132506252353737) (lf 8707746005082144538672) (lf 132506252353737) (lf 132506252353737)) (lf 141303419347177)) (node (node (lf 26939175854089) (lf 864783491727163408) (lf 26939175854089) (lf 26939175854089)) (node (lf 11363716797751741530132) (lf 6493893499862860808200) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1810643) (lf 16846315707)) (node (node (lf 101715631349911) (lf 139648178307096) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926222979120) (lf 114358605185036) (lf 175926222979120) (lf 175926222979120)) (lf 1990851) (lf 3162383)) (node (node (lf 1026913085091496068) (lf 8855364989270316662824) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8560262142083443769480) (lf 1044936279357980728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960523) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611341) (lf 97867541135396) (lf 15906611341) (lf 15906611341)) (lf 16980517101)) (node (node (lf 110512261111941) (lf 1597468) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040419471) (lf 950356287794053132) (lf 16040419471) (lf 16040419471)) (node (lf 729111) (lf 127557308317776) (lf 729111) (lf 729111)) (lf 16577880243)) (node (node (lf 46732801122323) (lf 13825064976) (lf 46732801122323) (lf 46732801122323)) (node (lf 1396180759026647062) (lf 93467615510536) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 1843421) (lf 1153060609204256988)) (node (node (lf 10671579275) (lf 1135009369000722460) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 8781587005880947834894) (lf 1630403) (lf 1630403)) (lf 15906676901) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 9372080998813587701818) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532717255) (lf 8560081975002093977638) (lf 131405532717255) (lf 131405532717255)) (lf 16175194319)) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 12953460905) (lf 792726998475997226) (lf 12953460905) (lf 12953460905)) (node (lf 1826967) (lf 1153055660595642472) (lf 1826967) (lf 1826967)) (lf 139104664330421)) (node (node (lf 117110136283269) (lf 7084306412609045069848) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532881048) (lf 720654015100207116) (lf 105565532881048) (lf 105565532881048)) (lf 1585320401457348696) (lf 141304358772929)) (node (node (lf 10805829787) (lf 17046683676) (lf 10805829787) (lf 10805829787)) (node (lf 5302198343) (lf 97866467393556) (lf 5302198343) (lf 5302198343)) (lf 16040911047) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 138551351017536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62127843385361) (lf 130853293113386) (lf 62127843385361) (lf 62127843385361)) (lf 62129454063665)) (node (node (lf 9961593089371192508422) (lf 86863432089616) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1482805) (lf 16376291444) (lf 1482805) (lf 1482805)) (lf 15101272217) (lf 8523849851)) (node (node (lf 10268893319) (lf 7600959361861928157208) (lf 10268893319) (lf 10268893319)) (node (lf 1581243) (lf 7231871351402665394188) (lf 1581243) (lf 1581243)) (lf 843811) (lf 3326211)) (node (node (lf 417827) (lf 138549069316126) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877768) (lf 792723705108496420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108474212521) (lf 3522875))) (node (node (node (lf 13745036271623) (lf 3359103) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315169293) (lf 9372081009808703979598) (lf 7315169293) (lf 7315169293)) (node (lf 1728707) (lf 8781713125362212110384) (lf 1728707) (lf 1728707)) (lf 141303419347121)) (node (node (lf 44531361882121) (lf 11274616848) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 7674512142180183867400) (lf 99517816152213) (lf 99517816152213)) (lf 1826971) (lf 14020088513050675347548)) (node (node (lf 119307280490633) (lf 1134993975837704220) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926222979120) (lf 134149814779916) (lf 175926222979120) (lf 175926222979120)) (lf 7315726437) (lf 3326223)) (node (node (lf 10847144904496058220550) (lf 9371954888128416448552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1925323) (lf 15839002732) (lf 1925323) (lf 1925323)) (lf 15906726091) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 105565599039546) (lf 57727112224777) (lf 57727112224777)) (node (lf 1062970472298791052) (lf 1153022670682914852) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 69826572574799)) (node (node (lf 900812293645844612) (lf 13087522846) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1958031) (lf 14161182740) (lf 1958031) (lf 1958031)) (node (lf 974871) (lf 129757942218856) (lf 974871) (lf 974871)) (lf 68727329415253)) (node (node (lf 46732801155093) (lf 1135039055815114768) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 8560117987306438590472) (lf 3825639449) (lf 3825639449)) (lf 2072797) (lf 1720444884563640414)) (node (node (lf 837756402512576650) (lf 12885426204) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11953940559313576148996) (lf 1062937482922655764) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9003074085041038983332) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 8855337980866691924032) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297806) (lf 8707691956389057855526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 17114718415)) (node (node (lf 13624500363) (lf 17046986878) (lf 13624500363) (lf 13624500363)) (node (lf 131954281685160) (lf 950360688256548912) (lf 131954281685160) (lf 131954281685160)) (lf 9076798002143725928598) (lf 1135041812513849524)) (node (node (lf 7822230218758660702340) (lf 7379508360984463310872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 81373255860236) (lf 1531963) (lf 1531963)) (lf 123709622460577) (lf 141303419248833)) (node (node (lf 106113677910169) (lf 98966650126366) (lf 106113677910169) (lf 106113677910169)) (node (lf 15503843527) (lf 1153022669609173012) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3195187))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1543626759) (lf 1543626759)) (node (lf 12550758539) (lf 9371900862525073948744) (lf 12550758539) (lf 12550758539)) (node (lf 14027448521) (lf 107763951239216) (lf 14027448521) (lf 14027448521)) (lf 132507192107241)) (node (node (lf 13892706443) (lf 109955994845200) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 140751649931332) (lf 29140480991253) (lf 29140480991253)) (lf 1007709) (lf 8523833403)) (node (node (lf 10330428896601853558792) (lf 8855364980474223640600) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2089153) (lf 8707628891700623392780) (lf 2089153) (lf 2089153)) (lf 1990885) (lf 3178761)) (node (node (lf 1466531) (lf 9371756729744811786280) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 11141382182) (lf 128106595131529) (lf 128106595131529)) (lf 8855486620552901755048) (lf 3440961))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468651) (lf 138552693194836) (lf 16040468651) (lf 16040468651)) (node (lf 64327135043605) (lf 134152364916786) (lf 64327135043605) (lf 64327135043605)) (lf 132506789224625)) (node (node (lf 10035389090457605734408) (lf 1135006070465789968) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025301) (lf 10738532360) (lf 134702591025301) (lf 134702591025301)) (lf 2056395) (lf 14020088513050675347548)) (node (node (lf 119309428007049) (lf 954855485616750620) (lf 119309428007049) (lf 119309428007049)) (node (lf 17248559289) (lf 936836692953399310) (lf 17248559289) (lf 17248559289)) (lf 7852630117) (lf 3178773)) (node (node (lf 1384489) (lf 7379535397975390371892) (lf 1384489) (lf 1384489)) (node (lf 14027415693) (lf 1071964474192019524) (lf 14027415693) (lf 14027415693)) (lf 16040943787) (lf 3490127)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 113262180548666) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028331806735) (lf 129753378816036) (lf 61028331806735) (lf 61028331806735)) (lf 13503584177088541540430)) (node (node (lf 1006739467) (lf 13087703092) (lf 1006739467) (lf 1006739467)) (node (lf 3288670225) (lf 1826976) (lf 3288670225) (lf 3288670225)) (node (lf 1777863) (lf 134156257230956) (lf 1777863) (lf 1777863)) (lf 13724936101522781798452)) (node (node (lf 83418980732527781374738436) (lf 756688302966538264) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737953542185) (lf 127552476479496) (lf 35737953542185) (lf 35737953542185)) (lf 778271) (lf 17249067247)) (node (node (lf 10478164980977407000588) (lf 1008919572671741980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369576645) (lf 90169885884436) (lf 15369576645) (lf 15369576645)) (lf 7449927751) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3211631) (lf 10000343173) (lf 10000343173)) (node (lf 128104447385737) (lf 8855365002464456196160) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 8707800042780114944038) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946257)) (node (node (lf 1946263563) (lf 810731499300257808) (lf 1946263563) (lf 1946263563)) (node (lf 102816485367955) (lf 14161428530) (lf 102816485367955) (lf 102816485367955)) (lf 5973385241) (lf 2023543)) (node (node (lf 2080579607) (lf 7084387477402337886232) (lf 2080579607) (lf 2080579607)) (node (lf 12550824107) (lf 1098966279404814348) (lf 12550824107) (lf 12550824107)) (lf 8302034753247350751392) (lf 1157564758318907584)) (node (node (lf 105563922088088) (lf 105563719991326) (lf 105563922088088) (lf 105563922088088)) (node (lf 1646665) (lf 130851816718356) (lf 1646665) (lf 1646665)) (lf 13282160193960349040680) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 3288686605) (lf 138551887888456) (lf 3288686605) (lf 3288686605)) (node (lf 132505178595529) (lf 130853695766576) (lf 132505178595529) (lf 132505178595529)) (lf 141303419363561)) (node (node (lf 927828394254614662) (lf 229392) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 6124949611188743929864) (lf 64325255864357) (lf 64325255864357)) (lf 614427) (lf 16980598971)) (node (node (lf 10330573028832560988168) (lf 131951596797976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114292383) (lf 7674638245168773726220) (lf 17114292383) (lf 17114292383)) (lf 1990887) (lf 3326217)) (node (node (lf 125906229469349) (lf 8265006128515753967656) (lf 125906229469349) (lf 125906229469349)) (node (lf 8560262142083443769540) (lf 936845490254381104) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925227) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 286736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1450127) (lf 138553498501216) (lf 1450127) (lf 1450127)) (node (lf 9003002018649834406084) (lf 129754720993336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 927847081589604368) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319124) (lf 6493992579054663139336) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1810525) (lf 139105067245805)) (node (node (lf 7969822186296669536392) (lf 1144006672784883740) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288670369) (lf 93468018163726) (lf 106115288670369) (lf 106115288670369)) (lf 7852564517) (lf 3408153)) (node (node (lf 57727112241189) (lf 8265006135112823734324) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906513093) (lf 8560036937906308562980) (lf 15906513093) (lf 15906513093)) (lf 1941613) (lf 3244369))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 8265069185507607035956) (lf 57728185999399) (lf 57728185999399)) (node (lf 15906611397) (lf 96768029491236) (lf 15906611397) (lf 15906611397)) (lf 16980484331)) (node (node (lf 110511187370119) (lf 10201096216) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040419495) (lf 139654889193596) (lf 16040419495) (lf 16040419495)) (node (lf 778329) (lf 127556503011396) (lf 778329) (lf 778329)) (lf 16577896691)) (node (node (lf 1220629) (lf 1144019866924613648) (lf 1220629) (lf 1220629)) (node (lf 1396180759429398566) (lf 91268592222216) (lf 1396180759429398566) (lf 1396180759429398566)) (lf 6241820701) (lf 1153060609606975708)) (node (node (lf 3959660571) (lf 1144013269854748700) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 114358739402766) (lf 565315) (lf 565315)) (lf 15638241445) (lf 3391773))) (node (node (node (lf 872488965) (lf 3162467) (lf 872488965) (lf 872488965)) (node (lf 101716705222823) (lf 9298239979323086733370) (lf 101716705222823) (lf 101716705222823)) (node (lf 100949364644899552838074382) (lf 1153035864822644772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192058063)) (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 792724799452741670) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728663) (lf 8781713142954398154832) (lf 1728663) (lf 1728663)) (lf 134706483601589)) (node (node (lf 99516071190661) (lf 6641539518842936737816) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288604825) (lf 8781713103371979554824) (lf 106115288604825) (lf 106115288604825)) (lf 1843297) (lf 141304359002305)) (node (node (lf 1288081172555055118) (lf 15033171996) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 14295801989) (lf 96766955749396) (lf 14295801989) (lf 14295801989)) (lf 15638257863) (lf 3227943))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 62127843434513) (lf 114360618450986) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761)) (node (node (lf 1171471) (lf 10200743952) (lf 1171471) (lf 1171471)) (node (lf 1089970077883973778) (lf 15839420524) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 14564368585) (lf 17114783975)) (node (node (lf 188423) (lf 7822284261949826400280) (lf 188423) (lf 188423)) (node (lf 102816351084699) (lf 8707601870102859120652) (lf 102816351084699) (lf 102816351084699)) (lf 876647) (lf 3252619)) (node (node (lf 303139) (lf 123155906297886) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8560226080294565445652) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404873) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 3288637453) (lf 9372026966613175435342) (lf 3288637453) (lf 3288637453)) (node (lf 1080987069898670280) (lf 8707800048277673082928) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507057856721)) (node (node (lf 44531361898505) (lf 900812289282998288) (lf 44531361898505) (lf 44531361898505)) (node (lf 101716973740197) (lf 78074452492296) (lf 101716973740197) (lf 101716973740197)) (lf 1810635) (lf 16846250171)) (node (node (lf 101715094462601) (lf 810734797835190300) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926222979120) (lf 127552744914956) (lf 175926222979120) (lf 175926222979120)) (lf 1990819) (lf 3211535)) (node (node (lf 8412526037914533249156) (lf 113260972589096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443753096) (lf 13154648132) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960491) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 57727649128485) (lf 131953475846196) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298791108) (lf 1153019372147982372) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16980484325)) (node (node (lf 110512261243017) (lf 10603487262) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368207) (lf 14161117196) (lf 1368207) (lf 1368207)) (node (lf 778263) (lf 129756331606096) (lf 778263) (lf 778263)) (lf 16846315699)) (node (node (lf 15944596496389) (lf 14227767312) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 96766150443016) (lf 1515577) (lf 1515577)) (lf 16980386013) (lf 2089087)) (node (node (lf 12550660251) (lf 927847081589604380) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 8781713106670514438158) (lf 1663171) (lf 1663171)) (lf 16443547845) (lf 3359007))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 7600959383852160712768) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813078204559) (lf 8707655927592038826022) (lf 113813078204559) (lf 113813078204559)) (lf 17114718443)) (node (node (lf 10403045515) (lf 16107724912) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 14161362986) (lf 16174686377) (lf 16174686377)) (node (lf 2023623) (lf 1153052362329145452) (lf 2023623) (lf 2023623)) (lf 134705544077493)) (node (node (lf 810731505810817156) (lf 7379454317788934766616) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 6493893502061884063756) (lf 101716906541208) (lf 101716906541208)) (lf 1585320401457348688) (lf 141304224686305)) (node (node (lf 88521357582479) (lf 6641584558137745408030) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 1153019371074240532) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123400) (lf 139650862661696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62128917192721) (lf 134151828045866) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992464)) (node (node (lf 9961593097067841052682) (lf 92361661317136) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 31339638579237) (lf 16376389748) (lf 31339638579237) (lf 31339638579237)) (lf 14564270233) (lf 8389615675)) (node (node (lf 711652314142883974) (lf 7822320290746845429784) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953542815) (lf 6494019602851450667020) (lf 12953542815) (lf 12953542815)) (lf 106994141370981130044981282) (lf 3350935)) (node (node (lf 1351843) (lf 139648580960286) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 828752502127525924) (lf 128106595147913) (lf 128106595147913)) (lf 132506789159081) (lf 3350935))) (node (node (node (lf 40134925950983) (lf 3383707) (lf 40134925950983) (lf 40134925950983)) (node (lf 11879669927) (lf 123159530176596) (lf 11879669927) (lf 11879669927)) (node (lf 1990867) (lf 101167015591986) (lf 1990867) (lf 1990867)) (lf 132507057660081)) (node (node (lf 44533509398541) (lf 864790088797028368) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573477) (lf 1153002877594271752) (lf 134702322573477) (lf 134702322573477)) (lf 1728715) (lf 1711436586065756268)) (node (node (lf 101715631349897) (lf 864783491727163420) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926222979120) (lf 17181016076) (lf 175926222979120) (lf 175926222979120)) (lf 7852597349) (lf 3375377)) (node (node (lf 11342766215) (lf 131952670539816) (lf 11342766215) (lf 11342766215)) (node (lf 1663115) (lf 15973220462) (lf 1663115) (lf 1663115)) (lf 15906726059) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 31339370061833) (lf 9298023806540972556346) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062970471896088716) (lf 107763145932836) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 13503584177088541573222)) (node (node (lf 900812294652502150) (lf 900812295390167080) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1071953479747289230) (lf 14966489108) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 103367511432038938879508502) (lf 130857453863016) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 64329148440629)) (node (node (lf 46732801187861) (lf 1144046255204073488) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 1153022668803866632) (lf 4362543145) (lf 4362543145)) (lf 794719) (lf 14093884496544902529118)) (node (node (lf 1279038238836817932) (lf 1144019866924613660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681115941660810297348) (lf 1071944682177413140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3342697) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 109964048269376) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125265038) (lf 127554489745446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762366017742)) (node (node (lf 7453250302387237781643) (lf 17047249022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 14161412144) (lf 1466419) (lf 1466419)) (lf 1777753) (lf 1103514964915290292)) (node (node (lf 954862087049461892) (lf 7600869289869380583448) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414197357163462682) (lf 792721504743063564) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 141302345441441) (lf 1157564759124345056)) (node (node (lf 123705863954585) (lf 7084387480700872769566) (lf 123705863954585) (lf 123705863954585)) (node (lf 13893165191) (lf 114359142055956) (lf 13893165191) (lf 13893165191)) (lf 62129454227529) (lf 3375413))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 15772115115) (lf 131954818023496) (lf 15772115115) (lf 15772115115)) (node (lf 15101206735) (lf 114361021104176) (lf 15101206735) (lf 15101206735)) (lf 141303419363565)) (node (node (lf 10671480967) (lf 113254932381712) (lf 10671480967) (lf 10671480967)) (node (lf 64324987412517) (lf 140753864646772) (lf 64324987412517) (lf 64324987412517)) (lf 761883) (lf 17114833147)) (node (node (lf 10330573011789929414664) (lf 113259898847256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114341535) (lf 6789194529629104635916) (lf 17114341535) (lf 17114341535)) (lf 1876163) (lf 3211529)) (node (node (lf 3557105701) (lf 102265856147496) (lf 3557105701) (lf 3557105701)) (node (lf 128107668971721) (lf 11409817642) (lf 128107668971721) (lf 128107668971721)) (lf 1049465172316979368) (lf 3473729))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450151) (lf 139652204838996) (lf 1450151) (lf 1450151)) (node (lf 102762089264516544363790356) (lf 17181327410) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419117745)) (node (node (lf 1204243) (lf 1144013269854748688) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 1044923083607834632) (lf 134702322458773) (lf 134702322458773)) (lf 1663131) (lf 1711436585663037532)) (node (node (lf 6789122479188201341064) (lf 1008898681950502940) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460897) (lf 1071944681774759950) (lf 12953460897) (lf 12953460897)) (lf 7315693637) (lf 3195157)) (node (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (node (lf 15906463941) (lf 1071984265401319528) (lf 15906463941) (lf 15906463941)) (lf 16846250155) (lf 3539279)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 97318121824421) (lf 9298086856935755857978) (lf 97318121824421) (lf 97318121824421)) (node (lf 100949364644900102929465414) (lf 130852890460196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787)) (node (node (lf 2885787659) (lf 13087752250) (lf 2885787659) (lf 2885787659)) (node (lf 7583703081) (lf 17181696160) (lf 7583703081) (lf 7583703081)) (node (lf 2023641) (lf 17181802604) (lf 2023641) (lf 2023641)) (lf 13724904574675183108148)) (node (node (lf 83418980840614172431630340) (lf 864774695634042904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 129751499767816) (lf 35737953542169) (lf 35737953542169)) (lf 1843423) (lf 17114783983)) (node (node (lf 1279072873654419468) (lf 13825064988) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13490495621) (lf 1153011674492731412) (lf 13490495621) (lf 13490495621)) (lf 7449927719) (lf 3309861))) (node (node (node (lf 11074084997) (lf 3244399) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222793) (lf 113262583201856) (lf 101716705222793) (lf 101716705222793)) (node (lf 62127843434569) (lf 96768432144426) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946225)) (node (node (lf 15944059559941) (lf 864774695634010128) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 14161477688) (lf 133603213615283) (lf 133603213615283)) (lf 6510288969) (lf 974963)) (node (node (lf 1677910023) (lf 102264782405656) (lf 1677910023) (lf 1677910023)) (node (lf 12550824091) (lf 140748226920460) (lf 12550824091) (lf 12550824091)) (lf 9445746397716005191840) (lf 1157563658807279808)) (node (node (lf 123156108132504) (lf 109961766567966) (lf 123156108132504) (lf 123156108132504)) (node (lf 57729796874309) (lf 134150351650836) (lf 57729796874309) (lf 57729796874309)) (lf 108807456308923179341512744) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 139651399532616) (lf 7315267627) (lf 7315267627)) (node (lf 15101206729) (lf 134152230699056) (lf 15101206729) (lf 15101206729)) (lf 132507192074449)) (node (node (lf 9346855575561) (lf 810734797835190288) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 6493884492663606050824) (lf 64325255864341) (lf 64325255864341)) (lf 1007643) (lf 17114816755)) (node (node (lf 10330573028832560971784) (lf 9298239960631389061144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2089119) (lf 8707655913298387664908) (lf 2089119) (lf 2089119)) (lf 1892547) (lf 3178765)) (node (node (lf 125906229436549) (lf 8855301938875533361192) (lf 125906229436549) (lf 125906229436549)) (node (lf 7969930299079227113608) (lf 1044931881311469616) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939) (lf 3178821))) (node (node (node (lf 79791760605869319544422404) (lf 1335312) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1958065) (lf 139653010145376) (lf 1958065) (lf 1958065)) (node (lf 8117540287063797563540) (lf 134152767569976) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107209818288)) (node (node (lf 10403094675) (lf 1008911876090232848) (lf 10403094675) (lf 10403094675)) (node (lf 1098977826827436180) (lf 90169080578056) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 6510321749) (lf 141304224719085)) (node (node (lf 7969822190145161576584) (lf 837768490630152220) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197695665) (lf 96766553096206) (lf 141300197695665) (lf 141300197695665)) (lf 6778560549) (lf 3424537)) (node (node (lf 31339370061863) (lf 105565196386356) (lf 31339370061863) (lf 31339370061863)) (node (lf 14027366541) (lf 1153012775078117412) (lf 14027366541) (lf 14027366541)) (lf 8389533805) (lf 3293521))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 113261777895476) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832672909) (lf 8560081973902582349860) (lf 14832672909) (lf 14832672909)) (lf 139104396091621)) (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400975) (lf 792708306778325000) (lf 1400975) (lf 1400975)) (node (lf 729159) (lf 129755526299716) (lf 729159) (lf 729159)) (lf 16846332147)) (node (node (lf 15944596496403) (lf 13422362640) (lf 15944596496403) (lf 15944596496403)) (node (lf 1396180759429398550) (lf 8560036922513145774088) (lf 1396180759429398550) (lf 1396180759429398550)) (lf 8389369885) (lf 1153060609606910172)) (node (node (lf 3959676955) (lf 864793387331960860) (lf 3959676955) (lf 3959676955)) (node (lf 614467) (lf 129751902421006) (lf 614467) (lf 614467)) (lf 16443613413) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 97318121824393) (lf 138550948364346) (lf 97318121824393) (lf 97318121824393)) (node (lf 131405666967751) (lf 1153049058962374692) (lf 131405666967751) (lf 131405666967751)) (lf 16175194343)) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 62126769446929) (lf 950356289538883622) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 1153051262549065832) (lf 1827015) (lf 1827015)) (lf 139104664461525)) (node (node (lf 117108257235077) (lf 86871619387416) (lf 117108257235077) (lf 117108257235077)) (node (lf 864792845361676440) (lf 1153052355618258952) (lf 864792845361676440) (lf 864792845361676440)) (lf 12986944728738600517712) (lf 141304358904033)) (node (node (lf 1288081172555022350) (lf 16107044892) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412670170696942895236) (lf 8560081965106489327636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3309863))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 9371954901322555981888) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 62128917192777) (lf 127554758180906) (lf 62128917192777) (lf 62128917192777)) (lf 62129722695729)) (node (node (lf 43432789811215) (lf 1134990677302771728) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929061900174174208146) (lf 15839518828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 14564368537) (lf 139654554599654)) (node (node (lf 10268893331) (lf 105563317338136) (lf 10268893331) (lf 10268893331)) (node (lf 138001260109995) (lf 6494001588452941152268) (lf 138001260109995) (lf 138001260109995)) (lf 942183) (lf 3285391)) (node (node (lf 319523) (lf 131951999451166) (lf 319523) (lf 319523)) (node (lf 99135164195684672269221896) (lf 8707800032884510294036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789404841) (lf 3440955))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315267621) (lf 138552290541646) (lf 7315267621) (lf 7315267621)) (node (lf 696403) (lf 9003056039848619868208) (lf 696403) (lf 696403)) (lf 132507057856689)) (node (node (lf 44533509398543) (lf 927833887449874448) (lf 44533509398543) (lf 44533509398543)) (node (lf 101716973740181) (lf 8707502788712033533960) (lf 101716973740181) (lf 101716973740181)) (lf 2056413) (lf 9372081034555501134010)) (node (node (lf 88520954912905) (lf 864777994168942620) (lf 88520954912905) (lf 88520954912905)) (node (lf 21475369016) (lf 129751768203276) (lf 21475369016) (lf 21475369016)) (lf 8929278100447367282850) (lf 3244303)) (node (node (lf 1026919682161262724) (lf 123156577386536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12175328513094792527882) (lf 13959954512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040960235) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 31338833158153) (lf 138550545711156) (lf 31338833158153) (lf 31338833158153)) (node (lf 990906280788394124) (lf 101166076067876) (lf 990906280788394124) (lf 990906280788394124)) (lf 1135039063399416036)) (node (node (lf 756688309476966532) (lf 10940039198) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1958055) (lf 14966423564) (lf 1958055) (lf 1958055)) (node (lf 974919) (lf 130855843250256) (lf 974919) (lf 974919)) (lf 9224480056519836713138)) (node (node (lf 29139004497941) (lf 15033171984) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 8560081958509419560968) (lf 4362543157) (lf 4362543157)) (lf 1810645) (lf 1720444884832141406)) (node (node (lf 12550627475) (lf 954868679756480540) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 10738630676) (lf 1613893) (lf 1613893)) (lf 16443547813) (lf 3408159))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 7822320312737077985344) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125297862) (lf 101166210285606) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718439)) (node (node (lf 11476787339) (lf 16913031292) (lf 11476787339) (lf 11476787339)) (node (lf 16174817457) (lf 14966669354) (lf 16174817457) (lf 16174817457)) (node (lf 1630359) (lf 1153055660864077932) (lf 1630359) (lf 1630359)) (lf 1135041812513980628)) (node (node (lf 954846693886673028) (lf 92369177608216) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532782744) (lf 78074720927756) (lf 105565532782744) (lf 105565532782744)) (lf 1585320401457315920) (lf 141304224686273)) (node (node (lf 10805829775) (lf 8264898036627138740254) (lf 10805829775) (lf 10805829775)) (node (lf 15503794375) (lf 101165002326036) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3506545) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 113263120072776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12396716465226540187664) (lf 17181261866) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 13577312605488510795824)) (node (node (lf 9961593097067841052678) (lf 98959536390160) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339638579221) (lf 2097363) (lf 31339638579221) (lf 31339638579221)) (lf 778333) (lf 8523833459)) (node (node (lf 1253401) (lf 8855337958876459368472) (lf 1253401) (lf 1253401)) (node (lf 17114341563) (lf 6789167508031340363788) (lf 17114341563) (lf 17114341563)) (lf 1892581) (lf 3514795)) (node (node (lf 1368227) (lf 8264952085320225423400) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 11007164452) (lf 128107132035269) (lf 128107132035269)) (lf 1080992019110461640) (lf 3375425))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 1450155) (lf 131955623329876) (lf 1450155) (lf 1450155)) (node (lf 1728659) (lf 1153022671622438962) (lf 1728659) (lf 1728659)) (lf 141303419314385)) (node (node (lf 44533509398537) (lf 1008905279020367888) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973625493) (lf 738678308946083848) (lf 101716973625493) (lf 101716973625493)) (lf 2056403) (lf 1711436586065756252)) (node (node (lf 119307817394313) (lf 900812289282998300) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526449) (lf 8707529813608332689422) (lf 12953526449) (lf 12953526449)) (lf 7047258181) (lf 3408145)) (node (node (lf 15503532199) (lf 138549740404776) (lf 15503532199) (lf 15503532199)) (node (lf 13893197963) (lf 16375873652) (lf 13893197963) (lf 13893197963)) (lf 16846282987) (lf 3359055)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 109963645616186) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472298741900) (lf 114360215797796) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 13503521126143666995278)) (node (node (lf 900812294652502148) (lf 1008898686447255592) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1450033) (lf 140751649538068) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 17181769832) (lf 1777875) (lf 1777875)) (lf 68727329169461)) (node (node (lf 46732801122309) (lf 16912449552) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362543129) (lf 107761266884616) (lf 4362543129) (lf 4362543129)) (lf 778319) (lf 17249067259)) (node (node (lf 1279072873654468628) (lf 954873077803057180) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953940565910645915652) (lf 1098966279941685268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7047274535) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 7822347334334842257472) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 129753513033766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1974385)) (node (node (lf 1155085) (lf 83564762955792) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 14966718512) (lf 3959857203) (lf 3959857203)) (lf 6510288981) (lf 9298262528114529304756)) (node (node (lf 954862087250813060) (lf 8855247886883911794712) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1414197357163397146) (lf 10738565132) (lf 1414197357163397146) (lf 1414197357163397146)) (lf 141302345375905) (lf 1157564759124345024)) (node (node (lf 123708011454623) (lf 102265185058846) (lf 123708011454623) (lf 123708011454623)) (node (lf 15503777927) (lf 127553281785876) (lf 15503777927) (lf 15503777927)) (lf 62129453998121) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 1053944578863022218) (lf 9298239987019668127816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174948559) (lf 127555160834096) (lf 16174948559) (lf 16174948559)) (lf 132507192107217)) (node (node (lf 13892706439) (lf 123151744991248) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 5239505895649074839560) (lf 64324987412501) (lf 64324987412501)) (lf 680011) (lf 16980599027)) (node (node (lf 10330573028832560988180) (lf 116558433779736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1532063) (lf 96766418878476) (lf 1532063) (lf 1532063)) (lf 1876131) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 7379562412976084877352) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 119311039013001) (lf 828759099197292592) (lf 119311039013001) (lf 119311039013001)) (lf 1080992019110232232) (lf 3506497))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879637135) (lf 9372081013107238862932) (lf 11879637135) (lf 11879637135)) (node (lf 102762974726248130400632852) (lf 114361557975096) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445818464107210014928)) (node (node (lf 3422724115) (lf 12482723856) (lf 3422724115) (lf 3422724115)) (node (lf 828761849185206420) (lf 1071944681372106760) (lf 828761849185206420) (lf 828761849185206420)) (lf 2056347) (lf 141304224768245)) (node (node (lf 7969714099905612644488) (lf 11274616860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 17248559281) (lf 90169483231246) (lf 17248559281) (lf 17248559281)) (lf 7315693605) (lf 3277077)) (node (node (lf 31338833174565) (lf 9297996781644673400884) (lf 31338833174565) (lf 31338833174565)) (node (lf 13624713357) (lf 6494001601647080685604) (lf 13624713357) (lf 13624713357)) (lf 15772246187) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 116560715481146) (lf 101716168335525) (lf 101716168335525)) (node (lf 100948774286038799349235726) (lf 134151425392676) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192090831)) (node (node (lf 5033271307) (lf 12886237248) (lf 5033271307) (lf 5033271307)) (node (lf 4362477585) (lf 792723699941113892) (lf 4362477585) (lf 4362477585)) (node (lf 1777815) (lf 17181818990) (lf 1777815) (lf 1777815)) (lf 13724936101521842143284)) (node (node (lf 83418980840616371454885892) (lf 927825091356753944) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115288703145) (lf 17180983304) (lf 106115288703145) (lf 106115288703145)) (lf 1827023) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 1135020364117164060) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 7674593213570546450452) (lf 125908377215173) (lf 125908377215173)) (lf 6912794663) (lf 3326245))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 128105521225897) (lf 9298086860234290741312) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535523123217) (lf 8707655929791062081578) (lf 44535523123217) (lf 44535523123217)) (lf 62129856913489)) (node (node (lf 1946296333) (lf 900803493189845008) (lf 1946296333) (lf 1946296333)) (node (lf 133602810945683) (lf 14161576004) (lf 133602810945683) (lf 133602810945683)) (lf 6510288921) (lf 1040503)) (node (node (lf 204823) (lf 9297996766251510611992) (lf 204823) (lf 204823)) (node (lf 16845856947) (lf 6272631652368769122316) (lf 16845856947) (lf 16845856947)) (lf 9445746397716005126304) (lf 3162371)) (node (node (lf 1008911880453079192) (lf 113260301500446) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 44535120437257) (lf 17181081620) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 2885984269) (lf 116562057658446) (lf 2885984269) (lf 2885984269)) (node (lf 16174948553) (lf 17181311024) (lf 16174948553) (lf 16174948553)) (lf 141303419363537)) (node (node (lf 26939175854093) (lf 864777994168942608) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987297813) (lf 76974940848136) (lf 64324987297813) (lf 64324987297813)) (lf 104576584825608356753915930) (lf 17114816747)) (node (node (lf 84122774184073) (lf 9372026936926361485336) (lf 84122774184073) (lf 84122774184073)) (node (lf 139650863153310) (lf 101164465455116) (lf 139650863153310) (lf 139650863153310)) (lf 1990891) (lf 3195149)) (node (node (lf 810740302977712260) (lf 105564391079976) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8560226109437932765320) (lf 11946688562) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742795) (lf 3195205))) (node (node (node (lf 79791760605869320014209030) (lf 548880) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 16040468623) (lf 138554572243056) (lf 16040468623) (lf 16040468623)) (node (lf 9003002018649834406036) (lf 17181376568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445818464106941382832)) (node (node (lf 12013707411) (lf 1080969471201902608) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 8560027915313891016712) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8389402717) (lf 141304224653533)) (node (node (lf 7969822190145161560200) (lf 864790088797028380) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197695649) (lf 7674638246268285353998) (lf 141300197695649) (lf 141300197695649)) (lf 15906709733) (lf 3490073)) (node (node (lf 26940786663433) (lf 7600959377255090946100) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906611409) (lf 6494019616045590200356) (lf 15906611409) (lf 15906611409)) (lf 13429788193594314408036) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p25202 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60c6d7c51b1b5d11fe355847e9bf706441f684f8996f146c65b4df984362c023c2c81b10c21e140cc4df7808e078a6f2c8571bc9201e41088068fdf21b43f7415d8072030a0a9c15d0916054a6fac72d08c537ce26e84d3032d37c61838def85ae065a6f6c1571bd736943e94d8b88d2362a697c4691a5d37a602280c2909721344254de78a261c0223dc39f08f537963e9836c9b9312ec6e4447f88d2144423f4de38a261c1a40fc81f10421f5c1b64de188d211fa6efcd7b02ad334628c8cd09aa714646a94ddd830a36e26edc5110e1137661f484f89ac3145427f86cb1ac1375e3c4882110cd334666881a29bab34dc1b447bd860e0cd43de87c590c21f123ddc86d0f75202e436880b0929374e36186c50acd374626e8d5688c7147423184c90a711f663ed87d890e721cc3f8c84d0fe1373e038815a9b9b1aac28887049b970a9c1b64dc98222055a6d1c51b1b4535863878d610a5537163988dc49b8f1c8c6e2c50d0a7911fe094847e9b8711b427c4dc18b4e174a6dfccb5004136f636b87049b77142c23085389b73043c0cb4db780e205526dac6010db21c026d9c58503c1368e3658da3196d36c625e84490a5135c6436886b1aad35562808d548f1b1f3c3eb886d10421e3440f8d710345348e2348d229b5f355409d882303461e5e3ed87969b5b2f845f782db179d36ae18387bf90ae1efa6d4c501097e35540ab8da7903a369642b877c9b47127c6ab485f90c2217c3784da18da635426cfc50d1b3b1b6c3824d9b8f9e1f5c43688210f1a207c0d184d50a5535466a88d569a6f34dc4354d998f9e0d926b4cd690f19365e36f86dd0acd365623686dd0d1d364e2bf85d29b2321b43c68cc69b1f11a4287847e9b1b11a423f4d8b873211ea6c4c4ff0a2a1f3c40c885d06d214b432486f09b0f15fc3074d8588d211ea6c1c821103d360609f81569aff06140cb4d7d832e35ee69d877a9af3060c09d8d310345334e6698156812f04ec6a54095812a002404b4d778a1a1c126bac78d10da35ce3e783689a2316842bf8d109ae3122c295462f856e31d2316c62d0c5e159a314c6290e3d35062338d409adf160435b4795856e1e540bf88210f9135b636686ee8c47187431185669ad7145465e881910da1e3465b4d438a32350a6b4c86d1031350e295881910da1e344358d429acf141c6a34d65856e05fa401c4bb08ce200a6b1c367103e20843eb4d619032357e436886a9abb1b6c6adc5130c161c1a6acc6cb1aaf146435f870e9aab12fc2954d538e1e3546435886d0f9e0d9a6a7c1870d9a146c0a182b7066a1f14430878f0345351e35f8d469a9b218442f4d4b8a36061c0d14d4990c611dc402c8571009351e28c86cb1a6a1c3c6a2c85f10c221ba401c47702ae200c430877a9a87068c249870e9a8311dc40288570f0e065a69fc6ef0a56337e66f885e9a7b20843ca4d3b90c21e1269cccc706ce1e3469bc86d0f9d34d636586ee9a67060c6638d31832e1e34436878299f7147467d4d2f8a1e0e6423e47a180f616be3d088590ea516b62d785ad096501960e785af00c91dfe410877e9a5b169c6894d2b8bda02a412b4d29816213e2693c6670afe169c11485d09a4b16343584d238a1211fa1cbc385072d34861fb84f88fcb205c3f2479990561e6268fc3f9081613e268ec3af07c5346e07f8d19808204b268bc3b1004134561c28473072932ce0e98cb29a2715fc2e84d118ca6174a032c06503e1343e3d7883190aa20c2686c191031e00823afc85b0ebd342e28987048e7f1cfc00347418e82001a684c58b0c1d341e32085ba90a7341c1544781870a15e423983968ea310141fa84f88e171d443c047038e06139c38547478fc620fc429469d8fc61d1c429869c99fb073467e482b90b21e823d2c1cd009616440f247458e8a1e923a6c54d0e9a20aa2f5c5e90bd613e2683c7a110b21eb2682c1cd0d12163c0f3800d05891eae42d87aa8f670e240258591074d105e42d87b28823105c27284109a071d843f0c8550fc1340634482c699ff0734025859103c517de2fb80b304ad33f62c78689058e00340f34cfb8a12130c29d4cf9839201540f54cf78eda33d6436878c99e7271c48880c714c533c617686b4995f23c44868697122d32ae6578caa99df23c449c8071140532c6028859703d532be65786391961176634485810d5d175e2ec854f0bad33b628e8469098612ca675c20103ea2bfa66dc51d08aa0fa421846e58a3e336a371c0a9018517be2f7863487cb1b94371856687bf0f9424d83de8be31c6439d45ef8be217bc27c4ce9899a05ea673c4cd02f9339640d85c390c2200a2e0c5c30a821702671c18b016933863c28cdf90c2206a3f9c3ef086d1d3e3a787f2891b124c246870e99bb147c1d683e908a610c266dc3ad086911661d6851d08b210c266cc51d08ba142c29c4cd78db61c2266ac3e90819334e3c6886d0ef13346387849f8f2a208443a417f830a0cd20bac17f093e05d2667c7df10b61fe2666c5950bca185a665c5810b9d3326302860d0acd331e28d8183196d331618782b7060d330e09f811302b1330615b82e2997f226c44c8566899f18fc31d8c92890b119c24284cf08ed32f628a84b709fa14aa65cccb919770c5c18989fc9973251c1878938996f050c0d14527897e149a65ac0a7015613e2659c0ff0589) (q (ReplayFast.packedGroup 6 0x4fc41f4ee38016024275ecebd0f05001e05c83930fce001a770c04301853b7e05780209dbb15fc3814edb8d96352276cc54d0fb93b5e2f68d089dab33846aa4ed39cd6108a768c31310053b3e18981569d9b395c40c4ecb88ae10ca764c38d09f13b1e18f824c9d8b13f42944ec39ad232f2760c49f0e253afe34b8d6c9d7b33d47444ebb997a3ae60c388191d6f33d465b4dd18f821efc69e88711ba13ad60c386d31a853ace2c58eb18086079a045c087011600822e5c5c90b96159a757c8110fca0e4a742c0c71d0a1082756c0c703413aae0f185a71d5300240f847f58fce1e7a38fc71f0c221fd42114ea78c261b2c6af87109d4b060c0d14ea3877212ca750c115177d391e0a18e468feb1fd43cb81a49d173a2c0d04e9f876a035c66d4e9d8ab61ac274dcd830a553a6634386b09d2f02940614e95875a10ba749cd830a591806303860081ab0e9c2c4841281a3034406a80209bcb115c1f48de499ab115c66a4e919ad214a2747c6130e21176617b85d905fd3a360a4817c9d17124420f4e89830e32da743c613084610842488e8589b60682741c6130e2a123c2114e8180ba091a42dc39910b539fe28c813f0d7e1fac43a87149cfb0fa4315842e9cf71074439c8730e2939e670f83c68bbf177c6bc4e778a06044c34b84769ceb12440ad4e73807e0242738c0b7082939be0488e6d802a04b2735c7f10f2539a671184f89ccf00fc01c84109ccb13cc209840d008a0e9a731c0a51bd1398602080c29cbf0fac2b34e5d89b21c5272dc1a31cb313743874e5799ea357c6e8cdd1196d2136261884c9cab00640964e538072103a728c55b0d5d393e00980909c9b0fb42074e4b8b76203c4174e498b0e183a722c3eb09f138f66c583991c79379631584329b73206467a81a0909f137c43a474f883a19343a7884e9b631b2c3874da98d56120a35cc3e9085d1ace35c85530d65366e26d841e99cb14a467284769af31d244084ceb8a0e35b23b9c73f0ee5330e025859103cd32c636a871e8c47188c38f486d8a023912430c3f109f1216e1d683da90b304146c74857807600fc23e485580be12ca426c5090a71210e18e8de4907f14546d448398a2a366a41bc51b1af11e3628a878c906b141c6dc4829861e3302413c4bb1985209628a8db0904315d41cb47db83fe33aa297c2071961069628d81a48a2f145429742b983960ae20f5c1c703d509460e4825087270e141c94395870a0e5220fc517083d11de23384768a5b1454296470f8a321c3a0d0c51b0341069e28d81a68e23146438847158a321c52212c5170849108e28b8422883b145c20e44218a2e10820ebc1c503ad1f2e3ed87ca89bf208426f47eb90421faa3c4c8210f111d0e42a87428eaf21543ab480f90b6203a3a5c85b0e951d0642d87408fbf216c3ef477590b61dd23cdc85b0f35205e42d88368ee321343b847ed90ae1fb23dbc8570f6d2036430880c8f8721b43e147cd8f9a210a40ac7cd10691ffe3e687fe8fcf1f343f347fd902e1ff23b4c8170ed11d6640b87588eef20fc3bb454d90b215321f3c85907cd1cfe42c873e9027216441c476390b21d8a2a6c8250a992046414854c901f209c2a644df902a137a406c81309bd125640884948fdb203424a47eb901e12521f3c7eb07cd1d2e3f683e6800f1d2c00347438e86001a723c6d3030e33420d1c51b0345391625f85298a2a14a2721c019058d362e262850f1b151c4e28c871288f7144423d4dc78a42371a6e2c51d1b891e0601a87809a03074c6804cfd85da33f2682c2ed1a091fce28f87f283cf07340f341e5839a07921d3c389074d1a3e236868e820711bc08141e1839a07820f1c1cd03c5077e0e681de83e3073c0f8453f8a3a14fa29ec51d0a7914ee28e853a8a73147429c448388d2120a23ec46908f9120623484808863147c21843b987160ee212bc1d104ad10ce28f8432885f147c21744358a3e10d221bc51f086d1c7e290871e858f074c16342c983a60b22162c1d305890b060e982c08587074c16141b18a4606c271ac4c91c6936563618d949a57074469545f783a217da66cc4c919b1149e25f851502b6369c2934e4187d2104a71fc039011d38f637e841088f711a4353847a8c471a9c35086228c0318046e94e3b85ba0b7c6074e398f8a1e3a71bc069071e0f726a4c6971a9138d628e850b08ba14ea6d1c5071afd350634b8d409093060c6d147e990921fa26a4c4670a0e3522719c80710cd36ee28e8dba9c63060c0cb4e2f8b0a174a716c6cb0a0e1bba69fc5151a7d352637781151a91355628a8d549a83141c6a0452b8a2a14aa715c3e91c53142c22a840c9c4f146c09d81a29c4b14140888d7e9b6707346d943659a6e0d92711c6d90dae159a710c4e909ee1c2270fc8570fd138766d381529c33181c70c4e1b904635fc3c5c7db0f1537d62868df49c3318042b346298e421b543144e178a3a1434396853c90d721b428c886b0e1d18a629086289c2b1b4c6ab4e138a021b4c0c28d439a863846245848919a1383e3698d6488ff131c23f447588ce11d2706c5230a1a132c0da853c9bcb043c6f6836c8efb37943be4e0b8a3a06ec29e4e098222200a703cd3b0fa138161d583ca9093215c4244e03839a0be2700c115032d37de17c8df705f5350608a8d408e93001c40b87489bff0c541b54dfd8a02) (ReplayFast.packedGroup 6 0xecc2174e698a2639a2789c3d30b0600fc1d34efb897a10ec2944807897a201a618c4bd0a2d30462808d630a552c4e5ab8c0504d63162581c2c905f92bfe5818c1117f6080c57f4b03960607dc1078b0696072c4c0fc8c3095f3003c00d80c2904f209c106820104322be2413c827042607ec5814ef99df2317a413c82715f53be6610826516d93bde2c782f10d693b966238c1904b2315a768cc1916ca099462b4ec38a2618343834d7d9afa3082760cc1704be2d8a73bc2ff01fe0b22697ce771a5e2d441308b429a5f098c6974e7796ce306c12f8c489c6f162c3814e33801600640974e0f801200540974e098ca6344a6f8c167011d377e01e8dab8b16078a672c4b719c9367e22a85389afb2db46bcc25f189d35860dc8dc49a63163c0f04d2f84d630025fbc04303bd0cb604f832c907f32d47304827840e2fda401c983056e26223dfc23303bd0c1618289b2828b04fc25f81448e2b32d431180c28e03162c0f04527808204d20cec509098614f20cac19509aa0672192c325063e149c49c46a78a22181c3538700875b17341d64527827e1c543df809f064a0c7c186898311e2140441f8803020a209c2934cd3839e07341244ba9808e120a5ccc047009611f242dcecd0a55178e38385e30e09209e3608cee900f13fc2944803887211342248443141a280c50385cd098a216a38ac3710e291fd63c987f10f22146c06383ab0fda135c20f47cb89b2107238ac09f0986142429e87330e563714192831f061a24e45078a11141a04fc35f8715098238d450147158d9633ec49c8e3508aa33bc503815b0c261de46af87148f73130c28487b50d1232cc3dc47c78b0e1ac23e0c4c30a121e266c287891b191efe18f8a0a8f731ac42c6847c8f6b36346c280ff0f130124096477f9d82331a385c1ef0b611bae1f780208d83131469746bd8ab2173a311c041008a11f22f1c6d50c02188a09bc57f0491027e09b8325063e027c49c45df8286060c76181a289bf13cc206409f813e04dc18f8a0b026e0c7c09f8a09061a3ba44c14485801a0b121c8c55f0d690c0e1b88e3282831cbc6ad4137828204dc4d041578d7e358209bc30302820c9409b8325124213f425b830d027e055a182c2b7136d0c0e0a0809f13490b8e3fa839282830c9417181371dca0c940a0819f1e0e0b8c280813703060c344ab84b70606258c69883251d120d3c49e430383061afc663878f0f2234ec2e187bf1be211da171c325026e05040c1819f013e25645368f070a0a12ec6be8ece82830b8c1928137013e0c3409f830306fe20fc09f8a6d0a0a372476881410ef629ec3488d3b1bba28842898d9c86073c4c1928137171d0b8e19280bd86a2249a003c0bd000d066e2de807b02b31d644194145821e14046ef8ddc813f0dc404f41418a0a200a09bc1371342044c4904137821e04544ab409f9e260c9418f809f026e0df439587310e6605040a28a09021e2e3a0a2c111171d050635989a1130626ac4d489a70976044c35f86971cee1b2c2818ba9100220146af88630e2a18f43754137863e0c94789809f061a04dc4d08983027e05043488697135214346ce8ef7131226645cc82b713561afc18387c10efe209c03888da8283236c09f89a11306044c25d8467028a266403881590ef21dec38587ef0b86121423b84fb09a214fc21c8455133a0eac24a841f0d7e031c0a041459342260c08986c0828326ac1aa8968826f0c7c1928f13013e04dc35e8a08826f0c7c1928f130606027a051c18319a5027e4ab89391242027c05181370d221a5c6cf8960826f248449c8957022a14140a08dc5096a0d3423b8137124d0506490893912ae04542ef40a39272255c08a87310d66258434b8bbc813f24e408a830d127a027c39587311b56258c34b8efa813f24f415b8185022a14142338883110a0c3405186910d2e1a5434c89610a1a371477b84b512a22e644b185190d7e383c36987cb0f8e1f2426f887710121efc3c4871508ea0c14183819b0b3a178c1c88141028a027c6bc40a3927a0adc08a850505c61ed43dc87c3100e383c23b8963096a0d546e280a29983383c3e2886f1c292e6636a87048d833bdc27d88028d7b043c5cc45df8d662e5a1d4c50b1df10c0e0888b9885c3141409f8e08822f0ea471b40a388ce3c1c4428883127a249c4b082b7030e146c28186970d9a0cd43e387c90f861edc3df8d3d09be217466082e106060c1c0d086f3022e042c35e86c1014601542bb85de9e270c9418f81309e1b3c3478a8f1318793c5612c826516a13c4e12f8b569e1b30147868c009e2309641338c489e1f098462c4f0d84b62d0a07dc0fb02993c2e0238e278b1e079a669c13b19a6389a784c4d30a553c1e0a1813f124d3c162d285a309653c0e4ab84bf14d93c0631884329dbb160476e4eff994231d416a8c209dfb162c0f3415782ae369c2954e3386e62fc269ace331a6936ae5078dab12c13bee6608e151abe1ed277cc4610a7d3bde264853c9b572a145138e15027e0adc35f8dab10e13bd60c2850703313bce5958ae101d22dc21d6c3ad08b60f8a778c44d0a5938c62808e309ddf043c41f4eed8d521c0a775c18503313b3e0878ece9ccb37d428684610c1639946ad4d918c16335209bcd91100104c609b800d02613ba6088883e9dcf036466e4ed1827e1a5c7684ee5861a))) (q (q (ReplayFast.packedGroup 6 0x3342749ce9310e940ee72484148b1b16342064d9b8fde33d406381a7034a12446cd502b864640aa764c46b1d9140e622685169f7b3ef440c5037888628b281ad03511f2113451950358892111c47f50338c16117c206503188da1ad23f1c3e908651dde3bb87e29fcb11bc23682c8886f0fa47f28436a05f1b34816c5fd0de13e360f68f8ca05702346744ecb87d23b2a6ecc51f1bb10e961d2847c88b70fa422d4e87818e3a1a814cd1f0e11409e20183f9085d3e760698f9ca04b16f41c98efb8fbe20ba742c0c71d0a1244211445387d2114c74a4dc38ace0f946e14e8b818e3a2a73cc43b1cf23bea7f6c3231fd936fe252814b1b7d408e0f4861105294086309898ca03f1b543908d5aa03b044423b501b84c22f5280ccd53202f400c1b34f6d80923db280ac2a106d1404e2238516a023144c804500f8f9a1ea2806ce9b0fad402e02381dea013182c66b500799921c227c7c1211f1d40160a181a6a0071f4469d8df2a0031e341b34fff8d56348a7fec6911a453fee0ff8f369ff31aac6c54ddb8d56376a030c06103e13fde2c485871b093fd6020812e9dab3b5477a4ff38ab2183a6d7c4ff1b5d38e671c83369fe30da470381989f1f063c7c740d581aa103a7f7c4d103313fb6044812502e921462a688509fab0ad419a46ad9faa06921d1c6ad0746120a7f5c7d906d13fa628584610a753f9e14c829f054223a26bac29f06d1215e05f819887430a841b6404d8742215c3118b990099068e6ba81a29fcb128427c4f838a1611547c186b88dd70a9c06386ea9fc7115429d4fe1899614ea7efc3a317f539e673c881c9a4b1acc27984e71d320e8c2c3840c92a713fc295494b847e175a460c727075122fe45f84450896252a45fc8bf087a23024a7c94f12a610fc4614427884e12ca432c47d1a4a3632425c84b10c90eb604683ac9fbb1aa435185669fb71d143b04d238986348a68bc38b1a2d3f663b680f09faf1d7c3aa4fd599ee03c27e9c25918413f46348830d05f53f3e2bf85ce882f14bc02887a085731e8c20b82b88c031b5439086010c513f3635486a30c593a762a78e9c9f9716b40f84fc98aaa15742e84fc78aba158c3638f909f8b15542ae85ce9f873c142e74fc184663e9a7dfc281048d3ef66af87129f77076417f4fb987b2175a7dbc0471df939de73b82f89f6b15442a986e68d631a14358854f0d8d3ece2f682569f630aac1c14faf8d0e1b9a7d6c5510abe1ac220fc0c7083d3eae02c808e9f5315442af86ae9f4f163c7a94fa5893213e21d8c3b107c53e8e74d886683cb163c0f24fa18b0e1aba7cfc6d50e0d3e7606b80209d033a041274f8999be35b2740ce8101211806300870688b7116c7c44f9b844e3e6602e8092872315441c84f978b1e1c2263bcc7717c13e565f58c9d0a6e323263bcc770a6e31fa7c9c2570aa2079a7c8c38b08d612ca7c7c2bb0207051c0814f8d8296019a7c5cc5318ba11cc5d2408180b200e4049407f80fe00040404f898c563a527c3c2ff05ee1a2416447f381a61fca7c2c08d064605d27c1c49b0a753c76280885a9d9f04fc7674e658e5a39926f8c03b1be1339627e8ce49e1f0b7478e43e784b23c3a1c3c38707cd1d2e1c3874a9edb16347b64e098b4238226cfc50b1b3d1efe01e87be904300c44104f6f89863dba6b0c4cb1ac13c2e17a8f0a88f7131423d4f818db637323e5c6130f961c427b2c6cb1a851bae6ba81a4886b10d421983b50dd535267b282fe9a83350426e8d489eff063429186db0a2613e27becc7b19360b6c60d4e2987120e347144bfb898614246c24b0f8a1614f2583c3890ac61554263847d1b0a04a435848278466078a3edc827161e1f6c5fd820b160d3b067608c449ef71c3c24981a29ef3004400e80c29eef0d0427c4c2b8db61c1a603c389071a144c3058414961f209c5878c0703f230aa3c2c4fd0f0a3b127bac2351bed3dce11a8f549bbb21b46708ddc9ee304542828d328fd302a412b4651887a38143f486509edf142423e4f6d88f20e9a37ac2a31ed91bb637684d30de93db62fe864e9ed7132c6e34d698a5a35a40d24ecd9d9a14b27b4c4d309ba36ba7b3c2ff0b0e3d9617b86890d5d3c8e54e8f231ea23d6c5668aa3956e2a8c5574acd869634aa560c6270c42159a54aca95159a11cc5604a9d953a3c8a7b1c26d0b613d86147824c9ebf074c0e8834886171afc185452f838e14ba7aec05d011d2a8e12c8aa29eb72b1c55b826715453d660218daa9eaf08b433d4f558b0a3d4e02181e29e9b16147a64f51951e3d3e5518265156d3d3611d8f43807a078a117c22f1e853d2e13783488f3b1e743ac80769e93090433982b29e8f0f640494f4580ba016414a4f438b4e3d0602e81f0953b0dd41bb8a9c999b106c6664f3f8076024a79ec0dd009e01da723c6bf1c8d1386270849905d60bb46c647998f323cc279dc1ef048d3ce627e8eb49e6f01447964f358c823cce2ca85bc9e6301547964f2f80aa07aa796c59d03d53cae05280da9e5301542cb81ea9e4f110c22689e29d8b12dc7624f258f0a14b2791ca9b0a3a148c0e04f21902a1ea278fc05901b53746265853c8617050c6e8830a9e3b0b6460f4d0380620e4c68180c09e3701ec3f3875a9e331b342838183196e1e3c69d87c51a9a066419b82630de53c5e25e8a549e2b1a2416246258c4a) (ReplayFast.packedGroup 6 0x17862e085b9040a16545e9827917d915363418575070a17840e4882d0a9a165413e8bec9a2b00d468a50d38a1e2ea20b2cc730185023e02d8165011d427e2cb8055213d37061148dc0a1a31f9c3ad807ca17f42fc59b50cf84fa32c2866d01b17d5432e2cb909e904f00f441350c997aa097c5e750c785e208c438050c586022f4a861c753218320ac29750bf97d6098c5ea50bd97b242ee59b825b17a942e677d85c09bff0a946ff4fef818e060c05f829f01e21db43b784231a763fba85bc3670fa642d66d28d8087971f4c70f8da50796366a777c31d1ddd3c960948d229ae714040c280bf1e49069e3cb88770f261fc40638613034d2ea60258ba8956739ac6b94ab1830e068a553cab315620c045534475822211d27decfbd1aa942ce0c684f8a03b141480e4deb821e0c746f581950f0e34ec6d287d102a603bc1b64deb81da03ac095c36d1bd6054a026c12b009902e605c873f0fba0e5a858c50b08aa103a857c7310a7d42b60db8dc4a157144427c4f6583063d92854cdd71c59429e67a8ea4a14b1e0c69d8d5f10361c3e38784890a5510de2898436a147060c0cc878319ea357c850cea5092636c281ac08902f536be0c38dae894f15bc81a43cd894e126c25784a11e0a09041e685d2a13f07ac79085ba99472c9c65483c31945427628783990819339e0468ce69c3b38742954d298bee17b46948256a1371aac398884d17f60fec3814d639ac63552767c4bf1aaa20746d28ecea13305dc11e81789fcf3f9c84c89dd0546238a84cc29b053a23fa84bc9b313961a5c4e14b35966a037457840798fce1d6c03c509583f61e624f7c69713dd2ffe1318bfe9fe7153c7f94f119f5239226dfca4b14821a5c4fe4c9594fe283434b8a6e9917051c6df4c019802133c6458639191930066478c950c8a32621f3cc011e220f9c61e4c01980a306c12e8c009ddb31fc61081f7187138ee0c581b098fb00341644c0b869a0b2216acc7d175d0b4616a82d105b6302a16acc0f05aa31b263ece3b18f9181e3038eeca1270c3c69c4e018a0a3802848c5011a6516fe77d85be82c705c40b184b29fc7142c7f1502d8a0e40b2847c37f17b142368388348a05f353481743a98e660ea2845c6cd02fd422680683689d37122474d50878d9641f2722ce450acd421606c908388aa1f8a840c31d021e406635f9018a0ff1b4c83e4dcf89fe12fc8068dce9cb336246ac448d8f9e12343c68d5f0912396283ec3171aa141ee64e9079984241de1308c4e9c23384473588189ccb374c658458d88c2182c396850d0e0e1c0c73284f30b1941d60548ee0a0e718242b34e79897a0eac73c4eaf870a3aba838c34b04ad41be20484828d3f15e434f506d877e0e4a3a3c3451a3d1a7e2398d150e8e1a7a34ec4730d3a3452032c63b0836113a031c06503e2018c25947998f32075a835c0c320d3029c0d84a31946210fc51c4c738026002c0494bab97562e6c60f82d718152eae6398bab05aa2ef2639c2df05a631ca833c0e116692f0e009800b011d1a2e01a811c806700cc01b8bc28d0b1a1434582fca0cb00e437143d587aa175a2bdc57b05be00cc0eb50638ae2075a7ecc1f703ad373e18b83669b030c5c6c04d9b8982373a042c4cd1a2e008404283dc98df031c6cd8fd8976706e46e847778cce175a08ec11d0eee0e5a5d6cbad05b20b4c6374bad97660b345d6411981ee0462830cc21177e0b4c63a4d69963e0f0c6444cad8c82191c6564b13830635a23b9c773162533866708da28f0b02fc3c2505f8d120b0a82ec04f004a037403d4ffd8ad6165c1e286450b793a2e2b7852f10e70e4c3ef87a2906f08f40b6808e892321cc41b43cb891612441e54de1898e3782026c4c5009939762fa825697c731cc60f82cd18f92f5e1808c7090d71b2c0c181a306d2124c4354b438a0e34ec6a68da3168635b25e6c78310ba368c6758b43820a3ff20f2c2f103c92c4e5e58bcd042e2f42439c873162609945b3487384d6099c5ab483798362d0c58947738ee608341048be28ee72f741088bd689b71b5428687230e09123e1b08cb886131afc1844425821e20da08dc7730235108e3f78cf51d15108622f839d081a103c331803907bd069e2118421091e39720d2c1a7034a124424984db09ba21cc212503587860e4a521d0351462112c521505b9baa356282cc1430306068a82bc2a7103e3bc282ac5010a55414e08888369d0b0c3c1b14e11830e1b4c70885169b371fbc67a8e84883f110c6cd8819083d413e40d8d4d09fe40ba196c32d06551c5623487149ecb13fc7b247f5887e1fd281ec67f07f619e27bdc4ff1f12254a35bc2ed0d121ada735c1871abe33d43698f7a890f050c81e441f818e110c827851709aa134424381a51cd6107a828c30f06cd3fae7f5882298631124618504f888614b46cd8818a09b19bc33184109e130ebc1ed4ea3829a3a8a435c86b0f9d36266af8d889073163c35b448d8f9e1f5c41c8d5f1b063c24246504b8d9641261878d508fe70ecc3f94b4384d22d0a81dc5ed0c1d11e623c903aa08f3c2c7db8708a08b410462f5043871a0e2420a4b7f8d961bc2598cb3101d22dfa0a0c6db028141061338c20a07f23ac03889e090a311bc23682c48d37214434d47cb8e26123c3e54f6999ba09fc2294cd1897e04ec35f885b1ed21354668503d8d7e)) (q (ReplayFast.packedGroup 6 0x110c0638b128e37229444084fb1126031c00b801d01b6007c44e85610aba132c57b88a70a163fa45ba8dd10e3618d2453c4cb1102222c7f488ad0c26229c45a834f11412bde44084fb112606e4450888b114e3a0c45648a7854e416238cc45d114513ee00f83571139007e45284fb0e3222b4453889306aa22d400f88ab0882222c2808e92803f229438c88ad09f6007c453889306aa22d430985610aba18d46b090ad036e13247e288a30712004400b8bf317ea0f0c0488af6914f222c38c88ad114a229c455850108823ae429648a78666007c27d8719115a22946b08d45110e22d404b8be311011c6600f85639ef2301a294c0c715c1007e452888b003e22b42948e83115514a62948d73110114a62218880803f007c583801f111622bc44385630a5222aa2b1c1850d9a143c65f4529871236a200fc88b114a004400f88a70a5222ac2b18887025e044431b84fb114a15842ae8bbf0e5622d431a86131775158e452888b09f614a4455850b0a3a0ccc2b0856309962ecc39586e71f8e4302294c8af0a0e229c25b84410e3214a23c2c5210f0932fe6aa8cbf103536a67b78bfb1b47041434888069a8b143428e8784997f141c1c4838d1a7635340cc8e710de1226e6a286f08f0b0d5487c461b8e66374228bc4c907120e2c22e83db07ba3f241208c5489f7145c45088a50c3622ac445818509f6229c44084430f09186e45288a10a2e186c4438e83115a222c0c288811c6a06d47c8461b8a2e229445084fb114e12ec712888a89f70e2427d88ab1ede2fec08286910c3622bc44588078a0e368c3c588691ad9186e87d83330c3643c46fa8881116a22b430ec2a70da6184c86c44fb898a13ec5838389111614042b085630aba1554288847f08fa361465f81050d2235fc3c387b7105113ee44384c50712004400f84fb020a187428890fd1b09187625f88af09fe254c70d888a89f713141c4847d0902222c27d85110d2235547c488ae8a2f22941c485170c3a201c7628511115a22ac4518441097a43fc4439013103634ec44585011bba35fc6d4889aa1ff12f41c484c7111611f428081051c36404a6d4c1051b513b1628b861d100e22941c4838d115622b4453844109fa3b1440d8d3b111606140cc80b70a26119420750f588ca0352403c61d0a2e22b445288ab114622bc220904f100d1c66817881a8c3b145c45088a521ea22b438c861ca1f70e24008801f21fd18761c48011003e222c44390fb062e04fc30e88a721ff3dbc5fd90fd8d5604b287dc88b110e22bc18b813f06ce18743e88b43114d1c6644581850a16220438c8f918dd6224a38cc4cb0a3a06d40a48f910e32374287ac517115a2284452888b116a061436990fb112643d483e8886a1eb147487a50fb8dd622027e3c1491f8d145e7418516a1f31b548604e83871200441c6801d1d05145e45188a5115610ec25e888b030a140428b881b1a76066405f8880a1ef313c62f825d19392c1e2878b06a1eb05242658fc6a1e73dbc7858bfaa1e3148428686d50e4638348604e838a161184061840e97c7031c36984451d050b461688be29d273a4c70a4e919d223a92741c79710ee1e4c3f88e82a16b1b4c7474e259c4a044485a8786a1df098c3784d8182223602866c4c708f93b26291818d1d91186e2848b068c3343345e745458c32151430d4db58a2236d46c283890acd43b62888d84a1d7142c29c50e98a1a14e2496c5dd12591ade2c786b683cb08dc0f250e781be2e22872c44d1ae52b6606f8ad8a1c7254c2448db096ab2d1c5aa81f7168138de1788e3703c537de7018df69c17144c6ec4dd59baa385268bc50d0e5a382c24e86288257043c095439d87c60f7c1ce8d16a1c303646f250df8e5a36ea34dd01d08ea15e434d50dd8da643626b1c3171ac539c62fd8e709a9714ac2458d4a9b33395c18b8d988f97357c3f78613088a1f2a86dc6911bc1069e1538368834b184c0d380c7034943666ea87109da70eac30980c71da63ab26dbc4c11b6d435e2858bb297332e6471342e1862e0b826c8c5131b2133163dd8cc4828b0c4c0a24f759eea0be2737c6d71a15372601d8e6e9af70c5c09f861d9c4a35ec6e444a78056129a2fcc61d0bf11df609f83170efa366a86acd3d1d11430600e801f03263b22829c7011a621c0a80dc50520a53ff60dd819c8bc7144436a85e28f7b12243de4da79b4e3602790c57f0ca6183a67cc04f078601ec0ac85c082cb015467c80c90ed21e9a013d01b179e3c840b28bd504ba17ec85f8be517b22f842c88cff104e3ac40f98235043a2bcc5f48bd300a20ff45f383c51ffa20cc3ac830117be0bac5c78151004e01f2790c16517aa097480d8bcf17ca2f641188cfe9a2b165c68a4e8b8b2a16f4860882c9a2b16f47908cf8925b18ec2ce841b0196185c3e6876a80f3013c0158575077e41b407280788d3f0724050804f0e7d0476239857501ee047234ec4c71b09178633a873c8b73054410d892c8a9b00e474b416597aa097480d8bcf17b205941198235043a2bcc5f48bd30a8f0f0c0158e8a82cb17ec80d8bcf217e010c5ea81df1eaa3e9c5f4854d171e2fbc1658165006a15d468a869f0d3a1f942fe8547106616e22a6cfa717de010c7aa8be903be0bbc1758be117be15340b2c3bb07860594579454d84ba2f642ba854d0bc218dc159837717e1) (ReplayFast.packedGroup 6 0x1c5c63f41378b1604da3b3c58b0b0e0b523b2c71717e10ade36a82b706ba25aa3a5c7c30f9d0ade36a86e113160adc3648187066a43543e4470b84262fe22e3c2b718d915ce36983671aa63a6c3eb41f582623a820e5c16d012900b63a5876504b62ab425084a303ea00b42b98548805b07d40e5876504b62ab425084a30a9233fc5498ac91586162c2358abf005a19040f185b1007a0a0c5448a9101d233e22b9c70b08d507d60fa854984d22b120fac25b155a02dc27684e308d607d42e3866519fe103a0facacf04b62ab476b846b0b4e3d340e5876508d21bf45548a8915262b2456580e9004a3fec02887a30f4e1f7c3ac87810a91072e0f981cb03fe07d439f8767039507d60e581f51542072c10081fd038e1d9405b8a93157a2b145648ac305ca0bc42ee859d0fee2aec5658abf0d0615cc239838510221f94410473f9bbe2a220e5caa903961cfc2d38aa1041a2b0a39fc1cb03e607c402e8aa104162a220e5c1f30fd63d0454487f904b62ab43f5846b1526085410c802d016e2b145658abd15860b9414187f715762a4455f81cb01ee026c027838508e61cfc3ee88208ff30bc4544821515791fde276846909c61ecc1e7841288d70744236846b0bda162c2b347eb8b4e1fac10c8ac28fd72a242a781f31e851e761008f288ecf07d4550476584b60a24556454980f6152455f474b84ca2a8232dc5e70b0e1bf4307456d8b2a15b410b8d068b6716542b68e4a8b370c0455445999df616f22a5c4a1092e0f841fe83e28a930eec3d945458ae207ec2cb85bc8a2b013c071807a8267059c099449588d211bc01d8167025d1146234846f1fe90f26549815115110e1e24b8fa481f307e401482d902a21e747ec40cd8726333c22740538cde198c32d867116a22b6c0298b5d18d631945c0809b01c2106c0668c6309223d3467f8b1103e6088c0278ca3185903361c7904c80a72b6c338866f18aa2b6c338866316a22df456d86710cb6198c31b8c5b125a014c5a38281169a09845a085851e9a088c67f81e315ba2d64011805781ca1fea029c41b0bba16cc131826b0136038402b87670eca1dac57388170e961ffc3e6886f10e2114422787eb0c2e151470f85150a8215242a5859b0b3217fc27f86cb019a1fb4406805301f21d0c01880250791033655282811555015e070809b0836032c0668001009e015c0298a87070e20ec420875f0ffa030422887eb20aa429c40c43878a36177430b85450a82166424a87eb0fee1fe41c3875f102e03042ff8507030636c4365884e8fd7114425e844e892b146c24a87eb0f2e21d472d4a87953e3d345434ae78bba1d943b588170f9a185c2a285410b3236c42ff492d883617742ce8b250c2e20f43f08ae701c224b2573c1f3092216147a68cff03c62b745ac802317752b6e338866316a22d4c1408ae716ce12443378b63165e196c5b480e71e9a16142ee8b4903e633fc0f1802315b607fc56f4adb95b61fec5a54b49883618dc5a48b258b3a3cc4584d00f0c2d2b9e5a986710cc62d441348491050219bc331865b0b0a3d34573804703c6323461b8b1d19322e1c0f980e700a2301c7984ae79e9a1614140866f0cc6196c61e81e303e608e4573802501d22dbc0278b09178e329461d8c811e6205445924b6f97062de45b78b8d02a201447fd8b258b5e01da584cc99009e026c074841b01961d9c3a287571ff62dfc5d0815118652b9e58c8b2516122b9c073809b197f015420d8ca398063cc261ec04b2099301e04d841b18071e9c3b480ca96a719c432d866316a20a5459f85a70b0a088c75481e296a30a1c5a2cb4516a62d9c12e8b5096a72d14134825b18912d1662c8b5704c630f259fcb3f04ca09a412d8c02967f2cfc5a2825916a52cfe12e8267167d10b628f84a1085a13e216ac2d51e1e2e6c16d8bbc86870d0c7bb4bf5804a03ac03d492d80aa24b23fdcbbb077e1f843fd8064925b026c4964bf381fe04ba078c2a301e10e561e1839496ff009479e47858a0e2dfa36fc34f0f0917e636f85f897c7020c7c64475897611d25ddc57520d92bee2be8afa9717179c7904b75897640720f2c03d03c92c4e7148016800f0e14003494f888a3a1a45fc8bf129d2c3e2899032960f140c75f4afb806e0e5a57bc5011d2122b60c18856914b011c17781de874b143c1d248a3961e119244ec1f30ba1221e0f081df0aa2002c12b486d888635ca3dec50116251c6e15b818702860c4c21280a309a61ef223cc50f08f11c66286853f21d2157626581ba81e302fc078452985d60bb424141a5888a069228bc21704222bea27dc5b71c09007e25f8da6802f145c452801f113a1c6c27d8719114222044438011003a005c2858e3511460244038855d1126036c294455d871a11ac7bf8ec9115e1b8484388b48a2f220438c88a1114a007c44e871b09f63a0c45682a7088a0e24008838d0ac211ac2ae801703763dfc2858ec90dc2145c45a86350e6e228c0488fc50c26328a38cc017003a1c6406d801f069a227238cc8a5003e227444084fb10da0d344498e830e32229e1a788b48e331c3444581830e36221c09d888109f622942b0855d115a18d422286131da61c645c5486d818e0d3444944fb90da13ec449486d91021c6c44388ab114a110c063813b1116060c6dc886c8e37229427d871b112622ac44585011102)))) (q (q (ReplayFast.packedGroup 6 0xde41ba8c5e9a1f2fc41bb8bd89a0f141c8168dd710ad28265048a6c99cb0c4c5d7476598fe2efc3b282dd1a023282504c7d513411d2e82b836709aa134c3a5486d9d7240e23a5c74b066914b6076852c8fab282467287d510da29041ae8a6f14ea40543698d371aad33e636983ca99a71404778486d8faa3394504886d030a14044868a37817e0a7c7f843cb830a14046ab8e93214a21dc0cc87d9079521b6870890d10da28da504c7d519ca282467c8a410fae0da41508a6e8f7b0614280878d06d2334c0cc80ed01be1ef2669c7831a7633d440d8d4a9413334c504901f1482270c4c58a729413290450489c299cb0d4c6724cf99a7a2d72672c7d5121a29d43698501214a3312669ca751c26270a667c44d1d2533160c28856994b3f5417d4ca38da61b3453b47d58faa2682635c2a71fd63bc23eaca1f0faa31aa636c32303b231b2640c60320e531b6044824498d70d5c4e147d598d61c343ea4a09a1262822635ccc719ea206482a8a75091212f43bf8a510c22114c52f841f1219226e0e08bf08fab0d6453a477187022e922dac85709ba40b21e3d08f18bd04f618b84bf0279043618b810c85731b3c0ff82b91e6d043625f8367021a41f21b6c34f14e904f61b2836b021b134c80640b99b961f543b887d31b4a0a9c038836d1b36054c07983c70b6a04e409e810d0171122e1878c1106ce122c2448cc50f9d0f2e076836886cb355c18b836486db01c41e5836c912f143485748958d96226c6ab44d79cf6135c73f4879899606d40a481768fb7142c6ec41cf839a073c66983df0fb621e444a8449112d31967b78c6387fa213261fc523058a0b04428868d216530f61408b82923b07340e883e68e3707ec61745c78b8e1c6c48e4c3b963e30841098c9698672db464e8c2d84c6313a606c30f062624aa604cc5d04b231325c9cb93182d1d963b28c74980f3bf4713870297ff3d6418f8eb2833701442cb819a978f214c794449d893612742d84bbb8db60d225d9c6d705912eb668782a89743317c557caaf189d01862d38060972b150c30b4b93988a096462a4b91979e2e365ea825917b12e0e6278fd318bd10be1c5838d085e005a5c0c2391ea92de60548d2b0d1f397438346858db60af435186850d1d2dbe0549070958307445604b5d9d12270a5acc03716a715f43cc4b4d981e310412c8c50958318ac00b8ac0956f31745b5825b18992abe12d8b6c951f2adc557825b151d2d2e23490aa968f131c5a349d399a2274a5a4c50d070e371259fc0390a9a41aa4b5cb3f12d52d1e2888cc3173243b25a0c511090525ae4b58b4104d62ffa5a0cb4104c22d32588c1011a3d1b265d686c917392c1600c800d01852bde2a885531c86095a573c1871c723a22570c03d03bd2b6e14b80ef01c62cc2555c54f1ca12a961788d30953f04ec25f8af6950f2e4c5ca8639172121ae1658321064a02523c2c50710d64284851878f1a9a09a43c24a159aca1d2c828498b998e1e3c3e2908b056a35342838d33020a34e47e88d6c92d72cfc6048c3f04be2d724a2c3690f9e1f5c6af8d8321c524b619182fa90eb04c45f982f890c7260c50590911365213e18a88049083183420a4835864640d2408c18720010f1e2608e1f1b4a39d41e348099012039c0778ae090132bc40728b70900b24bc18b89de8fef162c41383fb0fed16be03b85af1e6d1fee16581348fef1ecc67f823507c51e5612f8aa08f13081c20bc025082d17462c282350ba11c2e289840e8de73c0c25b84bb12b11b8626187888dbb002473641a186a60682364cc13059e3032317c70b1609171e08a810f128911660058e5483431c5c0d042b7909e0b420d0c6e10dba0adc0d082c30c5e27f20d0c2b70dc2284c36485c71082204422c814f0341116637084e708b224f2364c8410d921e5436e86d50dc2139c379893d03061fdc0828e311d6e1e0a3cac8111d9e2102379c6e106aa26da364c8111082171c364850709e6139c3ca8697022a12dc23b8ce51012201421c878b10c6065437980b70bf6104a22cc7fb1441068637084f3127a28840878355136e060c09d88350f061e1c67a8da50342031447b80c71b6e286c22c8a16909f05a45d54841930621041aa85c70dc226246a7896890830adc4c9471b8226263a2e3c6d51352171c1aa88408b8f1b5438d82b70b8e292c36a884f0e5629ea427c6d509ce2ecc53d47fb8e562eca38dc6d51396171c3fd871b0f0634ec67a881b20aa122c752471b8dba1b5427381831c62380408287f714e5171e2e387fb109e1b54370810f144e1c6c4e545c7909e1fec15b83550daa1b8450a86dd05860c4c2e3484f8daa2582420c2b70daa292a41dc00d0125208628088248ff71b5450742b78daa0adc3fd8a0e90231b844fa47fb86ba1fea406c1b51ba11fee15b87fb13661b240c1850720b2331c3c78d3b1a9a066413486f08ff70adc4c147f984e6313a3f5c1bf17e11d961678bbe891f29b40da89c2856f0adc36a848f08e21a5c406448f86c21d943fc848f0ecb1d9415b86d50dc21b7436484e70ff60c3c3f5480d8d661c5c65047fb861a05a41b387f70f9e1f4450f89a10f8634ec6a68185066a141c6f78cea8ff30cac3f5470b8e1630d23fbc4c710c91e563708a1e856f0d7415b86e10daa1b243fb8a270f2a331a3fbc6d51395171e19585c68fd7) (q (ReplayFast.packedGroup 6 0x4fc09e801f0612355c7de830702b6041c15c4489820a0c5c80b839f9aa60d9c24984891bd90b862188016834f0e7c24041818d82368c6c5401f803e355209cc5eb0c1d04ae4d9831d124d028e7238a26800f028c0038505053e1372051c00701461e4447840a3814611c43fa800702562444424858d122d04ae38f80a38fea028c26580070a0a04ac470887d110223dc0a481b50da638546a8886f061a20d469d8e8d02f23fb40c0412b86ae2382051c8c510fe21ec003908705c101ae315859e800f028c00389cd12321414460400781461fd42828957022a001c26581b512320d5c5148d7f1a761e2c3e88869034e2c1c5428e171501001e4ab81150596028c45887f508e2258c09884bb1a822a1448c8deb000e2a0439684611791001e18e84bb022a14141538dcb0256210c3e8807100d604e469d85c3032a2dd423a8699000d255e3fa80a312ae258c26581b514c63fa45404a638fea028c4ab8963036a132c0a4891906ae28a45088505034e1f443e98d3b1c3e35fc082887902f2142c7f18e3500d20c8c29d8a6914ba27c421c84b909f5255e05183571af628a2411c30f11e1202e78e89b2900f060c0c289b68feb1fd4403880b06ae12dc2828f1d21120a7c470480b900e1fd465e88191abe12dc2828e1521120a7c47b4807921e14144038a21030a28da403c50506ae29c21d6c4cd07591fd605187f51452061453789188feb028c53e8cbd103233d4663835713991e4e1358b368eff21bc6ac477b9c2a351c43786910f8a0a920c0c149020a04840b3818080ff17040ac807e8ef31b2c3c942a5830a1b4c1528d7e8d771afc3bf42a5820a32920cbc2a51ba906060cb80d1030206c234dc41108260e6c72f459f88aa1ae228cc4a119b50b8628c8467027e12ec35f86bb0ef2202c18b87bb0612167c17083070d061dec2e18d5f0a0a1e4434d8d5689bb0da451b87cf09ba35c23f8c0d90fc51fb61388c4e8f270c546a844779a6a11da3c8c11508391aee25d8d808d371b4434d441d861e4062079cd5f1a7637cc6ab40a38146208c2658b3d01e63dc40518823083a1c8c70689c711c20a9c1ac89b7030a255c079441d81e6045420e835908e20d7484b89cb100e26da079c0a31046132c59e88230a0a10741ac88f101460d744d986bb0e4627d40c284cb034232dc0a18d9f19b2281c0798a028d7728344fa881f141d146e7f78a62883b208c0518ae71ed606d41ac85050a361072316cd3b1989146e36a85210a1a430439188c1111e29d220ec82301462b9c7b581b506b21b54290850d2182132c47088f70306331c0a1878f0f221e4c3e287f10a3621f439190e908721b542338a7719b2367c483890b09720eac3f686bb196218443168fcd083a365426c8fd481e712e407986bb0fe92b9e41180a309962b9c59ec7271b752b9e282835d06b2270c0c18ae71411270e4db89cb138e0a844e14ae7854228dc4884a778d5218346f34a758a261b5476187070e0a18147e68e6490470d742828a71096e14ac40c882319ea1f646ba8cc711c129c64e2890f1183060c51b4835862a23aa1adc1251069028e1ad835d01460d840dd88c0903f331c817878e86b7207c1ad893d118a0614537c505146d0d6e40f895b06b61c7c493481f822212ec1b640a386ba028a379c9c5136614ac18e881e814711c43798a6f022204fc18b80a31dd22712537c9590bbe249a530c1111271297e5c78be508e62fba528c32f1ced287e1f9840109f118b631980170c591bb66eb86ec9413050c0d149c386d240bc3e849579c02381c7424339856a098c19c436d862e42da1b1c3a101b628241b68a5106b2255c50f831706ba345c4e18b5d14e61e3c67a86cd1a761f3c5738ef504b60d8a528ca7512ae0db450483a1121a297c6fa8a51053e1df252fc95706da421c5394a538cf614dc33c4a0992ae0db46b18a6c874329bc1d08a090996149406d8a4114a6270c2478357143e298453a86d3121a0a9c86c86131fc6297a530c0db14a60d744e14a5394821c7e6638cf50f9e40521d0ca6f0742255a279c4d310ad0e861d0836d0e3e13cc1ab8a1e89e70c5c279835d14e91c7e1b689c30e230c5c69c44f38da60d9c3e78d5f216a1c4452f84e58c2242121d0ca6f12ae0db418b8a6d1aaa208c3ec83a086db036c52040b9889602e20bec14b02f90d3e272814189e61c12079c0c7075610fc38f40db81e6036c1a689c281e7282407980db0a16050436d8731112e1c1c4868403167a02fc4d0414194a62682079ca09036e270c06d80f3069e050453989c1134103ce50481b7138629bc4d08a090372298406d873119b224344ab80bf05460db452880710896395c3b680f294c3268450481b714a6270a26bc4c10756184c35f84d694a7036c539834f1383212453a40db943e29dc50480db099606e47f48a6e81b7282453b80db075229ba06dc9a1141229dc0db890d14a627043998dbb0936336423080da909710fc64840db817e212c5b68e97014a002473e80da9383391c4e04a53941224341a98a7714e2118439990eb19b2126c5298c91087e39f4530484b99222e2407380e518be2c7c15880948deb40b442586f494ef28244d08ca31a0e29dc4864d0794122684651890d0da606145f88d070e6229ca53bca7717e1328e48682a31a6529de0c2872b0e62328c6838a769a67) (ReplayFast.packedGroup 6 0x41482c80f313990c2615088b120b2249c84089b2860f238438f89108487271c388895a832b254438889bc82ff007c4ad893d054e43743088613210a2552091c01f0986437c5408963024628420abc62318ca2c140964097803e130c86f880706c206ec67d8fe3087205fc0ca809702ae246204bcab3054e23144858097093e42d20cac51b122105fe47089cd138e18744df41578dd629a20a9c1051ffd04f63098b26825733d45e641278376371a091c31d021e372c3e887d31a7636940ca8153016e01c452e8cd908ba38f2034c72d1ff9007e003801f024601a45368a21024e11fc505812b198229f2095c069000e29b409388ab11520d9c1e5412780d2048c42c4069800e1f542808123003e01a447b812708fe27d409590510fae1b046c18825142d04ae091801f024e11fc0bf810506ba0c1a093c12300d223dc00f817f0292289c0938a290ef20c240ab89d5025240ac095412786ba05fa034c01f027a11fc288817f098e090c093847d071e0d7467c8068824f04f40bf835d024d090e24588f0827b04f40c28501146d04f600f84c70a02245c24588f10252363c3608691120e35b425e8fa280d3007c0bf8149098e14041e586c114ba12f4608830d02f601a48708e7914d1049e091801f0a020f2c082812710d235fc09e8d3b116622d440d8085104a2972042c60b08be021484e417f824605fc4db852d11ed05fe0bf801f098e14041218129073e23844e58d8f0d821a444de8d6d19be20921cfc2430f7a262c48b42438a02107440887bd104505fe091801f08fe0e7c00f847f06c2070426383cb091a18a439084b10e3a05fc082817902ee0ca4121860b213219e20bfc48d02460f2c314801f08fe1b5436187210d4e1b1440384c70a02218c6bf87830f0e33d43db8cb7111e05fc6da448d803e11fc4588e13083b122c4d9439f90f627d20bfc691105104ae25e8a168247048c1ab812b02fe1f6c460839f2126107482881050fae360c360882113790e7e4d9880b0d76107c25e8611140e114c50142cf89a628da152c9b32096272a091c17f06ae0d64458408587da1b041cc845f024602120bfc01f06c20d5c0bf870d025611fc14cc739113505fe0bf835706b22734296891882ff04ac00f835708fe29ec2838a708257001c3ea8a6c803f0f2c1b085e302fe06fc00f8959124e258c28081831eca123475a8d430efe24f436886cf1086001c1b18511110a220c31b8f810d56335c32a866306d22fbc5f68be9053216ca00fc7f502fe007c1528501097e37f46aa86f3025626cc40d810f1a7638740ca80e911c10a9600f82a502fe282c1cf89c4803f0ccc16582a5003e0a940bf800706c60f2c4e2813b1d4a1e5c43b878514f6144440e42a582fe178c4e68dfd14f905fe2f1883512b2258c2808357127a15cc369813d054a24e4167817f0f921f146c1886f0e1d0a96280893d0da6429409e81050ae60c3400383630ef614443558d8d096a14ac40c87c305491dee280893d0da642942b9830d0ef625823facd630bc61fd240ec6ab20111eee18b89608bc7178c1ae8d63124e14b4462477f92c237f44e545e392b20d7440e43678e42178a19bc6cd030a141c18b83670f9e1f443e18d3b1a9a0cdc8778eea8797207c00383a10efe1eec53c8a810a020f2c4e38f65091a29fc23f905114190f2e40f87bb150229e41ab8a230da60f2c48847bb8f7621f43ed850118d62306470909311e122c64e69093142121f63dd881f0efe001c1d0847f10fa0a84440d05b20b2272a43ec71f139921a647b813d12311eee40f87bb10fa0d5c280886913ea284466788f0860f220451483071421220620e813d13e921f653e8a0b19820d5c51047bb8efe207c00383a108fe21f42808357110231ac48c87bb122d22065148a270d96396243eca7d14f6416c153890e903f0d643bf881f144629e400383a10916283423f8a7f06ba262c4e3481f86b2001c1d0877f103e11fc1ae87db0a0231ac478887ba126122c4db48698a02122c187905711ed217e1fd8c9c860b0c1463a481f86b20d7440f880710be0a84504485f8a02270a40fca21138a29ec283881e90b3288453d82b9121d211e4e3909314191f6e505909313891e3625e89bc8eff211c28087db0efe201c42c892712b61e3480a48599ac6211e3ed8959103b1c444e2477f86c20d6439d87db0efe216442387db06b20d8439d877f103a216600383a11f02216449389631092258242cc2cb0666355440c8cf5198e007c4e6477f86b21dfa423c9271087424c49c481d9aaa206467a813f1dde331c4d947db86ba0d5c40e88350a021f6a41ac35d06ae358c40ec9590feb288483f8a7c8eff1dfc4ac47db918a31ac4ad47bb8da6362470a4791821e0c1a3c5c39908211dfe00383a106c21cec53e9087210229ec7c08a0a8e9f330451244259d3e34343ed439f884a0c7408784d3073d1a6634888588a5b14040c18cc70f1e34ec0cc8cf5103214b482c464d824e0e9226cc64d0e9e211c26c885e89bb2d0c3bf4493817e2db21f2c3b919d90c261848cf90a0227dc20e9051020a1f5c3608d83104a2862184c6cb02ae412c6b383cb097a1a446c589f281e703cc1b44307942a400c82842b9830a141c51b415b87ca391209ec5010da642946bf40f38f9e03cc3e8401f9aaa20746d288191abe1eec25f86bf062e))) (q (q (ReplayFast.packedGroup 6 0xe962618f6f07f62e6c5dc83a504d6098459986e31745127e087814f000e0cac65d8baf08b239845af80bf1201123665788f508ee23ca0ccc4591cc102f663f8c0f070209946284097833202f404b84f3121d0e7e26380da833302f44e28199017a12fa0fac4c719862e6434e4199896202f604b848d017a0e7c0fa87311ac214340c18cd9117624cc05f8b6d02ae036c2c68505126e06642258783192233d43f78455129e24d20fac7311ac207d43988d610a1a055c5b680bf1189055e2618156873f02f41cf84c1093e13cc48b44c1899619342798910873f24e40c1839f0c52036a1cfc4c30c9a256c260848f109a367c1cf44c18a1614ec7f1839f887223141cf8954891f130c326801f0a1614741bf83810a6e0f2c3da82d087973eb46928e490796124205ec0bd0e62358424784c11249123e05e87311ac207d46b084c3215a249a05ec0bd0d7e06e4265850b1fc614ec21c848f0a5a1b14507452d891e132c3268a0c891f06e42658fe31c6a036c361852d1db6123c25c885d1d4e293a361c1b9099638d432686c31db612e452a46bf8d7e283c35f86cb0372132c7f18cfb08721b161a886c511b91b2e284824306a226c235fc6bf0a5b272c1a6852c8d7f06e4284824319f610e42658fe30d7e0d4447086c58d961bd430989be8d8727241a6874e8d7f0d444e346a78d2e2582246c0970d4e1232358c00714811a9e003890109e7060c72b84870f0613ca33ccc1b059a31c232dc0ff0a4d127e28385fd1129123604b84890cb6123424f80071376052433c8b05167e149c43c467989963f8c0038e17120202fc51e8a490c260a8c5b4827d16ad196e24680071b7e1acc24f8bee89a330745b4825f1895123624f84d1000e26ec1ab848c89a306742658fe90e6d127e00381b51375122e261850d0a3a2c141e586f70dc1025e32d8a7d0916258c5088d61012e1acc06d81b9022a127c48c80bf172e2cec211cb050a4d025e28482430372358448c8cfb0872025c541839f08aa29aa1cfc183018e03c43b6876f084634ec2688856812f33ec54085fd073e2fac34880968cb7122c1a889cc8c9b1ccc6dd462992c21a5c8548e008c47293430ec849149515ce0a785728c37186c471807511f1186e038806f13ad146e0038901029e28d4225851a8c2f001c50945e386fa16ce1bd8bf08ae7036c0988111177d118e39984628a5b3304513451b80e2146a26bc43d09ad146e28d84e50a6e2bcc6e48b8e8a372ed46e48b1889cb2efc6e48b1e89bb001c48044bf869a12fa215c42b096512366b0848c898306dc5f844bf94fa282c6608a208963001c522449f8d2e2a12247c6971c591236003848b13fa3304509448b800e2932244c007128d11d61b9837718a107d60fa80da886f2d7c6288265181d10d6022840c884b1ce463f411d806a047220ec25904b62f3c7598b3687cb15340528ee104890f2e2878714872b002c1ca4369836a132c1b4439f8bfa1bb4091439587da0352045c5cb08ba022c1ce436d990210321b4c50b1fd21cdc40643378e461c6218ece3703bd0c262ce8616860f10bc21a43058a262102167c361109d015e0158056857315bc1ca42a58c7e3332121c1b90c35068e32a865a832b141423a419181b6263a0bfc4c70c9905961038e8a82a712ac645412b81420592093c51f086d048e28388ac81e73bcc59a80e315b102e674e86b107c9028e20d8b2480d306441f68dc2803f330c879400780d2001c00f836309960e8429290df167a3fa453989c1091d025e1fd8bfa80d3007c05184c321be02e40348127012e11fc1b680b900d2007c153905906d21f3c6af80f30d7e1f2c70a8713143613944db40f3817201a40518127012e11fc1b487cf0f8628a45088185059e359204bc069014602e4093801f0986437c04b82a70639025e05c80690146049c00f83690f9e357c04b86ab1ffe362c08280f302a628a204bc069014602e40938097003e130c86f812302fe385484089f4812f02e400f80a30986437c03482431e0e201c04b82a7034626da093c01f0986437c36a8723024e11fc1ae8d0b20be04ac153884682574164182412789860d841ae81268173007c05184c321be0d6436d806908d202e423f864d06ae22c4423801f054e41641b48893111e1f3c21287cb137d02e61ab801f0146130c86f83590611028e051801f0a12130c1b080b9036a20347f4835d0e6d02e605c812b032a1eec5138da11509065600f819512c6137449e4195a10e0cdc514412b86ba028a05cc35701470ae40ca80b9003e130c0958b3d054a0c1c0518a84860f331c3c7801f10922d0c514412b803e271c53f8a230256331a15cc0b900d20d64152829f20b10a9600f85091396273415290db1acd065603482a720b2272c0ca82b9136d065603482a720b222041ac89cc817301a400f8361037633ec00f846104860a9c00f8361037638d4003819520b222344488927062e02e2034c39f12320c1c03483cb118a11fc4788cc106ae23da1e5c39f12320c1c00f908111e212247ff439f86ba01a21b6ca8114463304506431d92b62a0483f8a2282a7007c4b18a5d0f221304508815306d90c1e034801f122e0d5c1ae88f709ba2462034c01f06c20c1c1cf831d00d10e7e1cf88e1122e212448c439f860e007c2618b3c863b11fc4604309803e090c15083091ffe) (ReplayFast.packedGroup 6 0x19462f83fb080632245b680310c2a00f42c58aaf1e9a078c64b822118721a4c64f828b1712026c06f86b70f391a4e03286150a36162c01e81e3044230e40f9840316da0fec644803118be1a4c5c4809b01be1b0e79886b79fb60302349c51b0806317c324c287155d185628d85ff88063be22bac0a30a5b15345c4451b993a317c03285098232419487b450387b214b21e0c26b16d902661338c5e80cb317c58f86c500ca026464880ef06022db455783c1192e08641e2847717120a0c20b8c3888ef009404d905d1fae03021e0cb1f18be1b14032809919220c045b68025155e03bc1408c3900a207fc1e08c9f0ca60a2c5c4809b01821d843ae87570ec62fd4065843d12210f061808b6d004a03bc7fd87a30ebe030404d8502860303bc2048f59191207cc1df8301192e192c184d0b9094d0c0601581f31702088c63f8c3900a201ec3aa87df072615e465083011a0a31d204cc403155e0f042f6840316da03a41fd8c8900560ffc28d8c970cca361c1848c3900a207fc7fd87a30f4e1d7c3ac80c100f601dc04c83bb1f661b6c3828f0b177e054463f82390bad0c262d382231a25019662f8c9d00ca04661348b6c80cb32743628c5f21ee0a2458f8477192203bc3248c9f0bba046467f81f30612325c2b583c50d8620b4419882b0ffa3fec03285088613088c61c83090836140e1438b8888ef0ff408c83c18512327a08ccc890aea2c7c08c8c9704320e5e6b484a71df61b0a08cc5dd0c7a00ac2ba83850b0a3d545c08eb1044631fc1658c39038e3fec2ce87a30f521d3440b87750fbe1f342ff8393072e18543748693078211c42818ca108ee1adc0a8811918e91b1658f86e11df2317c610820b0052100c2048c91191203bc2be83bf07262e0c3f3875b0a2a01ec5c480510d891bb6152864c8dd705b40e1451b8c82146a2ddc79f102a16ea272cb6d09ca327232ecb6d193a09a462f452d8cba14b2370cc5f20823272284c50918711b763258bc68da3028c5c446cf963e32246b48159805615bc28a81591e690f5e047809307ae3f2a365c0391e8d0c267fd900f06111b161418c388d8718e479946bf8b16209a326c277171118a604d879d00aa300a2b9c3bd072514b62d0823b1c5d146e10c80e904b6313c01283c30ade3cd40cd883318721d6482e850985062e22279c09d01361fb45c444e584d6308226cc8cd123601c44b744bf84be308224fd0211329123e45e894100e624aa23cc25f16d9116613c8c38879715ac865410f97f60fec67d40fb8aa6157c30740bd8bea1b9a05ccc2b193a2de483b4097817203ec04b814f017a041422c8e6116da02fc4778cd919de139205ecbbf022202f42b9849f11de02fc5b686c1097d02f600389fb093e27e205cc0fb0172025c0a7810f177e04c422c8e6116da02fc4878b6d159e2b440ce884d003e308477c826b04be32746278fb307e21b6c7bf8b4b03760d141bd80bd059a31d207dc0fb0172282c003873113f90b6e0138bea81fb0fac83840fb812e043c05c814f01f60f2c39780fd0262243c2478a7881fb025c0a7810f017203ec1e5851101fa116473082db08f23edc7868fb3069a13060de848b97b22cdc1328bce88f32d14248904707571b6c72e42db812e02e407d80fd029e1164730810f07960e0416d43a596be303c12f8c4085b70eac59b40fd8a22053c08783cb01fa2e9416d8bb90dfa2d048378cc3166609945cd42db84ce09a412e8b9b074a2cca07ec10f07022e3a07dc10f029e1cc407d813101fa0b6a1d2d07517450b6e0a783a481fb1cc4396814f01f604c408780071202292428d8b8f0a6e2ed47738445147903ee087814f003e122c07d80fd05b50c4e5f58793179d03f6234850d0a3a1be437e8bfb0dc203f43a842db8e62053c00f848b065632ec0cccb5f181e09ac63d40fb9a461bf407d40b985b60c4c04b80b90ae6053c23c88ef017e2db425f81990d8112fe477814f140201c458f84b18072393c0614479909a007c610849f08b239845b6826b04be11e464e8c4f17f611842f68e48893f007c610884d1ede11e46328b6c88f309ac42f431385b602e404b800713f6053c00388ed062602fc5df8b6d022227e40abc50b02ad0b6e04b814f0172043c5df82db08b239845b683ab817e243a16dc45902620674426801f0872308473083131df22db41bd826b04be31dc64e8c4f05b619b41f885ed08f23282189c131003e30844268439098611640038e6116da02fc1358905120633646dd8d9f193a141c6e488f911fe23ec1fd8d690c260eac26c40b9812e02e41898a0a891b00e47404313891a025c08780b9029e243c05f849f08b2398459b837f06262d7a24fcb8f06fe3392246c09701721ce21e5c00711fa070c05f8b8f03322cda05cc49f0e6602e40a783cb0262036c35984bb0a0a04445de848d091e32521e5c14f093e12c422c8e61003e1ccc1e58cfb0872130c2848bcf166e09ac8648f950bda3fdc30743cb803e130c399851d070214dc1e584911e1a3f7c81d44b1803e130c28487330a3a348c4328fad0d0e392438a83770921127e00380b913f9123e1518771171d0e960dd8b8e8173043c0a780b902620cb467240b9821e053c05c849e81f72e6c5dc826b166502e61a887b9003e130c2478fe31c6a33ec1d284590dba398407d80b917f60b441fd837d0921)) (q (ReplayFast.packedGroup 6 0x325c0f18c890ad6151c13e854f163e14b4135820518fd02e638185131f4e02e461043978cee30e41398c9f193a02a477080c31842011401c857719122c7c0fc8397192e19cc1ec8c908cef41ec61c8cff19123dcc64b8ee104fa151c33b8b1f08be31ca3a7c1c105b51d362d98eec8e8b070430c43c987922af23a1c0391f311c7e6208c7b04c2303a37ace7705851bce37986f518f207dc60c471d8e3a32141e28b168e3b0ef41df8b1a8e231c44649471595fa2c741308b0a8deb1bd437946ed8dda3232389c75710791bd610281fb181d18be37a862e8e2330641308c468deb1bd40fd820715f91c3e5bb826116f51bd660c8b1b03f230d2379cc3517f2084461746ed988a098460b46c38442087c7b0469581ca2df2314c6950c511ae63738faf1f6a1a3417d8eb08d2b03bc0748b628a8b151458c80e715c91a4e1a3868d05911236246824e8d0700f47ae43cd81360f32340c59f0936367a326c0430096105231dc02500f500b60168a8c8c532b7c0768b188c2b2b2c55f8473152516760388a5a87af017401c83d68b332f3c1338bea8ae716542ce8c3482b30f0c0ac454581de038c5c2451b8b3a2c2479b44778df63bfa1eac2731af1015e67f84108003000413e80568267151c644410b87a61042032c27320ed015e0008c9f00ae019435f8b1f0216325c0998c39040e0ccc5b684f3004a151c79b8c890f460fec3af8c9101d603021e6c02501ba1b0a199c595163e100c2048c91191235a431f856f0b32129a099c10b192e000402b80650d7e2c7c10e8f5919fe2db46448d6909e615bc68180dd0c99042e000805700ca1afc58f858b193e3dcc11a8db316da078c67f84f3004a011c6448bbf070a042c62781c90bca04cc61c859d00a209443d18f37040631fc86382e5194231d42bc851a84a307241c287ab0fbe1d04128878101ee0ccc6508cfd18e904ce03280570002162c11a8eaa8217019402b80010b1608d40f1800b1ee62db433386bf163e09c41368ed71f662e2461c85130db618ec3828777218e0eec63f820308ed019602b8c9f000230841e68c9700ca30e40858b8904e2313c12f8b6d080610242b98c9119121f9431f83bd10661512085cc21079a325c0328c3903f615c40e28057193e000402a8f310f461d7c3ef857316da13cc01783d501821e6407082cb19222fc41fd8c89070a2bec3a0847101ea042c5df803b026515ce2b884030812324464480370ae5019664f83cd192e30842b8805700020194627825f16da100c2048c91191200dc1de83930fba204c37643d5992e2c7c61d80dd08ee0f146b483fb19210f366108057193e0004333857f0c2a30e41ea8c4f04be2db42018409192232241ec8b1f079a090435c826b1dda15345c4841b12e10f662be803703f201441df88731e590f5600080571842185461c8667193e17b41388d87171201543148b6d09e600bc31d80c10ec21d743a287631e62032c0f98eed03f2106420d8b1f19220f647a483d506f6228a31dc66701ba038458f8c9104823ee2314c5130d26015a30ac57f0cce327c13b8dc117120eec1368c4f04be02845b6840308123244644841b006e15f41c987dd0ec615d41178b1e8aeb013c07280ca84d70dbc1594057993e000464e85dd00ae09ac62781c904c609845b68c211ee63f0411987bf104e325c6508cff0a9e15a42ca8c89070a14b47a08575187114b664e8c9f192e3d0461c861500aa14b2135cc9d0bba09ac1198f4d0f7e209c1368cff192e15a42c78c39191216541388ca1038e0e145c480550c2a15d61028c7f114a0b942ba8bbe8c2b18e4865426b993a3084135906516d9100602a85770bba3cb43d18615191210041fe863b192118563ef859d038a0e1401b8afb101e1e6423886950d020b2c6b78ca080af327c64e85dd00022c7c02b8615189e07241318b6d00863dcc64b856b0b2a18e43148c891ad20e5c0158eaf03e6086c7d381df18fe3284172868318e918a67b98c9719fe0ff410e8c91187205961e281648c2b2c7c64e85dd000209b461c8615192e15ac31c8207072e10045b680250c522e2406e809b0d851856000826d187201440e38f730b0a08d46d98b6d03c633fc012804719122efc1c282711712037404d80c10ec21d143f087431e621e0407b8203194231d41748c7e80af2c7c64f8c9d0bba0004610857704d609845b68c4f0c2a30e40fc8057192e18e4368c39708030ff413886d11921015e64f859d03f232741308c4f04d62db401485770bba18a45c487991e621e8c02b8c8907fa324431d80a280af1f7c1658c9d04d62db42bb81c50bba0e1402b8afb101e324423886950d02100465080b91add1ade054823f18fe0b647308bbe8c5309c40004615993a30841308065189d0e5e58f8397191115d663a851b8f021a0c76c406584da000662f80650a36185464885750c5200f42c586b7192e078c0f9822118720004644840905122aba000c5970c9615bc1de80008d8b165c000c5bd105a20bc41587df03d600041c946b78c523d3403246298d6e146a2bac6151922146c0328c5f193e190c35b803d0b163d340f1867f03e6088461c8629189e2e842f285748c53162c01e81e3044230e47a68c971dae144c3498b6d01da0a1c5c4841b0c511a4e5678ad10d251ade5678ad11df22e0c205869387f20d0c69546158a36) (ReplayFast.packedGroup 6 0x23a2214cc4f1706096c7ac8b6c882f0a145c180650b163d642a0440182660a3462f8b1f0282325c10c8001000e2e240718401193e165432086cf05521ebc3d688311026105c64883c508362e5479a441787f60192200c141060204ca1c9cc5f066701942018aae86030a143618b82828304cc03285a70afe2274099828f02820c0414681328603317c64f8c910c8601942bf85a71712106c09b89e30dca174a0a0c0650afe18a409bc223187904ce09982af026618dc61c8b1f0002001c0328c5f03fe04dc64b8141193e3fec41587ad055203a4199414198722c7c0998c5f026e325c0ff86370002001c0328657192203bc5e38429171104de0ff8001000e01943298665193e1dec648413398722c7c03281370602050464b82070726327c2008b8904e2313c099833386662db2099c25f184233fc0994401840e014479884190f4e32443ac80e5078a1e1a1c9c27f163e081c0288b890406324407283c521861e1a101c06508062db458f80dd040e105c0324141860209ec0328301026e30e458f8b890726327c2008c9109e607e41018c2118fe344c7b990c70ab2361c67f814089e7106c072805100ca3cdc3d387590ed21e1c06583bf09e61de6644863b88122db2200c401083301942018b6d01ba13cc0288f370f4e1d643b4905d0832032a1c9c065026e344466e85a10bce1de20f5c7530eaa20ac3ef839303d50c0609b8c39163e0004003806518be07fc1808c9f1ff61dec3d48c91102a1e4464b863b0ad216246b48f348f2301942bf863b80ca18a620185418c760192180cc39026e150458f8c5f00ca0c04214c28b170618a4557430180ca10a41808c908f0f01945fa807b16da00a47ac8c208a832c7c62f81ff0002001c0328b890f0e325c2bf8541193e1dec64884030c772e8431d8ef88f0f317c58f80e303fe000400380650f3a1b743c2c7a719221d642018b1f16da3be482e8cff1ad1150670480648a2b0eec0ff83cf0a2a32243a98755005620ac3ef8f2f072715041c94137855604da324c3c500a2019429785470f4e32243ac840917ea2db209bc13703e62c7c61c8001000e317c3248c910f031dec1808c9e8ef703bc3b8430198be01941458b8306022aba324c13718be019420186488853179c21485a10ef30d4c31a4137855604da124c3fb026504de0008007187207cc5c48c5f163e038c1248c910dba325c3b88c9f00ca04dc3bc47718c86168a28ac3bb079e14540158c8884932e241248439163e019409b81f30ee21de62f383530b42173c66e86348ee32e2461c8c5f01c60144000800700ca327c14a8ffb159a0d4c3d3882b16da1d643b487ad01362dfc06480cb05522a7c3098a7c849330e462f8b1f01c607cc0328c97049218a45b68417882e1dbe1fd8d6880bb01747e5476d96f6097c5bb46778cee2b7a15cc02b05711a562c58eb30d2a159a3b0c00711c51d76524875b800e269a3a6cf1b094d1b86522800713491b4658281928d6f310c5d1847318991a567ee8e6e8cef2c2c12f8afc8c7319dc31c86948717096c5b142e187160e3417046778cee2cba34acb7d01c2315233bcb5701ce2d8a323c0131dc518ee2f681e3001641c231cc0ed01be2e12132caa1156a099454641418a260504385402d805a2ad2314ceb31d8e3d622eecb3316c211cc5b545d18c522c345ab80eb18a9171e252817a8b4b2bcc5e98be50a8e2fa22cbcaad0f2a2a322bbcaf9199115ae60c8b6504be311a296d0c9166d0266098839680cb019404c852d193a09b462f826920ea2db204ccc21193a0264296826d00c9151610d85a48a5b0194296907b043a43da296d07b00ca313c64e826316da3d4c05c854f03e10f06015802516c104662a2852d161902e600480130185019664e806518be02e408c8c9d18be41d482040b9a1ee019603282ab0171019664e806518be04640328577193a4114032c06516da0f0464e80b90ad630b464b8c9d0c7209cc64f456b800202fc15683ca80cb0f0464e80b900ca08cc01c86e320f1019664b856b187207cc03280431d2e2e242e385970c7209f464f45978b2e34542de8c4f105a09cc4158f31193d171e58f8d69078a0ff46484065992e30e461085c70c72019464f441988320eec23245c78ad607cc130827d189e327c2ee86d0878332741e08c5f02320f043708577a0ea43da1e0cc9d017208d46108577078116ce22388fc8aef02e461c827b046a30841208b1f005232742bb81f3171209846278273193e1adc3cc45a390a63fea296c69518a90c261e183088a131d8c3a943cb91b2001c47f40b9817230e42968c970796317c2848c9c8797317c58f820100a2327432383ca8a5b02e4296405b80b62152296cc5f193a09a41338b6d1eaa30821ecc0510c7502e605c8b6d07b2000405f88ea87b30f6461c8401163e0acc29685a3192e08142d2c5b318fd168e2c288268a5b1d34159440195a22b3c0fc82070406308464b8c7f0ba216942d18bf106f6058c0e143d981722db42008c390a5a2c7c7a68c97040a0f6463f452d8002001c1038203192e31fc3398c9101d62fc41bd8900880330e46108eed03f22c7c1eccbf106f61baa1cbca5f01b509ae2e38930817309ac64e8273193e30e405486e31dc2011401c8271017230846448b1f1712151c0fc8401192d09ae1cb907b187232747b9804319fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2120cdc2070335073e21c81ce8a2b080484f40f980a203e218ac0070629034606c801701a114267868fb30921141e39a8bf088af182c2898de508ae36447318e4089e7001c4c444d999c2254a26bc989109226da269c4bd10d912fe27f8d3e893f0a7c84444878a0e121a0d3c4c5034d0e8e28783a2890f334c40d8d3b1a9a16d222cd04f1aa90c5618a8976889f34ec0914429909a036a20cc6d3209101be0a7806f09b109ae2388007022209aa20bc007133110060c3898687cb26a40038a4a87ab267c0038a3e879f0d8c4d140f18306031c7568cf701e101ae6cf849b00d50f0675e81228727135c51e4333893e2642180ce731ca5017e02f8cda8553134c2434155897604440aa41eb83d6240a152c8df000e232a148c8f9000e234a142c31113bd09e670a893a84bf060c4da425189963a32124c5510d79080e5788bdd04262f2a0f5c8491209071e42489c6837f184c48f41ad800e26aa09dc13b1561064614f8ab08283039c0768ad6826f03ac596413386c60642067ca5d14d210fc48c40cb887e267205dc0bb00de01cc4a840bb920e01d4462407ba07e24ba032c00712f6416c4bc40018176000405082b28003028458f8001000e019403d80cb019e324452180eb0c760f7a067c065019e01ea065cb1f017601ec0658b8901420004003823f0266324452180eb17e22db40e181c1035a02947308ce882670194067c0010806124a065c41700c901ee05d80cb04ee02ec0508001000e30e40678c910266327c03d8c21046a325c31f88fe80f72c7c0f98c390266327c79b87a70eb2033c648805101420004003802900f616cc47f4133819609fc05d40cf963e02ec03280cb04e2313c2018b6d019e325c3b78788819f01942018b6d046a12fa065c0bb01422c7c00080071712032c61c8229192e033c64f8133192218fc1e2841b14661b9451d41338176032c61c8229192e08746108b1f005207cc0a040cf81761164065c1f30196325c58f80cf0c923242067c2031711032e58f8b89009e07cc05d80a1046a308401480cb192204cc64f841b1e621e9c3ac876900ee033c0a78bf1033e06fa099cb8901761fe40658c91163e02ec11a8c210052019402781f304be2db42048c89077e07ac03d40cb817608d4610806503e62c7c201841916da0f5464f40bb963e019462f81330176317c0508b1f0002001c065813718720a4464f81c7192e086432089dc838f032c05d813700c230e209bc0a10002001c05d8b1f18be07fc47140cb8176317c0508b1f0002001c03280cb026e325c10c89dd0c82327c1428428826f032c05d8d2d00c9032e58f8b890176317c0508001000e019461c81ff13ba032c64b879d0c961e12065cb1f18be30e40ff80bb00ca382406540bb98be2c7c03280bb026703a40778300817704cc05d8c9118be325c32580a10eb904ce099813704460a0c5c141378176324409981f318be2c7c00080070f0230e205dc13318be0284000800701760a4464f8137192e190447f4137826602ec14180bb04462e0a05dcb1f00ca30e405d8249192d041e0528ee081772c7c61c8051038e019409981f318be00041498c9f1ff61e9c3ac81370bda02bc6c3825708060fec1ff86db16da3be464483c10e0a02ec1c2874900ee3c2c0838bbe826f2e0c557823907c904ce62f80a1163e00040038b8901c604cc64b81371922192c47f41378266325c62f8b8903e6019409b8401193d04de09b8285072504de0998c9718be2c7c5c480e303e60004003806518721b741248c9082672e240f98c5f014200040038133193e032c11181371922190c20d87e3147504de2ff80648197317c5c48c9f00ca2c7c071804f014200040038ad1159e30e479887710f4e20ac64887590ed21eb415483330bda361c289840307e22db404d8b7f0686032c0648dfd1a52184c36a8a46826704cc61c8223050a2e0a099cb8902660b8414485a100ca179c62f8aaf17062e2c0e686948267317c2d080650afe2c7c28a85ce814304dc1578137026609dc58f80651712105c099813704da313c0508137163e09442a28c9684a304dc0998d2700c9028658f8133026e113c5c48279193e028464b804f04a232441e282a50e261e1a128c44f026e2c7c0998b8904f2327c0508c9700ca100c5b680250281028602780650afe37041dd826d189e02841288c9108361e1c284857484a302841dd80650afe013c20183cf16da32241e0905d0eaa179412f8c2104a2078c0238bbe84f304dc13c8132889f0aac09b441781ca0374180c4171921050658f8b89009e01941fd8c891ad21d3209bc133163e019462f8141026e0c0410582191842325c7ac85a70ca619945b68c9f192217442278b8905062aba227c58b0c6e013c04d841b01961dac3ff844f07761752180c137028204cc1808b890522018433f82830725105e2018b6c860304dc0a0863718be2c7c000800701c60c0464f82a90f5e1eb43ab8763082e325c81e86ce882f013c03286651922106c3c380cb077e026c3bc430181c6013c31b8001000e019432b86531922325c1e287870eb21ec4154413782660a340f9814118be04cc0328b89026e325c1808c9f0cfe10061fd86ce860304dc180414198be04cc58f8141192e086420084170522327c32089ec882f100462f8b1f0282325c10c81331712038c20b8c9f0c82) (q (ReplayFast.packedGroup 6 0x33fc0f180471682036c52f83811e8635dc050437d99fe0c142c581e3008e2d0406d85131b3a0e0452f43058e060c147a985510a9e154c1be87e906f20b6a1bec1cd0db6177a182c70306f217745a28cff06fa011c0f1855120e202cc18245dd86ee1c0a1becb41072d077e829870117ee077c44390bf07022d120efc1df001a002c0f085530aa21c0471082c50db6423218ec34b114a33fc5528b41063a002c021837d1f66036c239837b14bd11ce55b8f8b0bba096c5d1847318850df65a0870306fa1e1a18ec8a519fe2a945a081e3063a15442c5837d06fe0b6c3f487878f0a036a0afc0b91cc215346f88e3f014e057c0d847859f1617741348bb9190e11cc64d478197d62f3c1338bd88eff17cc2b2401180223e722efc0110bbd15de008857682b700440ad436d80220db200dc0110035022e008808a8ef7004453a4779802232023b8c0111c310d9e00883668edf00447ee41538022054a300c0110c011dae0088e688ecb004468645cb8022172a3b1c0111c451c6e0088dd28dbf00446cb4567802233222b2c0110acd008600880208ac31584108871a8ac32fe41028c0e841f083c2b0821104262c522b0cdf918251556165809686230c4460644a9894612a468f43898712282a171c57d006e08441de82e320c5139e28787c7090511e610e8f5288eb11e461042cd8d9e0b3444f436f83a2073478642cd86de22642b281d1039a074c23a83e7059a0dcc3e382d088eb11d444c436f91320dbc23ac37705990dbe0e881cd07ce2e0c0e681d306e6139a166c1d1039a074c6108c75189e2e0c166825906de11d2273c6fd05a1137e27384de885f00440e88ede871b1c040ef804316890e261da898285c327f4145c0071305051673b8df718fa078a00ec9891c2a26aa00bc4030a59004600b888b071a0044455828b02890046008801d01860e22145c38d1116005c45780851126212445340178516005c455428b85161444445838d010a140436f8893116a3b3435d84390c2210ba145c763051615842aa82e10c1e2c4a3b1ce8305150e361c6888a85c3005c145c88b000e22ac1da88a0802f005c22a8763085e0b84145827f1142004400e873101862e823b1c00711151d5e83d874d87ce0e0430c438d800e22821c4c01707120e34858474985920bea20ec40321d5009e0138beb17aa10745ec474387d617ac206473d8c62167a39ac4ff10211c4e733839c8de306bc5c446d1815218e2367c007111113ce2798a128d87111421f8a328d7b3d447ad8aa3067634aa18dc31b12ed1a7624883e70a262de234dcc61174e11cc633459986fe16641e3469989221b8c1f346958dfa0be2341c50f0d3919967198f868587417c6de82c28caf236c1da890e8b1b163426190de8c9336f473b463b91b60214487462d9a66343a2dbcb9b182a11cc60f456395aa2b4c2398a968763021c1d8417d810605f2295c2ff01fe0be2283c45f0f1513660a2890e841f309c641820f1645135e0a2809689a70ed404b420d810a025a101c203041a2bbc10c8bd0898f2ca4590847315d912fe4f589af12ea21244f4448793ce0ed44bb420d840608341058af488b3110422688d486730dfc5e9418193a228342db8a02828b0d4c19c818102890ce60c0852a828b28ac0a284bf0a023c7476686bb097a110c3088a1908a628720c0c353030205147098a8483030ce41da84bf028a060428084591d7220920a2c085136e02144e58145076a131c0428181090d051619c80851366051449343398672289c26983391c260d4c54244d38c920ce619c8085076a143c6f0869109a63c6426b44d3876a04a426386c1010a26dc04284878f1a195a19cc4d90672121c269808509af0d4c26b44d38a4a02140de8e1317e21ca431d4487810a12fc4db80850ac6249a19cc487144e021425f8487076a0ce409486c1139629fc2698a5a8673121c0428339127e37f44dc44d9810a1dfa243c4bf076a143c26c84c71bc204a434886c1090e195c6758f1710ce360c66944d986a6149404281bd0a0d12fe1a9862c88b3353c5014339810a1dfc0428807076a060418186cd08b212fc366850108b212f482a84d91032206c08287c31a76353417d8ef506721bc222cca5508b22542316c62d1231195e7bd869909b118ee6d78962897f1a4425e84be8c5b021431d8e1309ae289a1dac34b076916d600a883a876b16d41da452b810a135e26b8a28876b02144db80db096e14041da862d0a55177e2899006876b036c2ef863a81af035c1da4653807a00ec17f4649810a272a23ac47518fd18ee04288e08c2f1be469445b58bbe036a27dc1251f7501ce03984fa8913001c51e43b5876a2f8a042c3570b6a0d44003889f0c92122431d8617010a192431d835103020f92324c64906a214040038a41197a18b6316881a8c930d4426e463b86a2001c26e8a35089235ca314c73d0001185e1a880071202439452445d583a6380a243c4871445174e5c18b791df112261ab84890b6b0d4430b44898912355440d8d3b000e0d442808cc5120112261a884888ac702fc76a43c78bc60f1a0b2c63f02c90f5e05386d081fb0fb407e42d784560f5a042c5630109047616b811c82b308640ac4251836a09422d9c2270e8515d6110868289c311fc5a3406989c23c8a00dc01b00d11516821869a8a830b2c3b2408582fe) (ReplayFast.packedGroup 6 0x14220c5c115009a336426481af00d6163413580cf06d2118428e83190c06195419883ed03161b4414a8ce306ae10241ef83db1786088411584a1169a347c65c8faf077a0be2198c0c30c710c6608a804d035e01ac2c6826b019e0da42308a530d32189c310831905120cc218cc50b0a3a0fb40c58413081a4274054839b19fe38cc085801b1a421ae411b8118822b013466c84c900d6163413580cf06d2142c230851d055a19ac08a831904ba0f541f68e33081a0e6c67f832f1a910f5615680c306de09bc697425d80160f52085caad156a0974562404d99b206bc035858d04d6033c1b4850b08c2173408a85cd0cc619c40858f550d320104026832f0bb1042e0858136863311a4283839906310f56007800d0e2506b6035858d04d6033c1b48429087e0f5451e826b000e06b4843891e885301ac0678416835f06bc03543a983a215642af85ed0a890dbe67f8dab082107d602181f486632d1477083e680df123c003806f124107d601e85d082473c343358d2e819f06dc1d4406b8246033c03584610f3e132c6dd845b07d2189428583311c82103c3358f0d0f6607d43e5836f0ef10cc61f4846108b61e7c2148ecb099636ec2858e970a9a01140218331081a2e4c331871c8853132c6dd846107d21894285861f0cc2195466a841307ce2be42c887b303ea1f2c2b241238246033c22d850b0852090c4a84429819e116c20bc41714690cc61f4850b08c2379431586810cd6335473184128247033c0a7806b80d61ccc31581bb1f05017e1f4850b00bd033e198826b0b1a10a4003844f0c4609ac28584610e66118c0918c910f06395c067444f8852001c2858461137626fc3998463109626f2214c9690852031c198826b200a1e5c43b8d59135510a6198899d198e113c3c743318b1a299c19884290c351c9e12980208c3716341f244298a1616342318a5a866316344e5850b0b1a0cc412183e4866316342308961018e10fc1dd80711632191c78f8b8484d70d4c23087270a160d7429c406780ce00820eac2eb1f6d045608a8983022a186c230826b06c632e41988c0f03aa25da1b1c733085109ae30d858d08e204c4359832d05a9045630d850b08c21634135873308c6213409886b306c61edc08a8b9b177a07544f747b7812a29846778ae884d7186c2c6852504d6130c59e80968f4b0b54168813101fe1f02135c6b30262001c1b18dbf04d5186e23087a517ee1c04208448f8c36123a3d8c34701791b965508ac504ce2ad2130caad158a0984550431987be0f6c71f84ad00b50b3e40282cf063109ae1988cb917620b54135897e8b6b1ec42da8b2b01da2dc22dac0e720cd157637285b5060d14e629c855d0a7d1e7e31582871d95188e31189ba86330c644a3414189ba236a09bc13716321edc0a08ae2826f1e7c09b45618ac22bfa3e5c6a51e491f260dd853a8eb7162c3ad47c7810a25b23e1c02b0a211e8602887a11ff51dfe4c980851489171e24b85c682832b6c0a045a18b421dfa3dec6db20511eee00389768adf1ce45ce430191fa0214468405f80be0c04048405f80b2017a1dec68d0dcd03361de80310ade03323dcc16703851ede07380e115b91e7e072879e826f2cc40778136884f147c21347b587fe21823d8cbdb1672037c5b947af8f5e28e422288fc8f5f113422088fa8637001c18d47ad800e236a36fc6df06bd1eae7d9828100163bf4123479f95b62cc406e8b5a8f2b00044138c5e8f270bbc09a418d831a3c545dd47918c96325a3c6c33907051e2e2ac83eb0ed5137e2898cff03c6137c7cb475b8b0a19ea347c5b10ac9185e661840c8a2315bc1de8595204911d62b783c30335077e4d3817d03be1d740e383b508ea14445418915024634ec40d86c118622962288c1830a02395c424878310ae244a23ac75d038e077c1da851115023c7425a8f17073211f20efc75d038e041404289c70eba42440e3c9a714f215540e3834b141a185c4898d610e62143484d88c306c604445df8e331cc2077c23a8c4e8c2f283405f8a2302fa1a3c3ad8b6d160a33642588b1f0c2e426c1b18ff50a0a2efc66281110f0639ac4af475b8e6229fa347cd611c8e2a0a30bc95d00e2295a0e3ca79038e06e4265891102fa060c091814310921e0c67a8fe31d5a29920e3c9111502071c4ad81b7017e2cdc71a84b115e601c452a45dd85da0bac2394475974211d42ebc2ab017516e627884eb09ee029c41f848182ba05d21adc4810f0d05f63ad89c706a22922090c14906460d6c0bc817d0242034471d80208a5f0e844d04381955a2ad412c8aa086fb14343844339847208dc10f831f013e330c1be837f17d20dfc579837f08e22f9415c87dd105614bc19c437d803e02820a2cf2711d102de1a580b70176099478684911e9e051437f8616863b0cec6944145816e3be405dc0bb028a1bf418e862d04d20de45f5431d817605142c78f5306f22cda0a2c0bb0b1e3d0c05080bb0b1e3d0c0a28f0b063a33fc6b082af19b22c7c2eb8c9718fe2efc6b485b8860b3d0c05041df9f661a3a0a2c34b0176163c0f1800b1ea605147d98ba0828b0d2c05d858f03c6002c7a98f43168a3974383850d014102ee18e8cff03be0c142c58f5903c637dc00580471682051406d847306763eca03dc0bb00f50516182858b06fa077c18e83810dae05121c0c3050b16))) (q (q (ReplayFast.packedGroup 6 0xe340678ab508d2128424b87f71589033e27784e30bf61c241c685910942125c66185a1019e209c1f1845d159e0ddc2f045a1871a33fc2fd804b039a11bc24b810b07c22a2c1fe80a900420ec41118aa6892b125454c458d8b362aea067c585019d152654683e18a922ad21c6c38d08ba117c27684a10946138c24b858d082a162c2d083e10d7e3d0c12d8221155a11ac2dbc2890b6116862d082350566116c28845a18b16096c556846b1dae172405d81e31fce002c7d983590e762ae22c6c38d080616347aa82350b4116b62e38ac5156a0f24564863d12b516361c6840308be128424b83e10b1a168683a810a8b1b08cc159854586ee2b3a28bcaad04b72a3412d8ab487bb070c54c438d8942125c1ee8f4d07b50e2e2349030817b11a46948353017900c601886690cc619541c6838b188e09e4625438d8062096c1c58c5b04f2315a16ec2cb071a027c5af82dd166514461bb80a10d7e35f2283cc5304b6310a25fc5dd1e19123e1bc837517410cfe19f864b0c82323a19fc33f18a912061bb848a88fb0ddc1b98fbe871731141c58c54887742ec316431f83ce0c7c0f142039e1a2ea4025804708e6036a0dfc1bf1245068e17e8bab00a5030e77e8616804f0ddc3a68f0d01861bf40d180271d3a102c2048203084704a486642038346009c0a2874d0cd20ddc78680c30dfa0fe431284091d3a198c5c987290e660e0455181bd0405091e10d851684070ddc05c8b05029a091c71f82030845091e18f8247091a13142d644239e5612fc71f83df1012239c21d88e4839f0f5c68f41a38e9a030c2c386fd06ee0e047868aa30d661abc343840b107e0dcc7b3402786ee1d345518f0d0702030c37e8145004e068c3528af90ef1068e2c38e991a3d009e1bb874d028a19a45c986630e66030c1c08f0d154613a427b883f081243340d181bd004d068e2c3860303161b0435282f70ef221ac0e7414586ee3c343a680c30dfa100c5c984091c9217a47f9840b03460e04551883f08463c447b786c108fa332c24d8ee5204e123c1bc837314f21dcc246814488470ddc78686fd0812102c8668f10867f18fc62d40c386f20cfc1b9874d06ee3c342118381154603cc06183771e1a0cfc1b9874d07022a8c306840b0a0e20fc65a84808a0f1c5c1a58fb4867f0ddc1b9874d1e1a108c205838115461444283883f09ee1c5c37c85091f6a0cfc17c80268a2313ec0de4509881604e437c8d1e8a0f0bfc01344fb8e9a13861bb8f0d0816100c26b840917f62c147fa847a89af06e47f042599fea0962211c3730e9a0ddc78686030812102c397872907022a8c21182ff05f220fc19f83bc8847014c23a82d50d06108a260c33d1a3d123e31f864b18b511ee786906f04b33c3406d84091f161adc12c85b688eb0b2c1688d1b05a90e7e5e78bed073e2f92231cfc30495118663d826316bd00ae1e184a70056434222cc03504f1111e31f87c28883118422c8445133510f6220843d088e2812220ca01088227fa230c45911ad116e05d8ed682eb1afc1c88174889f149439581c68867397427c4067894a1284237806688531c3c5c343d58eda2cba1cfc037042209e2061c0c30816029c65a86f902710e462c5804703c50d6e7f98fce864b0a2c4bf42e185c20c941ad848b00a6007c76b8cc31a62402c3c2828b01b627e21adc2e10a1a0d6c3808d3119ae221a1adc48b064b09bc170c52d0e0242fa029c00f00a50a6e2f6907080a70b84157805305c2069c1bc8026834f0f545c1405385c20abc02940f3807201040ba405381e641d417080f31986014c0d3872f09c20d2c603800b008e3ecc83883910535069e0d382e085371e141cf835a81e70b8414d849101e6069e1a9834b034d0a6e17085ed06a62dbc1a581a70e5e3be20d3c2e109ae10cc4be89651c8e2612029c43305c20abc02984c100a60b841578429159a1e02079c2af0e5e0d2c2274053a0ea0b8414d8325086623c40de8cc3055e0e0c0298287069603cc3d5803d1f26389c0f380190c8e04b40d38786885310cc0de429b91e20b84219842908b60a6c15781bd17b1116e4e789ad13a624a2227c0a91f661a72219c35105c10e361c68f0c88530d4c17044218516025c4bf43d5a1ee3acc5d0439d98562de4248436397063ac45d043319cae1f3c6ff4319889a233a152c3991b162c3c23d86a107d6159213cc63f0a2109ae2a8878a80e710f4039425d84021b72121c02b08e908ae34687b083d707442d041af864613ea0d6c5d50599062e0e986890ac9022e264808a822b11bc58840cf8baa3dd2037c7630e0d01ae7828d1c801f0454035800f08c2240446d8363019e406c470406b80de01ac08ac007001e236a037c00f04d6142c2c68243019e232445b88c7109222e2035c26b0b1a01ac1b4894680d7003c135858d054a07ac468400f8b1a09ac03580cf06d201bc00789468197357c13c400f80de003c71a84610b1a09ac03580cf06d2105c71a807117ce2bcc21f805f147901be0078e3508c201ac067800717ce43840658416809b37a4206400f809a11840d78115001e01ac2c6826b019e0da4156809500de06b458c411588c20fa466d8433093619846dd404d801e06bc035858d04d6033c1b484610c7212c408c400f80d6142c23084c919b2013408a818b0016003c006842104ba0e741fc803d06ae) (ReplayFast.packedGroup 6 0x57e15782ad00360ca4165866d0cb2199c3358c971922327c5b6820f19fe3d0c1ef8d6902be2c7a107cb6d1afa3084138826d005e15c45c490951871006e00d820e819f0abc15682cf065e083c156826f0e3e3d4c067425b9ea63d0c56f42318bda35f210dc2711a5d083e3358c7e840f07041894205960a3e1a0f5c31503d505d639c84e4803709bc00d416b84561d1a0afc0eb0521006e00782ad062a0abc167801b0cd635f40f5817480370ab415782cf033219ac333821b040a2a741038f590cda196405c800f0c061824205840908463d9c730820f02be1ee479f816b15320f6c41f83af00361b7a107c231041e0722118cbe7073e2fa2102c20500a5086e3358af9039a35f20ccc263000e086c156819904b625da0ccc1990c16144c6ae82850e0506663058513033219d411842859f4e2de438f4263855a086c00782af04c6357412d81c917c1098e80f82af06be0ab400782af026a31fc12dc60b055a19d4338819904b61c7c13680a902ba158212dc04309bd066602b8198846319b406781990e0e1c0c2c781e30db6002c72e421b855a0abc1028053040e0b3c23f8a41001e0abc4c98505148a1dfc25b81c113762fc4390885b1499081e1568314840b0c6c14241eb8efe07020e4c1c1026b1f1c4ed411b984e2ff41038b0081ef28c42249036819f31ec06782631881033e2308b4e816b06ec16d409d9926151c643407596de0f9a036c5f30bce0f9a01ac059004100ae043809d005608cc6398ee0805702747b9806d006a11a404387b309de138c01585c71e161c245628abd157e2a24561807501ed00ae04e8f7308a200ac01a8469010e1ecc55f8a8907922b0c1e1894c813b033c036c469010e1ecc27684e300da19b4207806d0cce128c25084ed0cda19642c58469010e1ecc0e6846d09c611e42d8836c80db00ac234852e805704d405a802b013a33f4036409d813a02d47598135006a00ac236846f0e9102d623480870f6613b4271840f0a8a2a640158035013a1afc2e3858b08d2021c3d981cd08da11bc33681bb0566087408d86150d6a076406880b4826b072413981348393027404384a1094604d42358f63046a1dda09ac02b013a162c23480870f6613c4277846d069233c430a402b813a04d41c8821d046a07cc35f8469010e1ecc228814f157e2a245618aa900a200aa09ac1cd013a1afc0238391043a046c13d80b589e213b405a411b843a08d425084a308d609cc2d8409d88d211bc04e811b026902d605a8066826b027423480870f6604d41768614826b11bc23682c50139046e02382eb0269027627684e308d2021c3d9809d082903de1e183090bfa296a04ecf73006a11a404387b300da2af455f8ac300ea125454483c30a8e278410e8aa880eb086c1028a890b662aa2036c03508d2021c3d98abd0c2a2aec2c784790b3500d6036823100863d6474b8ac500da08c402181e30aa22fdc17280750fd22ab44528fa71ee611a404387b30c2a2b2c55d8a9315862a4407b8abf023a00d40a78095151100d61c2803505721a7c3ee407589e213bc7a5406d846201b438080ce80db08c423480870f660b2c17782e505e2033c1378aad00da001c5658abf0c2a2aec549873f0af2036c4ec80f7145e01d4345406d8b16078c0118469010e1ecc0e48abf0c2a2a3455d8a930e7e0e144cb8973013a03dc03680750235033e2718469010e1ecc2768414810f021c0f58231019d07ae1c6808703d6096c67f82370472152c016425b99860e320f5c38d0096021c234846f0f25021e1c6808719fd033e67f838c810f033c37484a1092e0ac4043823504660f8c22f82fa810f0bd41c6804b039a13b423784e3071e096c0f5824d07a2021c20980a9004107ae1c6825b071e11a42c8846d1e2617340f583a90b590e3e17a838d019e1ba425084a304b60e3c76b83cf08d50ac617a80cf0dd20e342c881cd08da128425182b104b60ec41c78ed70ef22b042d843b1871a330c1d482b104b6012c2c881cd08da11bc24b802d07fa02a401083b1010e17341da42b1871a164441383770562336400043cf8b62195456743a9871a330c55e82f505d6163217ac38d0942125c10e82230442152c1f183fb0a91033e06782f5071a11a478985a10b2211b478583ce85eb0bd4250849707c60e342c881cd08da128c2718cff104e088412d9075075216dc2b242f5819e11a41c6859108da1abc1c683d107f6168427784a51bc6172417a8ce9071a0ff422e802d06ee0f722e4c469071a164481845a188d211b477b40cf871a033c2d0823919fd16861c6804b0b22033c18f84a1092e330c67f8323046e0f8c54c845d03850e3e2508469092e0e343fb8cff04b6172423540cf819e2144175838d08d20e3c789846d0b220f3e67f85cd0b9208d412d846b076b07ac2d6425b955a042c204825a871f033c42882eb071a129467f902b071e07341c68469009633fc237846d059213bc25084e3092e1c243fb840907f6096c1d8872715590e3e1c68469071e26a41e7896107ca06541da880114f6336471a872b036e2a1472b89ca87c30a045a242fb88ba18a2067c0cf052e0e3402581cd08de125c67f82fb02160f8455e8abb151a0ff405480210762088c2cd42fb871a330c17d8cff019e0a5c025846908de128424b840907f6096c556846b0b920f8c046812e819f)) (q (ReplayFast.packedGroup 6 0x2dc344837702061bf435e8acd004e0d541a68c0b023a0452081c37706f21e0205bc379016d02f60b5850f08d20ddc20483f51ea213e437c83470d1a02f205bc263016e143c234816706ee0d44013817b1b0a040c24c817706761a34694417b8812122a081c50f090603fc1738d19091502de0b3810304c602dc1b98475159a009c1158389057e3fd417f40b78902059c081826303a60ddc1bf824f0bda091c12c82ff1c6621d47d9865300920d1c15e817b209a361c39285df03be169c12280b7090e0a745aa425982620b541c44247848e06f20b4c43d02d1091e0b58d2b068e02a41fc840b0a4613e408a8e6108da091a127c16704c60ddc7868b0504b1091e17f82c484570d3437a417786761bd20b3c10304c60ddc0bb86ff081610142878f0d0bda06cc1bb848b06ee0dfc0b341b3a09a361a0b3c17b02ce0b5417f838882f710dc127817a82ef0ddc0bb8f0d03660d1c72e80190d2506ce131817706ee3c347a88265063905ee7688247090d05de13181b307f208ac69580a9068e0e1c0bd8d1f095605da0bdc4a502ef0574730817706fe05ea115c403081206cc1bb8aa3004e0e043a1834d06aa347c37c83bc83670ddc27484f5020205ac0138f0d036616e41908c3e82d713dc27584f109d205aa081c26306ee14741a987310a16040c26b84031e1a099411587b502d70d14694410384c605ac081837f021e0cb2081c16b04c61e9408184e10e661cc471a835b159a11f4170410382d61cc413187331fe6142c22783530a3a0ddc29b84fb0bda08ac3078d8715ee0d144288dd9020617bc19f8ed084f302a4726416b8e62098c3998ff301f6142c1a9851d06ee05ac17f852b04f206dc29b853509f617b43078d871fee162443a8e0f1fea194c132840f07be0fa43638ea284f305ac17f8263021e38cc14d84fa82d70dfc24082630e621ccc07d850b06a614742018b050a760b2424b816b09f5099e1338c9a84c71664131426b85be2e92133cc1f04ce3172131c37707ce0cec1bb83e709221fa42af86f484bf1284236868e840f10644d541f1847a048a0f5c45f0361077676684d5055106c626282a50732171478441858362061412f41b18802259a0d1c671047e0aca0ccc6350a3e10ac27c417f861e264a0bac721148a264c4dd8e13149905c635889a082db19c44a5416980a628320b1c441000e1eba0afc0af014a25aa0a4c5870dfa1c6c86741358a4e1a0c68c412380360aca08ec5e90dcd046e15182a11201040e6908d1f0b2503461108f40819f240451e84450eb901963618a3b089628b202bc1b509960482015c7231f3d006e01580570b16006a02bc26f008f0abc00780650e9d00ae02b80470cd600ac00782af0235011e0678609008d033e02b907a80d70eac383405780ae011c015855106b21fa2032c35d0055015e02b826f0245018e0e0852c80af13943368667055e0ab46be827104da325c5b68c2119222e2461c80e103f600ce3b088cc8057003c019802b00d6018c02b8357008e154403284e500f31fa483d4065808e154c15782ad0b0e294202bc2af00ae1ce2031c03300ae0abc1568053064e0c442124033852e0ab4157805700d600cc0a4802b008e153c3048063017207c4032867104de41ea032c0b90c5e1bcc59f8039106d018e023802b00ae0abc304817480570ab41578057008e00ac035403380ca04d2015c58b0e7200ac019814900c609bc619406380863b8474b906880671ce419782cf18fd00ae0e187390a9e154c363802b03d631fc2c28cff0a46153c0b8816d00c600ca035c057055e003c14c4057808e155c2a9854f055e0ab40cc877100ae19c4396872106520cbc3638a9d0d523884035859300f2081c0238199055a0abc02b832f0a9e154c39086c706522a742ab87710d52388403586710b2601e4396901102bd01e60a4854f0aa6155c3b8826f04f634bc13081b10172058c22b839b077101ae023854f0aa6155c3b882af055a066402b83290d5238841978a9d0e421b1c39686710cea198467f802b03ba2294172826302060d7c0a480d1060e06c4375816307be0ee405c836e80af181c194404780f20ab40f181e100ae19d4035801b019e0abc007804702d233fc0a7831518fe0bc41728c9d18ea3284644811d177d05a64c9889b09260c0207bc7bb13bd01e602b867500f1015e137805680f3006c03584e480af0ab400d806b00ae34ba035c079019e003c0358721055a3d4c00d82af06b203dc3f4811b86ba1d1207bcb050abe0fac16485f901521b8c730817f023501ae03c86710cea0ab400d80cf055e1ce40cc832915f202e422b851300d6335c174826309ea10d43b2406b8a2602e45828af9065211fc54e8f5302be052413a816904c21bb407b8021014e0fb430c876b081a1bac0b8806b074d03de01c804507be03dc003862f0e3a25ba07bc0f7060105a637185f70869057e57c874503820f5c3f48a9904d5046e7d481a280f30ab47a9801b019e053c83d827104da02a4371815d008a00cc3398c9d192232245c48079163d00ce64b8c891872151c58f401b855e19ac007801b06ba226a00dc0cf02be003c1568f53055e006c33686590cce19ac30584091136052413a803302da2cfa019c03302d22fc2019cc97023600cc6488c9f191230ec13c411b8ade30a46118c2502361162131c26f1775) (ReplayFast.packedGroup 6 0x306a08ac66f1939034603b875310563cc41408c36817b00f406882210a9e078a036c0b9123a17bc31a83d70eca02f4036410381fa327207dc283186d03c622280f081b7003c76b40999e16026406d80fd1df1036e78580991e1a17b407d8e491df2003c39c835d01b503ee78580990dfa3be206dc1c10915026604c86fb1e16027c73040b795460e0441f409f8152029c55183811a3d026604c8f0b016e39245518381081617a441f4099816e3c2c5c186fd0c06026457c858708163c2c05b838115461594343883e8133102c204855b0ab2198c78580b707022a8c7d08e9d08460bcc5a68f3b1cc202641a582ce813332d438b86e680f32a8455f8a9115922d64554407583822e42037c1c10f0101ae1bf8068806b2bac5e08bc50a8e2e7a018c039014a00d200fc0751952329c31e8c68801b3dfc0dd4009801201a40ce800d06a60452006c031003e003415581e0801b01ac0048069033a00c428e806f0d660e2c35a800d0a1a225c36b83f1169235f41a08d2880df0024034806f0a1614fc1fd90d7033a0262037c009062601ae004806900623ac4037806b20f500360048069033a00c416686b30d6a156c006406b815241c40048069033a01bc054806b0d6600c4758855f00f20b4465982d480f30024034819d024d01d66568c5e80df01a4201850b0a7d007e0048069033a049c1c140098012007c007806f0e6201d41ba8ef880df002400f803106f201d40378009003e0de42728075801206e40ab4009837200c409883790012078403a82ab06c501d601881e7001601d4359829b00d714340354075806207840f3800b1d62330c06d82ab05361e12037c2310c1d00261ba8008801b1434037400986f23be40048379159a2e0a004c00906f20f9c285839d0d6500261bc81b700f21a6424882670e06002401c80451c563cac0068119195d0036248850b0d32003400583e70dca06dc28e83f300ea17d427c8255032501d603a849080f30de401885ff001e33642858b830bda183c6ce8d2b072a3eca018c079003e162c2c7809f06ee01a429b85310372036c0988030813f01e400f80fb013e06e4098409f80f2007c07d900b013e3ec207dc0fb06a6149400781c700f2163c2c587030b0a330c00f85510a9e38ac86b86351956036c081811589a6260a081c6a702262a1a07dc3530a4a003c0e380790b1e162c38185851986007c2a8854f0372036c0818e2b19b218d425880fa820701e400f80db03720d4c292800f038e163c2c587030b0a330c2a8854f0f0a1efc7158cd90c6a03ee6558caf098e33bc35386970b3901e603c85871fbe0b342a785530ef215fc2c4860d01fa435c08e813101b6336428583530a4a071c09b876702060aac07d4103822a3a042468102826f01e42c38fdf01fa049e86b832c823b01e42c38fdf01fa435c08e832d0f4904761a982cd0a9e154c03c87790a1603f429f84550a7a12d420190d719b214940e385fb11e233bc5018a070546194477c82ab030101e603c80fd86f201a203cc0790b02160c5fd80db1dba139458285270a16158c08e835309ca336405c854f00f2160c71583b920f62c142c08bfb01b6149c2b190d70a16154c28e81b7029a03f420685330d8e12ca03cc551024e06e409b84e5160a34642858c6500f104de2c984e5008a1b8c83d4127824e164c272840707fa14fa093c4e5033a154428580798d6630ac03c411d8a3a02c430c411583021edc34d82a3119d03ee0dc86b30f4a04c406d8cd90f6e260a061c4690a3a2fec1be8751035606ea05ec3eb0c9902ce1a184328163154483880b101660d0c27c83531f6902b662c8c930c823262043c2fd059901a60348087159a02b205bc0a91cc102b6034808701520ddc7708780810f01a41bb82db004e10242018b8d179e2f7c5f28f5917fe2f840438af304424312043cbe7218a07cc1118be9088e0a3c5f6406986ee42f41bb8a99153602b424580fd00d2021c76b87330cd20d0c287829b015e16d432b408781fa1bfc1a1406986ee02b407e8a9b09163ecc05780b1051202dc398872f0df2049c37f80b1001613e4034808708ca09e205bc377015a122c7d980af1dae1ccc33485b509b2236a056cbeb17b209a459b403199861e140218ee10156030a013c031004e02dc0ea840b20de102405e406987ea0fec3a88b4b010e0352018c02703aa02b40138377016e00c437f81d506f2040c77e83730df21cc40b5835105360cec14383ed1fca34a41c384ab00d205e406d80fb07f62a52081c00b0536080a056c0310dfe009c05b837704063bf40568103097e036a056c02706ee02dc01886ff06f2080c77e8517151e1be405d873107f61d44080833d022a0d440c980ad01f504566f08f850f6503ee2da88c511b6243c6fe88e080630de407d84050062045423682bd0d1a047454d8d28822b045408ec379087503ee1bb802700620bac05b810301b611cc07d811586760b2400c8fb28207143c29440fb81f619a401882bd004e0bac05b8fb304f2143c05ec379072d00c601380b706ee330c7db87011dfa07cc01e90d3013e02f42af80fb03661ccc3348053049a00c414181370cad00c61bb8ab705ba00c428340bd804e121477e40b79e161a2417686fd1072330c273402786ee02dc0138f0d092217b437e85871c92062c3348aab017a143c13c829a804f)))) (q (q (q (ReplayFast.packedGroup 6 0xdc01f8b4500b2017601e8e9680b300dc01f8029204602f461b403f805200f401b8c591e9a324c01f8237044231ec61b8055050e2e1a02ac0290f3a1ea440a856d1936389c1768bd6807f00dc30880291e9a02b4649803d18b2078c2b48287170e00fc28a8c36807f02f40144037805200dc58e803b8466042201bc0370076321c1fe8b6701f209b461b802f04e22e1c06e84dd079900ee014803701f2048c11a8c9304da151c61b4037805231240848233163a087461b802f1e6e1e9c3ac82350ae603e404e83fd16ce09ec5c380dd02562dfc0cf814f016900be01781f318b200dc01d8119163900ee014803718b207cc01d8575186e080401f403b807631ec0b981f3005200dc021808f18b22b1456380551926080402e8c3680ab07cc0148f55006d00ee62c8217042a07f46498055163900de62c803b163a00dc63d821703fa324c02ac22f186d00de014803b163a00dc5c38c5916ce037c0f281f31e86229467f8ae10f0a0e8c486403b98b207cc014821903fe324c61b85851d5500de01b8b1d03e600ec0848c58807707cc10c81ff1926018461b4037805207cc01b810918b20734018803b007f3d54649403b83e600f47d5814700b2024c2668ac5158e08047e58c36806f00a40178c59168a0a0c61b8201026100be0f981088053306c01b802f005200ec58e8059007e086c248403f83e62b1456386cb192607ec10880c9186d00ee10581f9007500a601f83e7092200a48328b1c8053015461b8beb006e00fc0af849107ce31640178c1b158a2b1c0148ffb0f460ff4730879b190e2ee42bd857d1936075c16582d318e202e403781a9160a287c1a38d0080df1244795810308aa01ba02ac037007e0a0c1f3405188723e5201fc27b006d00be01f8b1d005e014401f8b1d00721242028c0f903e100be01b8c1b18f600bc10481f70077316413b8c36805f00bc649803f163a00dc14383e701f20904091402f806e00fc58e8c7b0076323460d85710b2a18fc2dd8c1b03ae00bc2a68b668077016460d82cb0cf20b641668bb9007603fc21780311a5d00fe01f8c59191a00dc02a8271183600dc13b8c3703f200a46248d2f014a014407a8c7b047e0422028cf370f4e1d642f2805100fa01dc21f844b0a35015601f8c59183600a464680370c22324c60085710b2a084c1e285bd105e1e6c83180f9024609c46978165014a30dc11280e118f500fe01b829707ce03ec01b82970922306c1058c8d01de00a43d083bf1cc6321a01bcc1b007e00dc62c83e700aa2c74014820b019a013e62c8c8d0c862e1c07180a9158a2b1c02780f518f6034461b87a101460efc2ed8c8704ae101c1fb834281a331646468643170e106c07186110fc624247ab88e6809f038c02780d0819b2e1c01b8c5900aa2c740718c1b041600a4027803f07ce02a4089814f023a01dc61b87550f360ff40668c8718f615f40eb80e185b20382089cb87006e316402a8b1d01c6306c1058029009e00fc1f380a9118a0ff4643857d01ea31ec0668c371e5a1e643d187df1cc2321c5dc811315f503d60a880e19cc22ee2066c03718b22e1c02a8b1d007e0ff464381591926038c60d820b045a033408a88e8819b18dc7f3806b193900e601c869881930b5c63d4055807e00e434c80378c22015458e80f9007e00e45c38123006e07cc1138241191a300461b80a30bca1b8c624403780aa2c7401f8b871836040c1fe812303e2321c0f9822718f600dc2be8c371e621e643d182cb05b219e43ef8bb90cb611c457d4055807e2e1c60d802901f2048c58281f3019201541fe8c93190e15c42ca83c30b7e129a02ac1f3045230dc79887a30f361f7c1fe8055190e2ee42be8afb0082075c23887fa81932e1c3088c8d0fc6039420d88fb000e235202ac1f3047e08a41fe8c7b186e321c16c8b52807f2e1c60d8b67092234bc066803f163a03e402780dd013609b461b81f91e621e9c3ac876916fe03240a7819f03762faa01fc491007e03e47a4403f9a5e124460d8c93007e07ec09b403f807e321c6498b671a5e124402a8b1d078641743a9882b1e6204da02acd2f092209b401f8c87070a306c649857116ce00bc04d8491038a30dc02a8f310f321e8c165874101ea03e40f88c7b1efa3c5433c403f9926124401f80e1163a0f4411e81cb17d5038660d8491042603843a9882b1e6230dc1128109824603e61bb8c9c81c32d9c06e887f1836084c027857109222dfc0708bb917d60dec07c8c37044a048a07cc02f0136071479887990f4604243a040e19836084c5b38b7f029e0374027802f10fe15c404d81c50092038461b8f310f321e8c165812d0e810386697826d092100fe60d8c930ae22d9c0178d2f092231ec108803f163a04dc06e8c1b18f608442b8802f01f21e643c48bb91efa0eec7b6403f98f6306c01f83d11f3630dc3cc82d91efa3db45dc40cd83a22e1c5b3809b0c223234070841b02ae2c740b38c9318020334643803f02d631ec1088cbf186e089c2ae88e682d700fc11e855d003624220b3c157163a2e1c5b38c8d01c2026c1368c37197e07dc63d841107a605b464e4157970e32345b380e1013632340ab81f9026d055e5c38cbf026f09b461b41319e9a324a03fc3c500fe170418b8bac825b03d409641279926090c1fe8c86823b07fc02885ae823308641058c931eaa) (ReplayFast.packedGroup 6 0x14d425784a1076610b47e180d300723b04268856b0c7e077a01ccf23160a20fc0c986850aed00166978005007238ac022803f1d2e420a01fc27d07cd00e6018803920f5001683d8031000a00e63a2803786ba1cea002d07b04c20f9c697803100023c8c2898005006e012c0ef86190a6e06d4091890115f22c143768065088a00fc4c689430e12362c1d081110db21b5c7fa85cb0071012e01b907b006224041f381231a5e02e40258f2b0852186429b86ed00ca03940468714806f00dc003907b07ce098469780011e46144c09180b91e5610a402586190a6e1bb402686f7196a057438a80e511b5013619185130e12335c36b8e76809706ec30c4037800a00c40ef907b0002186429b81b50dda00dc6ed86ab1b161b6c01588be806f34bc58283e702462be483d826100023c8c2898ff5006e00fc3848cd717660bf201fc5130d461bdc65a804d07d6022a01bc3e7052e00ea018c60b006d000e1f48f0080030154001804f1ab6144c3828de3007e00c40258d7d00022c140c6889a800335f45688001159e07c441f8d1f0d9204042a040558006013c76185130e0a378c018804b0a3a0e2c6be840307f2107441f853f160a132c830800d1a01013e00180310db61b5c83d8d7d0df63bfc58282c6808f100c6be403f9706000e018804b007e144c001860b0dfa1be40238055009e046c0ef404f980a09ac60440478096011c01f8031009e000c37e80610c161cec28e851306563f8458282b70582214419e87bc80c3012c02381a30ad6013c76080030c1600fc0ef805d8c7e09f4268405997f61cea02ac0b71e19011e00186fd00620b5416880ff008e102409a4047874a00fc001860b0062012c02340538cee03941ea400387ce012c001871103461c7c3388031007e011e39d85250aaa05fa001c3e7008e000a026c523196a0132001c04f0dda00fc00181de80a30194480404f80a2013c29b861900a2013c00bc537002d0146305867507cd013e02580508063012c02780530062014601f873a8063012c018804f809600fc2928420806300c444d404b8eae015437d804f009600fc30580090a2635f42018c9115a201442348cb502ba000202ac04f1afa013c1a7804b0eae00fc2018c910812100c30580090a2601448378d8b21da01040b4849b1d2e10c2028c1df0012134c18c8980809f1d5c28986fd06ee1be4786809f1cc211ea025c75700961bf4035802705a1012e01f87570c16077c3068009059a35f420183f91922012c0508ad1159e05742a68441014e1f8c21885ab0ed5012e6be804b0eae00fc289820d15a22b3c1618477039d012e3ab860b0012144c36d834d028a35f456880a1159e32d40ae403f807e012c392837517e1012e01f8725170500fe025803f07ce3c34201833700e9012e01f838107ce148436a8f0d1a3e06241fc8403013e407c2898c3f016e05740d5804b0e4614fa025c03100021bf45d5403f809e048c01f81f1047e089430c852d0812169201fc12300a2013c01f86d5059a144c30c852d0c0a052420180f31b5a2f9c0a9804b19ce05a2028c04f065632e45f0404f86ba00fc0e0404b8c6609ec3f1403f859a001426d8605029100f60e980868077001c46d89990efa248201ccbb700071914001403780360f9a019ccfb1fc23fd2018c325051602144fd402f8d9e227a015c007135613cc3698365054e236a014c1d101660a1c03340259872039c12e4023922e299c06389ca800b14340154003820605040018c99158a001462c81030046009464e865f00522e1c0718b1d17d600bc2818c930dd6070c0e08c7b02c205bc0cf821702fa0a9c0e4808d08ca17c4213402f800a31640148b8701be2d9c0718039163900a60018293193100960288023800a316464680ed16ce039c5c380ef163a24745828030800b000c13e8c98800700a40018005004600ca002c00300520014011c21d02110016002802318b1001600180050052184433d867d04463d5467f904c804700146468643000600bc01488e90442087c1118b1d18f601fc6494003800630dc0128029050e041c5a2400380462c7461b8025006600146468c590c8600bc5c380a3197e1794001809b1892013c5b34023986e00940118c59005200f47a68237192631ec01b8055170d00de5a8805d005100ce62c8005191a00a407680e703ea2d9c74b8b868047009462c8005191a190c017802919fe321c01180ed01ce03bc5b38b87163a096c0408f550ad20eec3628c92804700a467f8c87000a32340128c590c8600bc30888e90cf61d6c7a681e3163a008c1df87a0804b04240198025163a0014646802f005208d464984cf078a00dc5c380a3197e150c001819a806f00146468025163a00a411a8c93078a00cc01b878916cd00de0148033004a2c740028c8d046a133c6498243190e012c74b4033804a2c740028c8d005203ac0728b67020e2e1a012c03b0051001601f8b1d006e316400280e916ce038c5c3810700510016081802f0066040c480803718b20a8464e8103000a19bc1e54005806e3164002803f163a324c126828d170e056464383fd07c1001601f8b1d006e316401780290c22016411c821f192602b461b82431ff6168c64387a30f4e001c3af87750eb2049c6618b6705960bbc01283d901822ee41dd80050f6611c408f4059805e040c019403f8052)) (q (ReplayFast.packedGroup 6 0x15844f8807b027a2792006c2651e1a02c481d4003802e435c00480012136000c14d801904a61992002cbf1159a00041ba8b82800303f4002800d0026123c000845b002b00341ba865c802703f40008f5920ea43dc1ba800c800b03f40078001000a162c18240058036008a000c01f0696000400481d903b603f4155878d0372147419c835306a2142c66c800f004a009c299802b006200cc140824d000a004c00a8193005100161a58001001e03f466c851d06a200142a4802d0032092412b402d829a3f0a002c0090a3a03f40e6829b01b6006484d8005025e05340168f0480670aac07e801f174100c63238091002a064c0188517168a3d1402d85eb0b5218d2018cfb30a9202ca015c3f10bee2d12013c00119b2142c00481d90556213406a85f71741007e1a58001001207640ed80fd05561e340dc851d0a4a0ce41a9835107ae3a5c77080b9160a02ac0a6850b19b2003c25881c7004e3fd41d3801f21d6103424b838702721bec36b8748803f003c28590750a3a14cc20184550216007c1118f0500da0a5200fc24d051e007a013cc6321e500962858d9f08aa0fa426180d4802f0d2c000c0fd002e00040129045020500960008017004743dc83a865c802f005c000826f1866010c00d82ab017602e474b810301422e2404983511ed233cc2fe8022802f000483d800b89ca02a40ae80a0800303f400b82cb014200046958fb30026002c00c8efd1df20a5c1558bf1078e37c42a04001802e2b3c56880a10596069c288815d0d7e102c00080a7196a17ac0d08faf077a3bfa00bc01701fa009401380a115a22b3c288815d0d7e1024201840b014e30846448c910bd6178c63f82e3192e199c6c34027804a03f400b85ed1a5609cc00d8d091b0e325c1078c9e804b03f400b8027004a34ac7d98ef90026002c057858b1dae3bf418f81e305120a0481e867f049a117c1ff80910846195c62f90e716d9009601380fd17422e0c7ac804308063a5c0508c5f1712325c64882210049009e07e80171716009c5d08b831eb2010c1118030804f03f46958ef91e9a0282012c3610049005e07e8513002e174c0138c07034e002c7d940278c1a144c00b85d30176182c1a981df004e100c01540319d2e0a52015c0a10f2a324411d8790804f182c3068513002e174c0e6800517423ecc14487f30a26174c5d085f706a202ec0ec878d037a11fc050808d21e9005e2eb826f000500162898763000a1a8c38240058ec6159c6f1400380060014006c06917e1001600180051e1a0ddc6be400580060dc400185130002001400b800d1b3a1b6c791802700560e04260402b86ea000a013c2f706ea026200bc06b004e1a52006c001000600147918513160a2e0c1bd8f870c921bec567883e800b1d5c001c031001a000c39d800506ba018a002c00d0062000c39d80050df23c8c01b81c115320d640e740038006003444d4003800a35f4201800d0062000400b8c9100561b5c001402b8a261c143518003880615dc0ef816301b2000a00bcd7d00022be43bd400d801a35f400b800d000a100c38c40178a2600344068cd9000a00c40008017109a43a424b875d023635f45c18c9107f22be45828ff502463dfc7c3823f006612c401540338dae1bec581402ba1d2102424d8513101a336430287050ede1cf401e8050802f00340238004801b001400b8513000a1be400686fd000200cc7868039005607c432982f90a56012c29d81b5018604ba015c03900663c3409180050df2003437e8001005613d40c4870b009200ec09780c3021d00ee19182508057001437c800d006200cc78683571d82165c39185130eba376413d827d09a218fc2b581a304a200ec199802b037d00ee0038053120100e601880331e1a3b04002875d0dfa000417f81a300ba15aa01ac03f120100ce39180310a26001437c800d0dfa183430285fb00023c8c1fc8409160a016401982ff0072347c65a8f7f02ba00d40d58b90806b21e43ae811b0246068c11283df006a1fc40d5803b07be01445f3403587be21e43ae811b0c2200f44808133007e264c01a864f022221140658948807f112c20b403d87be00ea01cc4a3070209f401e4033907e00cc0da8450801b00fc00286f90dfa1834302803100023c8c165800d081200e428484a908da0e0409181f3007a010474b857703de01e201ec12305fe00f40d1822504bd00e6002800d0df21bf40008f230a2613c441f82fd067a0f5a006c723000a1be437e860d0c0a00c40008f230a263c342cb812306be37ec01c84f5031e003426581af064606b417c8021057a07b40a580830116118a006c597001a14b201cc51300023c8c00286f90b2e1c8c1af8dfb1e1a048c01f80390dfa183430280310f6a3d7c5dd8ec104f609d415d82bd0116056c028804503460c8c24e87c8808b3c34091803100020e9417f8045076e2f8c18b88be8097132c2618bf2808b008409281bb0a5900fe01f804504fa0e02022c0011e4600141fc86f9160a1bf428984f9196a20fc17e833d032500e601c80050df21bf43068605006200042898631007e2c140228cdb04fe034c1c080b71c1600f42b286850325011679186f9160a1c8c37e86050a26126c25784ad0942066465a883f05fa064c15e8576807f09f4786403988aa1c8c00286f90c1a00c40008f230a26420c2298f830b3e) (ReplayFast.packedGroup 5 0x439c800713560f9400584ff0c7625147498bf101ce1bc2010c01f000e006c1ae89688037000400b83e5000613cc00f801b0016000439a81870d9a13fc18783151d763a2414581710f1e04a43e28d4d066a1bbc15a86911259007e000801b000613cc00b83e50016264c3bf89bb030a353c78c8d6b13fa1a440b8850f1bc1006e000800b002e0f9400184f300361dfc4dd8daf128d006e000801707ca002c0038dcf1241005e000801f003625a400b89211326002c1ae810d1355006e000801f002e24844c9800309e6067c09d87eb0542006c3ae40178002002c00f801702e212dc27e80011326127c46d40178002264c00184f308fe0c94103800108fe0c944c9800309e6005c3ae880302fe1d2c46d401f8002000c00584f3000e140404289bb1d6a29340108cbd003e05c400b875c80430004003800309e6002c0428eb91375007e000800719a6240200dc0010e42002c00184f3005e007c003801b135625a40b88e1103d6004c22488da803f00040ba401b800e26ac79c89688017000437040038002000c00d89010002000c00582a30eb9002e00080030036264c007877f13760d64526861d00020d64001801b001e1dfc4dd8a45000229344c9802f03ba3c7421c84b7097a05c40d880128007008c00780010046000c003890106b21d74010800b149a02fc0128a3d0c2631bc00f40258002001c1ab9083137603140c186ac8047000400180070efe26ec522802106b2077452640218002002c00180070872008c5228901088611240108a3c8047002c0018007001e00043ae84391202033c225802187d23a54009401f86ae26ea005c00106b2000c0038a4d00021844003835700150046000800719b200d2005c6bb1375000e000899306ae25a40058359001e1d744d5851d005e236c0d2899d0662416c72b8d99000a26a43e789210db614341b58e8501ae0c341458f8f00061d94010801107de146427c40038002264c19880050eba06944ce81d9011204940d782f70d520ad418581e918da092c0018f690b9d006e003829f11b5002e003800b06b226aa005c007134a236c198800b0009006622a805f1631005e39086d51b9a0b341b340158fb24052009c001082d003600787368017000438680070f5a107c4ce8cd103ba2484224844d082e0eb40ef40098c263a3c43788710b86369409f8467097606540aa81171cfd001600080f680070ecc39e400181fa0c0c000800320f60014001800100150016001800120f600140548009000239841a58204800b0054001c001000a005c28e800f0a16000c00683530a4a071c86b82ab1afa003c66c8ff31b260254139826d0d02))) (q (q (ReplayFast.packedGroup 3 0x440038a4d1c2a21c470f800b0a4a1d7404b8901001a143401784cb036a3f8423f812102e2001471a84550026003c25c80728023236c00889ab0032005400240198002264c001819709e50056000800309e626ac36980170eba264c153800b005e0d9420c892100ae0a2a008c0011326000c27989ab002e1d7446d82a7156625a2007c00109122672006c00100160034000801b000613cc00a8993149a0f94366800b001e33641b4875d0026251c480801100e200641c9401b800200543118992802f003c00540158002001c0058003003a0054007875c802b005443b400b8002000c2798017003e001c00d89690042) (ReplayFast.packedGroup 2 0x3a003c001000e00141ae8969000613cc46d814303210016000800309e600440038a4d000a391c4dd40058002000c279800b0a4a005c3ae8011012e001c52686d31202003470a88711b4a00144a3813f002a36dc00984c908ba3b9c00780091ff205c200ac001020a04447ff8170800b000400184f3002e)) (q (ReplayFast.packedGroup 1 0x14001835d1375000e000800907ca001c480899300060f0427940098002001c4808993000a002c017850d0e4618041ae875d137614e40a1845501e2) (ReplayFast.packedGroup 0 0x1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25202 : (runProg 6 (evenMask 217) (s25202,get4 s25202 0) p25202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h78 h87 h91 h94 h95 h102 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25202 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z996,Z5620,Z996,Z996⟩,⟨(R u102 Z1984 102),(R (R Z7414 u30 30) u94 94),(R u102 Z1984 102),(R u102 Z1984 102)⟩,Z2762⟩,⟨⟨Z167,(R (R (R Z4040 u60 60) u72 72) u124 124),Z167,Z167⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R Z5870 u60 60) u124 124),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2205,Z7755,Z2205,Z2205⟩,Z2893⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u27 Z1362 27),(R Z6792 u64 64),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u45 Z2333 45),Z3205⟩,⟨⟨Z618,(R Z5122 u78 78),Z618,Z618⟩,⟨Z1671,Z7114,Z1671,Z1671⟩,(R u113 Z2550 113),Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1018,(R (R Z5744 u60 60) u124 124),Z1018,Z1018⟩,⟨Z2020,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2020,Z2020⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z206 1),(R (R Z4580 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u22 Z1216 22),(R (R Z6314 u30 30) u94 94),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2232 107),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2978⟩,⟨⟨Z488,(R (R (R Z4918 u60 60) u78 78) u124 124),Z488,Z488⟩,⟨Z1451,(R Z6868 u64 64),Z1451,Z1451⟩,(R u109 (R u107 Z2420 107) 109),Z3292⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5180 u60 60) u78 78) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,Z7211,Z1772,Z1772⟩,(R u113 Z2602 113),Z3498⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1034,(R (R Z5776 u60 60) u124 124),Z1034,Z1034⟩,⟨Z2057,(R (R Z7588 u30 30) u94 94),Z2057,Z2057⟩,Z2847⟩,⟨⟨(R Z269 u38 38),(R Z4744 u72 72),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1301 u91 91),(R (R Z6576 u30 30) u94 94),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u43 Z2251 43),(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z5012,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u95 Z1506 95),Z6934,(R u95 Z1506 95),(R u95 Z1506 95)⟩,(R u49 Z2490 49),Z3319⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5299,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1852,Z7272,Z1852,Z1852⟩,(R Z2653 u60 60),Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),Z5842,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z2089 102),Z7668,(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2875⟩,⟨⟨Z357,(R (R (R Z4781 u60 60) u72 72) u124 124),Z357,Z357⟩,⟨(R Z1329 u30 30),(R Z6732 u16 16),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u109 Z2313 109),(R u109 Z3147 109)⟩,⟨⟨Z596,(R (R Z5054 u60 60) u124 124),Z596,Z596⟩,⟨Z1625,(R (R Z7002 u30 30) u94 94),Z1625,Z1625⟩,(R u113 Z2516 113),Z3375⟩,⟨⟨(R Z931 u86 86),(R (R Z5387 u60 60) u124 124),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1887,(R (R (R Z7353 u16 16) u30 30) u94 94),Z1887,Z1887⟩,(R u49 Z2688 49),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1000,(R (R Z5640 u60 60) u124 124),Z1000,Z1000⟩,⟨(R u102 Z1988 102),Z7430,(R u102 Z1988 102),(R u102 Z1988 102)⟩,(R u102 Z2772 102)⟩,⟨⟨Z181,(R (R (R Z4178 u60 60) u78 78) u124 124),Z181,Z181⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R Z5994 u30 30) u94 94),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨(R u43 Z2213 43),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u113 Z2928 113)⟩,⟨⟨Z462,(R Z4885 u72 72),Z462,Z462⟩,⟨(R (R u27 Z1385 27) u31 31),Z6802,(R (R u27 Z1385 27) u31 31),(R (R u27 Z1385 27) u31 31)⟩,(R u109 Z2356 109),(R Z3209 u94 94)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2554 113),Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,(R (R Z5751 u60 60) u124 124),Z1022,Z1022⟩,⟨Z2032,(R Z7487 u64 64),Z2032,Z2032⟩,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4698 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1226 u23 23),(R (R Z6366 u30 30) u94 94),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2236 107),(R Z7847 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2990⟩,⟨⟨Z501,Z4939,Z501,Z501⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z6883 u64 64),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,(R Z2457 u16 16),Z3299⟩,⟨⟨Z752,(R (R (R Z5190 u60 60) u78 78) u124 124),Z752,Z752⟩,⟨Z1784,Z7236,Z1784,Z1784⟩,(R u113 Z2612 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,(R (R Z5783 u60 60) u124 124),Z1038,Z1038⟩,⟨Z2067,(R (R Z7601 u30 30) u94 94),Z2067,Z2067⟩,Z2856⟩,⟨⟨(R Z321 u23 23),(R Z4750 u72 72),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R Z1306 u91 91),(R (R Z6590 u30 30) u94 94),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u107 Z2273 107),Z3105⟩,⟨⟨(R u107 Z545 107),Z5020,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1517 u94 94),(R (R Z6950 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u49 Z2497 49),Z3325⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5308,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1861,(R Z7282 u64 64),Z1861,Z1861⟩,Z2664,Z3595⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u22 Z1111 22),(R (R Z5851 u60 60) u124 124),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7681 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2880⟩,⟨⟨Z365,(R Z4795 u72 72),Z365,Z365⟩,⟨Z1337,(R (R Z6755 u30 30) u94 94),Z1337,Z1337⟩,(R u109 Z2317 109),Z3158⟩,⟨⟨Z603,(R (R (R Z5070 u60 60) u78 78) u124 124),Z603,Z603⟩,⟨(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R Z7006 u30 30) u94 94),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1649 u16 16) u30 30) u31 31) u64 64)⟩,Z2522,Z3388⟩,⟨⟨Z936,Z5410,Z936,Z936⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2712 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z5651 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u102 Z1992 102),Z7448,(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2787⟩,⟨⟨(R Z189 u72 72),(R (R Z4243 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1193 87),(R (R Z6134 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2223 43),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946⟩,⟨⟨Z472,(R (R (R Z4898 u60 60) u72 72) u124 124),Z472,Z472⟩,⟨(R u27 Z1415 27),Z6825,(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u109 Z2361 109),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u109 Z664 109),(R Z5153 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1746,(R Z7183 u16 16),Z1746,Z1746⟩,(R u113 Z2558 113),Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1026,Z5756,Z1026,Z1026⟩,⟨Z2044,Z7526,Z2044,Z2044⟩,(R u87 Z2832 87)⟩,⟨⟨(R u65 Z237 65),(R (R Z4725 u60 60) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1245,Z6450,Z1245,Z1245⟩,⟨(R u107 Z2240 107),(R Z7852 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z508 u78 78),Z4981,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1465 u124 124),Z6895,(R Z1465 u124 124),(R Z1465 u124 124)⟩,Z2477,Z3306⟩,⟨⟨Z772,Z5243,Z772,Z772⟩,⟨(R u107 Z1819 107),Z7255,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1068 u23 23),(R (R Z5804 u60 60) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2073 u38 38),(R (R Z7643 u30 30) u94 94),(R Z2073 u38 38),(R Z2073 u38 38)⟩,(R Z2866 u64 64)⟩,⟨⟨(R u87 Z340 87),(R (R Z4758 u72 72) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1311,(R (R (R Z6600 u30 30) u64 64) u94 94),Z1311,Z1311⟩,(R u45 Z2299 45),(R u45 Z3119 45)⟩,⟨⟨Z579,(R (R Z5026 u60 60) u124 124),Z579,Z579⟩,⟨(R u95 (R u87 Z1606 87) 95),(R (R Z6962 u30 30) u94 94),(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,(R u113 Z2507 113),Z3339⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5349 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z7302 u16 16),Z1876,Z1876⟩,(R Z2676 u124 124),Z3615⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨(R u87 Z1177 87),Z5859,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2155,(R (R Z7701 u30 30) u94 94),Z2155,Z2155⟩,Z2884⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1348,(R Z6767 u16 16),Z1348,Z1348⟩,(R u109 Z2324 109),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z610,(R Z5081 u78 78),Z610,Z610⟩,⟨(R u95 Z1657 95),(R Z7056 u16 16),(R u95 Z1657 95),(R u95 Z1657 95)⟩,(R u49 Z2526 49),Z3395⟩,⟨⟨(R Z986 u91 91),(R (R Z5416 u60 60) u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1972 102),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2719 113),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,Z5723,Z1008,Z1008⟩,⟨Z1996,(R (R Z7456 u30 30) u94 94),Z1996,Z1996⟩,(R Z2811 u23 23)⟩,⟨⟨Z194,(R (R Z4458 u60 60) u124 124),Z194,Z194⟩,⟨(R u22 Z1212 22),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u107 Z2227 107),(R (R Z7791 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2966⟩,⟨⟨Z480,(R (R (R Z4902 u60 60) u72 72) u124 124),Z480,Z480⟩,⟨(R u27 Z1421 27),(R (R Z6850 u30 30) u94 94),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u45 (R u43 Z2394 43) 45),(R u95 Z3244 95)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z5162 u60 60) u78 78) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u102 Z1768 102),(R (R Z7187 u16 16) u64 64),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u49 Z2586 49),Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1030,Z5769,Z1030,Z1030⟩,⟨Z2049,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2049,Z2049⟩,Z2841⟩,⟨⟨Z249,(R Z4734 u72 72),Z249,Z249⟩,⟨Z1279,(R Z6490 u64 64),Z1279,Z1279⟩,(R u43 Z2244 43),(R Z2998 u124 124)⟩,⟨⟨(R u43 Z516 43),(R (R Z4988 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1491 u30 30),(R Z6926 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,Z2482,(R Z3313 u124 124)⟩,⟨⟨Z822,Z5266,Z822,Z822⟩,⟨Z1833,(R (R Z7261 u30 30) u94 94),Z1833,Z1833⟩,(R Z2649 u60 60),Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1096 22),Z5813,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2080,(R (R Z7656 u30 30) u94 94),Z2080,Z2080⟩,Z2870⟩,⟨⟨(R u87 Z346 87),(R (R Z4764 u72 72) u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1321,(R Z6715 u16 16),Z1321,Z1321⟩,(R u45 Z2309 45),(R u109 Z3139 109)⟩,⟨⟨Z589,(R (R Z5048 u60 60) u124 124),Z589,Z589⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6975,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,(R u113 Z2511 113),Z3357⟩,⟨⟨Z923,Z5376,Z923,Z923⟩,⟨Z1882,(R (R (R Z7334 u16 16) u30 30) u94 94),Z1882,Z1882⟩,(R Z2680 u124 124),Z3619⟩⟩,⟨⟨⟨Z163,(R Z3986 u72 72),Z163,Z163⟩,⟨(R u87 Z1181 87),(R (R Z5863 u60 60) u124 124),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2201,(R (R Z7736 u30 30) u94 94),Z2201,Z2201⟩,Z2888⟩,⟨⟨(R u1 Z417 1),(R Z4859 u72 72),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1355 u94 94),Z6779,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2328 109),Z3186⟩,⟨⟨Z614,(R Z5086 u78 78),Z614,Z614⟩,⟨(R u95 Z1661 95),Z7091,(R u95 Z1661 95),(R u95 Z1661 95)⟩,(R u49 Z2530 49),Z3432⟩,⟨⟨Z992,Z5611,Z992,Z992⟩,⟨(R u102 Z1979 102),(R (R Z7402 u30 30) u94 94),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2731,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z997,(R (R Z5622 u60 60) u124 124),Z997,Z997⟩,⟨(R u102 Z1985 102),Z7419,(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u102 Z2763 102)⟩,⟨⟨Z175,(R (R Z4109 u60 60) u124 124),Z175,Z175⟩,⟨(R u87 Z1186 87),Z5871,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2206,(R Z7762 u64 64),Z2206,Z2206⟩,(R u49 Z2902 49)⟩,⟨⟨Z455,(R Z4866 u72 72),Z455,Z455⟩,⟨(R (R u27 Z1381 27) u31 31),Z6794,(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,(R u45 Z2335 45),(R Z3206 u94 94)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1677 u94 94),Z7133,(R Z1677 u94 94),(R Z1677 u94 94)⟩,(R u113 Z2551 113),Z3451⟩⟩,⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1019,(R (R Z5747 u60 60) u124 124),Z1019,Z1019⟩,⟨Z2021,(R Z7473 u64 64),Z2021,Z2021⟩,Z2818⟩,⟨⟨(R u1 Z207 1),(R (R Z4612 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u22 Z1217 22),(R (R Z6316 u30 30) u94 94),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2233 107),(R Z7831 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2979⟩,⟨⟨Z489,(R Z4920 u78 78),Z489,Z489⟩,⟨Z1453,(R Z6877 u64 64),Z1453,Z1453⟩,(R u109 (R u107 Z2421 107) 109),Z3293⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R Z5181 u78 78),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u102 Z1774 102),(R (R Z7218 u30 30) u94 94),(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R u113 Z2603 113),Z3500⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,Z5779,Z1035,Z1035⟩,⟨Z2058,(R (R Z7598 u30 30) u94 94),Z2058,Z2058⟩,Z2850⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4747 u72 72),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1302 u91 91),(R (R Z6582 u30 30) u94 94),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2269 107),(R u107 Z3037 107)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5014,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u95 Z1507 95),(R (R Z6937 u30 30) u94 94),(R u95 Z1507 95),(R u95 Z1507 95)⟩,(R u49 Z2491 49),Z3321⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z5300 u60 60) u124 124),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1853,(R Z7277 u64 64),Z1853,Z1853⟩,(R Z2654 u60 60),Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1105 22),(R (R Z5847 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2092,Z7669,Z2092,Z2092⟩,Z2877⟩,⟨⟨Z359,(R Z4789 u72 72),Z359,Z359⟩,⟨(R Z1330 u30 30),Z6736,(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 Z2314 109),(R u109 Z3150 109)⟩,⟨⟨Z597,(R (R Z5055 u60 60) u124 124),Z597,Z597⟩,⟨(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R Z7003 u30 30) u94 94),(R (R (R Z1646 u16 16) u30 30) u31 31),(R (R (R Z1646 u16 16) u30 30) u31 31)⟩,(R u113 Z2518 113),Z3382⟩,⟨⟨(R Z932 u86 86),Z5399,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1888,(R Z7357 u16 16),Z1888,Z1888⟩,(R u49 Z2693 49),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1001,(R (R Z5644 u60 60) u124 124),Z1001,Z1001⟩,⟨(R u102 Z1989 102),(R (R Z7435 u30 30) u94 94),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2774 102)⟩,⟨⟨Z183,(R (R (R Z4180 u60 60) u78 78) u124 124),Z183,Z183⟩,⟨(R u87 Z1190 87),Z6054,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2214 43),(R (R Z7782 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u113 Z2934 113)⟩,⟨⟨Z469,(R (R (R Z4886 u60 60) u72 72) u124 124),Z469,Z469⟩,⟨(R (R u27 Z1386 27) u31 31),(R (R Z6809 u30 30) u94 94),(R (R u27 Z1386 27) u31 31),(R (R u27 Z1386 27) u31 31)⟩,(R u109 (R u102 Z2357 102) 109),(R Z3210 u94 94)⟩,⟨⟨(R u109 Z659 109),(R Z5146 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7160,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2555 113),Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,Z5752,Z1023,Z1023⟩,⟨Z2034,Z7507,Z2034,Z2034⟩,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z227 65),(R (R Z4700 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1232 87),Z6401,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2237 107),(R Z7848 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2991⟩,⟨⟨Z505,Z4942,Z505,Z505⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z6885 u16 16),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,(R (R Z2458 u16 16) u64 64),Z3300⟩,⟨⟨(R u95 Z753 95),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u43 Z1789 43),(R (R Z7239 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2613 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1039,(R (R Z5786 u60 60) u124 124),Z1039,Z1039⟩,⟨Z2068,(R (R Z7602 u30 30) u94 94),Z2068,Z2068⟩,Z2859⟩,⟨⟨(R Z323 u23 23),(R (R Z4751 u72 72) u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1307,(R (R Z6594 u30 30) u94 94),Z1307,Z1307⟩,(R u107 Z2275 107),(R u45 Z3108 45)⟩,⟨⟨(R u107 Z547 107),Z5022,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6952,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,(R u49 Z2498 49),Z3327⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5310 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1862,(R Z7295 u16 16),Z1862,Z1862⟩,Z2670,Z3596⟩⟩,⟨⟨⟨Z146,Z3880,Z146,Z146⟩,⟨(R u22 Z1114 22),Z5852,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7682,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2881⟩,⟨⟨Z366,(R (R (R Z4796 u60 60) u72 72) u124 124),Z366,Z366⟩,⟨Z1341,Z6758,Z1341,Z1341⟩,(R u109 Z2321 109),(R Z3179 u64 64)⟩,⟨⟨Z606,(R Z5071 u78 78),Z606,Z606⟩,⟨(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R Z7007 u30 30) u94 94),(R (R (R Z1650 u16 16) u31 31) u64 64),(R (R (R Z1650 u16 16) u31 31) u64 64)⟩,(R u49 Z2523 49),Z3390⟩,⟨⟨(R Z959 u23 23),Z5411,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2713 113),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z5714 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u102 Z1993 102),(R Z7452 u64 64),(R u102 Z1993 102),(R u102 Z1993 102)⟩,Z2795⟩,⟨⟨(R Z190 u72 72),(R (R Z4244 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R Z6198 u30 30) u94 94),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨(R u43 Z2224 43),(R (R Z7787 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2952⟩,⟨⟨Z475,(R Z4899 u72 72),Z475,Z475⟩,⟨(R u27 Z1416 27),Z6843,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u109 (R u102 Z2363 102) 109),(R (R Z3236 u31 31) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5154 u60 60) u78 78) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1754 u38 38),(R Z7184 u16 16),(R Z1754 u38 38),(R Z1754 u38 38)⟩,Z2574,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z5757,Z1027,Z1027⟩,⟨Z2046,Z7527,Z2046,Z2046⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z239 65),(R (R Z4726 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1253 u72 72) u86 86),Z6454,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,(R u107 Z2241 107),(R Z2995 u124 124)⟩,⟨⟨Z509,Z4982,Z509,Z509⟩,⟨Z1466,(R (R Z6908 u30 30) u94 94),Z1466,Z1466⟩,Z2479,Z3310⟩,⟨⟨Z809,(R (R Z5244 u60 60) u124 124),Z809,Z809⟩,⟨(R u107 Z1827 107),(R Z7256 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3555⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u87 Z1082 87),Z5806,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z2076 102),(R (R Z7653 u30 30) u94 94),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2867⟩,⟨⟨(R u87 Z342 87),(R (R Z4759 u72 72) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1315,(R Z6650 u64 64),Z1315,Z1315⟩,(R u45 Z2300 45),(R u45 Z3121 45)⟩,⟨⟨(R Z586 u16 16),Z5038,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u95 (R u87 Z1607 87) 95),Z6967,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,(R u113 Z2508 113),Z3351⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5351,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1879,Z1879⟩,Z2677,Z3616⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u87 Z1178 87),(R (R Z5860 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2175,(R (R Z7703 u30 30) u94 94),Z2175,Z2175⟩,Z2885⟩,⟨⟨(R Z379 u16 16),(R Z4836 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1349,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1349,Z1349⟩,(R u109 Z2325 109),(R Z3183 u30 30)⟩,⟨⟨Z611,(R Z5082 u78 78),Z611,Z611⟩,⟨(R u95 Z1658 95),(R Z7062 u16 16),(R u95 Z1658 95),(R u95 Z1658 95)⟩,(R u49 Z2527 49),Z3412⟩,⟨⟨Z989,Z5599,Z989,Z989⟩,⟨(R u102 Z1973 102),(R Z7380 u16 16),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R u113 Z2720 113),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1009,(R (R Z5735 u60 60) u124 124),Z1009,Z1009⟩,⟨Z2006,(R (R Z7457 u30 30) u94 94),Z2006,Z2006⟩,(R Z2812 u23 23)⟩,⟨⟨(R u1 Z195 1),(R (R Z4460 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u22 Z1213 22),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2228 107),(R (R Z7792 u30 30) u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z2968 u60 60)⟩,⟨⟨Z481,(R Z4905 u78 78),Z481,Z481⟩,⟨Z1424,(R (R Z6851 u30 30) u94 94),Z1424,Z1424⟩,(R u45 (R u43 Z2395 43) 45),(R u95 Z3246 95)⟩,⟨⟨(R Z696 u30 30),(R Z5173 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u102 Z1769 102),(R (R Z7193 u30 30) u94 94),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u49 Z2587 49),Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1031,Z5770,Z1031,Z1031⟩,⟨Z2054,Z7553,Z2054,Z2054⟩,Z2843⟩,⟨⟨(R u22 Z255 22),(R Z4738 u72 72),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1286,(R (R Z6498 u30 30) u94 94),Z1286,Z1286⟩,(R u43 Z2246 43),Z2999⟩,⟨⟨(R u43 Z519 43),Z5002,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u95 Z1503 95),(R Z6930 u16 16),(R u95 Z1503 95),(R u95 Z1503 95)⟩,Z2483,(R Z3315 u124 124)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z5274 u60 60) u124 124),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1837,(R (R Z7262 u30 30) u94 94),Z1837,Z1837⟩,(R Z2650 u60 60),Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1098 22),(R (R Z5814 u60 60) u124 124),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2081,(R (R Z7657 u30 30) u94 94),Z2081,Z2081⟩,Z2871⟩,⟨⟨(R Z348 u72 72),(R (R (R (R Z4765 u60 60) u72 72) u78 78) u124 124),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1322,Z6717,Z1322,Z1322⟩,(R u45 Z2310 45),(R u109 Z3141 109)⟩,⟨⟨(R Z590 u16 16),(R (R Z5051 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u95 Z1614 95),Z6976,(R u95 Z1614 95),(R u95 Z1614 95)⟩,(R u113 Z2512 113),Z3359⟩,⟨⟨Z924,Z5377,Z924,Z924⟩,⟨Z1884,(R Z7337 u16 16),Z1884,Z1884⟩,Z2681,Z3620⟩⟩,⟨⟨⟨Z164,(R (R (R Z4037 u60 60) u72 72) u124 124),Z164,Z164⟩,⟨(R u95 (R u87 Z1182 87) 95),(R (R Z5866 u60 60) u124 124),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z2202,(R (R Z7737 u30 30) u94 94),Z2202,Z2202⟩,Z2889⟩,⟨⟨(R u65 Z434 65),(R Z4861 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1356 u94 94),Z6781,(R Z1356 u94 94),(R Z1356 u94 94)⟩,Z2329,Z3189⟩,⟨⟨Z615,(R Z5087 u78 78),Z615,Z615⟩,⟨Z1668,(R (R Z7098 u30 30) u94 94),Z1668,Z1668⟩,(R u49 Z2531 49),Z3433⟩,⟨⟨Z993,Z5612,Z993,Z993⟩,⟨(R u102 Z1981 102),Z7406,(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2734,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z998,Z5633,Z998,Z998⟩,⟨(R u102 Z1986 102),(R (R Z7425 u30 30) u94 94),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u102 Z2768 102)⟩,⟨⟨Z176,(R (R Z4111 u60 60) u124 124),Z176,Z176⟩,⟨(R u87 Z1187 87),(R (R Z5872 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2211 43),(R (R Z7777 u30 30) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,(R Z4867 u72 72),Z459,Z459⟩,⟨(R (R u27 Z1382 27) u31 31),(R (R Z6797 u30 30) u94 94),(R (R u27 Z1382 27) u31 31),(R (R u27 Z1382 27) u31 31)⟩,(R u45 Z2336 45),(R Z3207 u94 94)⟩,⟨⟨(R u45 Z628 45),(R Z5126 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7139 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2552 113),Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1020,Z5748,Z1020,Z1020⟩,⟨Z2022,(R Z7478 u64 64),Z2022,Z2022⟩,Z2819⟩,⟨⟨(R u65 Z221 65),(R (R Z4664 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1218,Z6353,Z1218,Z1218⟩,⟨(R u107 Z2234 107),Z7837,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2982⟩,⟨⟨Z499,Z4924,Z499,Z499⟩,⟨Z1456,Z6878,Z1456,Z1456⟩,Z2435,Z3294⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R (R (R Z5184 u60 60) u78 78) u124 124),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u102 Z1775 102),(R (R Z7229 u30 30) u94 94),(R u102 Z1775 102),(R u102 Z1775 102)⟩,(R u113 Z2604 113),Z3501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,(R (R Z5780 u60 60) u124 124),Z1036,Z1036⟩,⟨Z2059,(R (R Z7599 u30 30) u94 94),Z2059,Z2059⟩,Z2852⟩,⟨⟨Z300,(R (R (R Z4748 u60 60) u72 72) u124 124),Z300,Z300⟩,⟨(R Z1304 u91 91),(R (R Z6586 u30 30) u94 94),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u107 Z2270 107),(R u107 Z3042 107)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z5015,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1509,Z6942,Z1509,Z1509⟩,(R u49 Z2495 49),Z3322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5304 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,Z7278,Z1856,Z1856⟩,Z2660,Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1107 22),Z5849,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z2100 u72 72),Z7674,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2878⟩,⟨⟨Z360,(R Z4790 u72 72),Z360,Z360⟩,⟨Z1335,(R (R Z6739 u30 30) u94 94),Z1335,Z1335⟩,(R u109 Z2315 109),(R u109 Z3151 109)⟩,⟨⟨Z599,(R Z5060 u78 78),Z599,Z599⟩,⟨(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R Z7004 u30 30) u94 94),(R (R (R Z1647 u30 30) u31 31) u64 64),(R (R (R Z1647 u30 30) u31 31) u64 64)⟩,(R u113 Z2519 113),Z3384⟩,⟨⟨Z933,(R (R Z5400 u60 60) u124 124),Z933,Z933⟩,⟨Z1889,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1889,Z1889⟩,(R u49 Z2694 49),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1002,(R (R Z5647 u60 60) u124 124),Z1002,Z1002⟩,⟨(R u102 Z1990 102),(R Z7443 u64 64),(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R u102 Z2777 102)⟩,⟨⟨Z187,(R (R Z4241 u60 60) u124 124),Z187,Z187⟩,⟨(R u95 (R u87 Z1191 87) 95),(R (R Z6066 u30 30) u94 94),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨(R u43 Z2221 43),(R (R Z7783 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2937 113)⟩,⟨⟨Z470,(R (R (R Z4891 u60 60) u72 72) u124 124),Z470,Z470⟩,⟨Z1413,(R (R Z6820 u30 30) u94 94),Z1413,Z1413⟩,(R u109 Z2358 109),Z3211⟩,⟨⟨(R u109 Z660 109),(R Z5150 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7167,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2556 113),Z3460⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,Z5754,Z1024,Z1024⟩,⟨Z2035,Z7508,Z2035,Z2035⟩,(R u87 Z2828 87)⟩,⟨⟨(R u65 Z231 65),(R (R Z4712 u60 60) u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1234 87),(R (R Z6414 u30 30) u94 94),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2238 107),(R Z7850 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2992⟩,⟨⟨(R Z506 u78 78),Z4943,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1463 u91 91) u124 124),Z6889,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,(R (R Z2459 u16 16) u64 64),Z3304⟩,⟨⟨Z755,Z5195,Z755,Z755⟩,⟨(R u107 Z1815 107),(R Z7247 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),Z3545⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z1040,(R (R Z5787 u60 60) u124 124),Z1040,Z1040⟩,⟨Z2069,(R (R Z7603 u30 30) u94 94),Z2069,Z2069⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z324 u23 23),(R (R Z4752 u72 72) u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1309,(R (R Z6596 u30 30) u94 94),Z1309,Z1309⟩,(R u107 Z2277 107),(R u45 Z3115 45)⟩,⟨⟨(R Z559 u91 91),Z5023,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u95 Z1601 95),Z6959,(R u95 Z1601 95),(R u95 Z1601 95)⟩,(R u49 Z2505 49),Z3328⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5311 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z7297 u16 16),Z1873,Z1873⟩,Z2673,Z3613⟩⟩,⟨⟨⟨Z151,Z3881,Z151,Z151⟩,⟨(R u87 Z1175 87),(R (R Z5854 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7688 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2882⟩,⟨⟨Z369,(R Z4828 u72 72),Z369,Z369⟩,⟨Z1342,(R Z6763 u64 64),Z1342,Z1342⟩,(R u109 Z2322 109),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z608,(R Z5078 u78 78),Z608,Z608⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z7008 u30 30) u64 64) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2524 49),Z3392⟩,⟨⟨(R u87 Z968 87),(R (R Z5412 u60 60) u124 124),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2714 113),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,Z5715,Z1006,Z1006⟩,⟨(R u102 Z1994 102),(R (R Z7454 u30 30) u94 94),(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R Z2809 u23 23)⟩,⟨⟨(R Z192 u72 72),Z4278,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1197 87),(R (R Z6200 u30 30) u94 94),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2225 43),(R (R Z7788 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2956⟩,⟨⟨Z478,(R Z4900 u72 72),Z478,Z478⟩,⟨(R u27 Z1418 27),(R Z6847 u64 64),(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u45 (R u43 Z2383 43) 45),(R Z3237 u31 31)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5156 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1755,(R Z7185 u16 16),Z1755,Z1755⟩,(R u49 Z2576 49),Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,(R (R Z5758 u60 60) u124 124),Z1028,Z1028⟩,⟨Z2047,(R (R Z7534 u30 30) u94 94),Z2047,Z2047⟩,Z2834⟩,⟨⟨Z244,(R (R Z4728 u60 60) u124 124),Z244,Z244⟩,⟨Z1254,(R (R Z6458 u30 30) u94 94),Z1254,Z1254⟩,Z2242,(R Z2996 u124 124)⟩,⟨⟨(R Z510 u78 78),Z4984,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1489 u30 30) u31 31),(R Z6920 u16 16),(R (R Z1489 u30 30) u31 31),(R (R Z1489 u30 30) u31 31)⟩,Z2480,(R Z3311 u124 124)⟩,⟨⟨Z810,Z5258,Z810,Z810⟩,⟨(R u107 Z1828 107),(R (R Z7259 u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2640,Z3563⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1083 87),(R (R Z5811 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z2077 102),(R (R Z7654 u30 30) u94 94),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2868⟩,⟨⟨(R u87 Z343 87),(R (R Z4761 u72 72) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1316,(R Z6710 u64 64),Z1316,Z1316⟩,(R u45 Z2301 45),(R u109 Z3134 109)⟩,⟨⟨(R Z587 u16 16),(R (R Z5039 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u95 Z1608 95),Z6972,(R u95 Z1608 95),(R u95 Z1608 95)⟩,(R u113 Z2509 113),Z3352⟩,⟨⟨(R u22 Z894 22),(R (R Z5370 u60 60) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1880,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1880,Z1880⟩,(R Z2678 u124 124),Z3617⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨(R u95 (R u87 Z1179 87) 95),(R (R Z5861 u60 60) u124 124),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2177,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2177,Z2177⟩,Z2886⟩,⟨⟨Z406,(R Z4837 u72 72),Z406,Z406⟩,⟨Z1353,(R Z6774 u16 16),Z1353,Z1353⟩,(R u109 Z2326 109),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z612,(R Z5083 u78 78),Z612,Z612⟩,⟨(R u95 Z1659 95),(R Z7065 u16 16),(R u95 Z1659 95),(R u95 Z1659 95)⟩,(R u49 Z2528 49),Z3413⟩,⟨⟨Z990,(R (R Z5605 u60 60) u124 124),Z990,Z990⟩,⟨(R u102 Z1975 102),(R Z7389 u16 16),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2725 113),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1016,Z5736,Z1016,Z1016⟩,⟨Z2017,(R (R Z7458 u30 30) u94 94),Z2017,Z2017⟩,Z2815⟩,⟨⟨(R u1 Z200 1),(R (R Z4544 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1214 22),(R (R Z6292 u16 16) u64 64),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2229 107),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2970 u60 60)⟩,⟨⟨Z483,(R Z4911 u78 78),Z483,Z483⟩,⟨Z1425,(R (R Z6852 u30 30) u94 94),Z1425,Z1425⟩,(R u109 (R u107 Z2409 107) 109),(R u95 Z3255 95)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5175 u60 60) u78 78) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u102 Z1770 102),(R Z7201 u64 64),(R u102 Z1770 102),(R u102 Z1770 102)⟩,(R u49 Z2588 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1032,(R (R Z5771 u60 60) u124 124),Z1032,Z1032⟩,⟨Z2055,(R (R Z7569 u30 30) u94 94),Z2055,Z2055⟩,Z2844⟩,⟨⟨Z258,(R Z4741 u72 72),Z258,Z258⟩,⟨Z1287,(R (R Z6534 u30 30) u94 94),Z1287,Z1287⟩,(R u43 Z2247 43),(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R u43 Z521 43),(R (R Z5009 u60 60) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u95 Z1504 95),(R (R Z6931 u16 16) u64 64),(R u95 Z1504 95),(R u95 Z1504 95)⟩,Z2484,(R Z3316 u124 124)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5282 u60 60) u124 124),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1849,(R (R Z7263 u30 30) u94 94),Z1849,Z1849⟩,Z2651,Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1099 22),(R (R Z5815 u60 60) u124 124),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z2086 102),(R (R Z7658 u30 30) u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2872⟩,⟨⟨Z354,(R Z4771 u72 72),Z354,Z354⟩,⟨Z1323,Z6719,Z1323,Z1323⟩,(R u45 Z2311 45),(R u109 Z3143 109)⟩,⟨⟨(R Z591 u16 16),Z5052,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u95 (R u87 Z1618 87) 95),Z6978,(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,(R u113 Z2513 113),Z3372⟩,⟨⟨Z929,Z5378,Z929,Z929⟩,⟨Z1885,(R Z7338 u16 16),Z1885,Z1885⟩,(R u49 Z2682 49),Z3632⟩⟩,⟨⟨⟨Z165,(R (R (R Z4038 u60 60) u72 72) u124 124),Z165,Z165⟩,⟨(R u95 (R u87 Z1183 87) 95),(R (R Z5867 u60 60) u124 124),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2203,(R (R Z7739 u30 30) u94 94),Z2203,Z2203⟩,Z2890⟩,⟨⟨(R u65 Z437 65),(R Z4863 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1358 u94 94),(R (R Z6784 u30 30) u94 94),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u45 Z2330 45),Z3195⟩,⟨⟨Z616,(R Z5116 u78 78),Z616,Z616⟩,⟨Z1669,(R (R Z7109 u30 30) u94 94),Z1669,Z1669⟩,(R u49 Z2532 49),Z3434⟩,⟨⟨Z994,(R (R Z5614 u60 60) u124 124),Z994,Z994⟩,⟨(R u102 Z1982 102),(R Z7410 u64 64),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u22 Z2749 22),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z999,(R (R Z5635 u60 60) u124 124),Z999,Z999⟩,⟨(R u102 Z1987 102),Z7429,(R u102 Z1987 102),(R u102 Z1987 102)⟩,Z2771⟩,⟨⟨Z177,(R (R Z4112 u60 60) u124 124),Z177,Z177⟩,⟨(R u95 (R u87 Z1188 87) 95),Z5981,(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨(R u43 Z2212 43),(R (R Z7778 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u113 Z2924 113)⟩,⟨⟨Z460,(R (R (R Z4873 u60 60) u72 72) u124 124),Z460,Z460⟩,⟨(R (R u27 Z1383 27) u31 31),Z6801,(R (R u27 Z1383 27) u31 31),(R (R u27 Z1383 27) u31 31)⟩,(R u45 Z2339 45),(R Z3208 u94 94)⟩,⟨⟨(R u45 Z634 45),(R Z5138 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7141 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2553 113),Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1021,(R (R Z5750 u60 60) u124 124),Z1021,Z1021⟩,⟨Z2028,(R Z7482 u64 64),Z2028,Z2028⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z225 65),(R (R Z4684 u60 60) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1221,Z6354,Z1221,Z1221⟩,⟨(R u107 Z2235 107),(R Z7845 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2989⟩,⟨⟨Z500,(R (R Z4934 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1460 u91 91),(R Z6882 u64 64),(R Z1460 u91 91),(R Z1460 u91 91)⟩,(R Z2456 u64 64),Z3298⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R (R (R Z5187 u60 60) u78 78) u124 124),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1781,Z7233,Z1781,Z1781⟩,(R u113 Z2605 113),Z3505⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1037,Z5782,Z1037,Z1037⟩,⟨Z2066,(R (R Z7600 u30 30) u94 94),Z2066,Z2066⟩,Z2853⟩,⟨⟨Z309,(R Z4749 u72 72),Z309,Z309⟩,⟨Z1305,(R (R Z6588 u30 30) u94 94),Z1305,Z1305⟩,(R u107 Z2272 107),(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z5018 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1510,Z6947,Z1510,Z1510⟩,(R u49 Z2496 49),Z3324⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5307 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1859,Z7279,Z1859,Z1859⟩,Z2661,Z3593⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨(R u22 Z1108 22),(R (R Z5850 u60 60) u124 124),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7680,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2879⟩,⟨⟨Z363,(R Z4792 u72 72),Z363,Z363⟩,⟨Z1336,Z6744,Z1336,Z1336⟩,(R u109 Z2316 109),Z3153⟩,⟨⟨Z602,(R Z5063 u78 78),Z602,Z602⟩,⟨(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R Z7005 u30 30) u94 94),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64),(R (R (R (R Z1648 u16 16) u30 30) u31 31) u64 64)⟩,(R u113 Z2521 113),Z3385⟩,⟨⟨(R Z934 u86 86),(R (R Z5409 u60 60) u124 124),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1913 u38 38),(R (R (R Z7364 u16 16) u30 30) u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u113 Z2708 113),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1003,(R (R Z5650 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u102 Z1991 102),(R (R Z7444 u30 30) u94 94),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R Z2782 u86 86)⟩,⟨⟨(R Z188 u72 72),(R (R Z4242 u60 60) u124 124),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R Z6068 u30 30) u94 94),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨(R u43 Z2222 43),(R (R Z7784 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942⟩,⟨⟨Z471,(R (R (R Z4895 u60 60) u72 72) u124 124),Z471,Z471⟩,⟨(R u27 Z1414 27),Z6824,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u109 (R u102 Z2360 102) 109),(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u109 Z663 109),(R Z5151 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1731,Z1731⟩,(R u113 Z2557 113),Z3462⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5755,Z1025,Z1025⟩,⟨Z2043,(R (R Z7522 u30 30) u94 94),Z2043,Z2043⟩,(R u87 Z2831 87)⟩,⟨⟨(R u65 Z232 65),(R (R Z4724 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1236 87),(R (R Z6416 u30 30) u94 94),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2239 107),(R Z7851 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z507 u78 78),(R (R Z4949 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z6892 u30 30) u94 94),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,(R (R Z2460 u16 16) u64 64),Z3305⟩,⟨⟨(R u95 Z758 95),Z5203,(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u107 Z1818 107),(R (R Z7248 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3831,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1041,(R (R Z5799 u60 60) u124 124),Z1041,Z1041⟩,⟨(R Z2072 u38 38),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z2072 u38 38),(R Z2072 u38 38)⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z325 u23 23),(R (R Z4755 u72 72) u78 78),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1310,(R (R (R Z6598 u30 30) u64 64) u94 94),Z1310,Z1310⟩,(R u45 Z2297 45),(R u45 Z3117 45)⟩,⟨⟨Z565,Z5025,Z565,Z565⟩,⟨(R u95 Z1602 95),Z6961,(R u95 Z1602 95),(R u95 Z1602 95)⟩,(R u113 Z2506 113),Z3337⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5347,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1875,Z1875⟩,(R Z2675 u124 124),Z3614⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R Z5857 u60 60) u124 124),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7696 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2883⟩,⟨⟨Z372,(R Z4833 u72 72),Z372,Z372⟩,⟨Z1347,(R Z6764 u16 16),Z1347,Z1347⟩,(R u109 Z2323 109),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z609,(R Z5079 u78 78),Z609,Z609⟩,⟨(R u95 Z1656 95),Z7049,(R u95 Z1656 95),(R u95 Z1656 95)⟩,(R u49 Z2525 49),Z3393⟩,⟨⟨(R u87 Z969 87),(R (R Z5415 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u109 Z1931 109),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2718 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1007,(R (R Z5722 u60 60) u124 124),Z1007,Z1007⟩,⟨(R u102 Z1995 102),(R (R Z7455 u30 30) u94 94),(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R Z2810 u23 23)⟩,⟨⟨(R Z193 u72 72),Z4294,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1201,(R Z6230 u64 64),Z1201,Z1201⟩,⟨(R u107 Z2226 107),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2965⟩,⟨⟨Z479,(R (R (R Z4901 u60 60) u72 72) u124 124),Z479,Z479⟩,⟨(R u27 Z1419 27),(R (R Z6849 u30 30) u94 94),(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u45 (R u43 Z2393 43) 45),(R u95 Z3241 95)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5159 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1756 u38 38),(R Z7186 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u49 Z2579 49),Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5768,Z1029,Z1029⟩,⟨Z2048,(R (R Z7535 u30 30) u94 94),Z2048,Z2048⟩,Z2840⟩,⟨⟨Z247,(R (R Z4733 u72 72) u78 78),Z247,Z247⟩,⟨(R u27 Z1255 27),(R (R Z6460 u30 30) u94 94),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u43 Z2243 43),Z2997⟩,⟨⟨(R Z511 u78 78),Z4987,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1490 u30 30) u31 31),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R Z1490 u30 30) u31 31),(R (R Z1490 u30 30) u31 31)⟩,Z2481,(R Z3312 u124 124)⟩,⟨⟨Z813,(R (R Z5265 u60 60) u124 124),Z813,Z813⟩,⟨(R u107 Z1830 107),(R (R Z7260 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2647,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1093 u86 86),Z5812,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u102 Z2078 102),(R (R Z7655 u30 30) u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2869⟩,⟨⟨(R u87 Z345 87),(R (R Z4763 u72 72) u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,Z6713,Z1317,Z1317⟩,(R u45 Z2306 45),(R u109 Z3137 109)⟩,⟨⟨(R Z588 u16 16),(R (R Z5044 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R (R Z6973 u30 30) u94 94),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,(R u113 Z2510 113),Z3353⟩,⟨⟨Z907,Z5373,Z907,Z907⟩,⟨Z1881,(R Z7333 u16 16),Z1881,Z1881⟩,(R Z2679 u124 124),Z3618⟩⟩,⟨⟨⟨Z162,Z3886,Z162,Z162⟩,⟨(R u87 Z1180 87),Z5862,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2178,(R (R Z7735 u30 30) u94 94),Z2178,Z2178⟩,Z2887⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1354 u94 94),(R Z6776 u16 16),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2327 109),Z3185⟩,⟨⟨Z613,(R (R (R Z5085 u60 60) u78 78) u124 124),Z613,Z613⟩,⟨(R u95 Z1660 95),(R (R Z7073 u30 30) u94 94),(R u95 Z1660 95),(R u95 Z1660 95)⟩,(R u49 Z2529 49),Z3417⟩,⟨⟨Z991,Z5606,Z991,Z991⟩,⟨(R u102 Z1976 102),Z7399,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u113 Z2726 113),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1017,(R (R Z5740 u60 60) u124 124),Z1017,Z1017⟩,⟨Z2018,(R (R Z7459 u30 30) u94 94),Z2018,Z2018⟩,Z2816⟩,⟨⟨(R u1 Z201 1),(R (R Z4578 u60 60) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1215 22),Z6301,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2230 107),(R (R (R Z7795 u30 30) u64 64) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z2972 u60 60)⟩,⟨⟨Z484,(R Z4914 u78 78),Z484,Z484⟩,⟨Z1450,(R (R (R Z6855 u30 30) u64 64) u94 94),Z1450,Z1450⟩,(R u109 (R u107 Z2419 107) 109),Z3258⟩,⟨⟨Z724,(R Z5176 u78 78),Z724,Z724⟩,⟨Z1771,Z7209,Z1771,Z1771⟩,(R u49 Z2591 49),Z3496⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3823,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1033,Z5772,Z1033,Z1033⟩,⟨Z2056,Z7574,Z2056,Z2056⟩,Z2846⟩,⟨⟨(R u22 Z261 22),(R Z4742 u72 72),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1290,(R (R Z6574 u30 30) u94 94),Z1290,Z1290⟩,(R u43 Z2249 43),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5010,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u95 Z1505 95),Z6933,(R u95 Z1505 95),(R u95 Z1505 95)⟩,Z2485,Z3317⟩,⟨⟨(R Z826 u78 78),(R (R Z5295 u60 60) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1850,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1850,Z1850⟩,(R Z2652 u60 60),Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),(R (R Z5840 u60 60) u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z2087 102),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,Z2874⟩,⟨⟨Z356,(R Z4774 u72 72),Z356,Z356⟩,⟨Z1327,(R (R Z6722 u30 30) u94 94),Z1327,Z1327⟩,(R u45 Z2312 45),(R u109 Z3145 109)⟩,⟨⟨Z593,Z5053,Z593,Z593⟩,⟨(R u95 (R Z1621 u91 91) 95),(R (R Z6992 u30 30) u94 94),(R u95 (R Z1621 u91 91) 95),(R u95 (R Z1621 u91 91) 95)⟩,(R u113 Z2515 113),Z3373⟩,⟨⟨(R Z930 u86 86),(R (R Z5379 u60 60) u124 124),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1886,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1886,Z1886⟩,(R u49 Z2687 49),Z3633⟩⟩,⟨⟨⟨Z166,(R (R (R Z4039 u60 60) u72 72) u124 124),Z166,Z166⟩,⟨(R u87 Z1184 87),(R (R Z5869 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2204,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2204,Z2204⟩,Z2891⟩,⟨⟨(R u65 Z440 65),(R Z4864 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1359 u94 94),Z6788,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2332 45),Z3198⟩,⟨⟨Z617,(R Z5117 u78 78),Z617,Z617⟩,⟨Z1670,Z7112,Z1670,Z1670⟩,(R u113 Z2549 113),Z3437⟩,⟨⟨Z995,Z5618,Z995,Z995⟩,⟨(R u102 Z1983 102),Z7411,(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R Z2755 u38 38),Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25202 ok25202)
