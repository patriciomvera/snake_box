import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s37708 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3326229) (lf 8560172040397571784730) (lf 286731)) (node (lf 22542605918217) (lf 6862891436130552741904) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839118409) (lf 9372062977818008420398) (lf 5839118409) (lf 5839118409)) (node (lf 2105561) (lf 1044950573076250706) (lf 2105561) (lf 2105561))) (node (node (lf 9887652997286160605194) (lf 3547567) (lf 7748542345840383574084) (lf 9887652997286160605194)) (node (lf 97318524477583) (lf 8855148807692109463576) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758931085) (lf 8855419053356566134862) (lf 13758931085) (lf 13758931085)) (node (lf 131956697825452) (lf 7748515291257270468616) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 7674638256168252833928) (lf 3441009) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 8043618171436002656284) (lf 1515577) (lf 1515577)) (node (lf 990910679573217476) (lf 1157516373094875148) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204444672243) (lf 8560172032700990390284) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 990895282853224588) (lf 878304192522305566) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341855) (lf 7895990182247599030312) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 1157516374034399258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619420) (lf 9224317870850037137422) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1171591) (lf 3359007) (lf 9076897047244492931098) (lf 1171591)) (node (lf 128105521160359) (lf 8043537100045640073232) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485861384) (lf 9371900852629469298742) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 6051162634893771505672) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3490121) (lf 9224471026222716846154) (lf 918828891648401540)) (node (lf 11879702701) (lf 8043618169236979400728) (lf 11879702701) (lf 11879702701)) (node (lf 122059683872910) (lf 9372062999808240975958) (lf 122059683872910) (lf 122059683872910)) (node (lf 1648386739964330030) (lf 9076897037348888281096) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 117658348617862) (lf 3408249) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416622745) (lf 9298140883638609985564) (lf 12416622745) (lf 12416622745)) (node (lf 16577716439) (lf 725164211931660302) (lf 16577716439) (lf 16577716439)) (node (lf 9150697582724241866934) (lf 9076897039547911536652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270361) (lf 954862082686615587) (lf 270361) (lf 270361)) (node (lf 499761) (lf 7822320299542938452008) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 1107970179386490906) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 945846087204503572) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92918464454789) (lf 3375401) (lf 7748542328248197529636) (lf 92918464454789)) (node (lf 12483674284) (lf 9371846788543219826704) (lf 12483674284) (lf 12483674284)) (node (lf 43435877294091) (lf 9298122885732774887482) (lf 43435877294091) (lf 43435877294091)) (node (lf 66527500509225) (lf 9224011622776840503304) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 96216999387271) (lf 3391829) (lf 96216999387271) (lf 96216999387271)) (node (lf 16241868980) (lf 7526983236581629083676) (lf 16241868980) (lf 16241868980)) (node (lf 14027432081) (lf 137449759055994) (lf 14027432081) (lf 14027432081)) (node (lf 1990867) (lf 882782497342128140) (lf 1990867) (lf 1990867))) (node (node (lf 50029725442059) (lf 3473789) (lf 50029725442059) (lf 50029725442059)) (node (lf 1532059) (lf 8043591150937750011934) (lf 1532059) (lf 1532059)) (node (lf 14564368585) (lf 1098956383061966862) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 7748326143371455447054) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 95119098552453) (lf 1080977167783411747) (lf 95119098552453) (lf 95119098552453)) (node (lf 1515697) (lf 9298239969427482083368) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 1107975679092113444) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 1126007667169984532) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1812045835) (lf 3391797) (lf 7748515307749944885286) (lf 1812045835)) (node (lf 1417381) (lf 6862891440528599253016) (lf 1417381) (lf 1417381)) (node (lf 1679437) (lf 9371909869724328706120) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 8559982879317617229832) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898509) (lf 3228003) (lf 44531361898509) (lf 44531361898509)) (node (lf 1396180759832092710) (lf 7822194192156302082076) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 51132995625029) (lf 945844441561317384) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664330421) (lf 7231862344203410636812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 702645107102547992) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107357) (lf 8043699237328807100446) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 111059332055060) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445885018) (lf 8560036925811680657422) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1324083581899038754) (lf 6198790635077291409424) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 178126521466949) (lf 8043618181331607306286) (lf 178126521466949) (lf 178126521466949)) (node (lf 729169) (lf 909834885526011972) (lf 729169) (lf 729169)) (node (lf 3326217) (lf 7231862351899992031258) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3473689) (lf 7748542322750639390746) (lf 1597575)) (node (lf 57727112241161) (lf 9371648630159615164432) (lf 57727112241161) (lf 57727112241161)) (node (lf 21878194248) (lf 8043618184630142189620) (lf 21878194248) (lf 21878194248)) (node (lf 9445732885817342951584) (lf 1157560358258262098) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321394720901) (lf 3260741) (lf 9224281871739832057924) (lf 86321394720901)) (node (lf 855780697969049742) (lf 6862945483724127797272) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214671) (lf 9150666037728258162766) (lf 5302214671) (lf 5302214671)) (node (lf 7584178255) (lf 9224254817156718952456) (lf 7584178255) (lf 7584178255))) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639543) (lf 9371783744745506291740) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716100) (lf 1157540562351046668) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 7748542315054057996300) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52231030431771) (lf 981871586225446942) (lf 52231030431771) (lf 52231030431771)) (node (lf 17114325179) (lf 9297942731852075089960) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 909815645750247450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498824769596) (lf 738675003700232212) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 22541666230281) (lf 3178789) (lf 7453232293481722200100) (lf 22541666230281)) (node (lf 101716168319113) (lf 7379508356586416799760) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 9372080996614564446262) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876133) (lf 8559919828922833928200) (lf 1876133) (lf 1876133))) (node (node (lf 1171471) (lf 3293515) (lf 9224471030620763357266) (lf 1171471)) (node (lf 11879686313) (lf 9298059816646293913624) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 9372026973210245202010) (lf 5436448841) (lf 5436448841)) (node (lf 16175145137) (lf 5682236762817187397644) (lf 16175145137) (lf 16175145137))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 6862945487022662680606) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 1157515273717448718) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 747675606019375118) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319065) (lf 1144014369366392867) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 7896134297435675148328) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 747687700647411745) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 1125990074983677972) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110512261111941) (lf 3522857) (lf 9224281854147646013476) (lf 110512261111941)) (node (lf 1523886) (lf 8043708236831480463376) (lf 1523886) (lf 1523886)) (node (lf 58829174300683) (lf 9298140900131284402234) (lf 58829174300683) (lf 58829174300683)) (node (lf 132506789404873) (lf 882780298318872584) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198713999) (lf 3359067) (lf 113811198713999) (lf 113811198713999)) (node (lf 11363464596172608667668) (lf 8043492070646436053020) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1728595) (lf 725157614459142152) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1098955282677137420) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 7527109338470707314718) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 1125988427059118094) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 9224065669270903930894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125905424130181) (lf 1144030862041055267) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105521) (lf 7822230229749414133804) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 882796797234806822) (lf 14967070879) (lf 14967070879)) (node (lf 3293443) (lf 1107996566926999572) (lf 3293443) (lf 3293443)))) (node (node (node (lf 5033385995) (lf 3473719) (lf 7748542329347709157414) (lf 5033385995)) (node (lf 97318390243469) (lf 8043483061248158040088) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493409292) (lf 9372062992111659581512) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 876619) (lf 6125057697579801018376) (lf 876619) (lf 876619))) (node (node (lf 82208726765350394861289480) (lf 3178857) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639143) (lf 7379481341585722294300) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158293) (lf 1157559253780561928) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150688575524852891828) (lf 9002749775282748817420) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 33537051025429) (lf 981868287690563608) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091061) (lf 9150512888952648220702) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 127550328414228) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140467) (lf 7453367389375915655182) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 96218610196615) (lf 7379382255796850196496) (lf 96218610196615) (lf 96218610196615)) (node (lf 125908377215173) (lf 7822347324439237607470) (lf 125908377215173) (lf 125908377215173)) (node (lf 663585) (lf 1157552660737228868) (lf 663585) (lf 663585)) (node (lf 3211535) (lf 9002749782979330211866) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 13221568645) (lf 3244315) (lf 9224281848650087874586) (lf 13221568645)) (node (lf 89464347826477860678582308) (lf 7526983229984559317008) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5973286981) (lf 9372026952319524274228) (lf 5973286981) (lf 5973286981)) (node (lf 1990885) (lf 1157562558757945448) (lf 1990885) (lf 1990885))) (node (node (lf 112710479126669) (lf 3211591) (lf 9224416979728653418564) (lf 112710479126669)) (node (lf 3288719377) (lf 7379472332187444281368) (lf 3288719377) (lf 3288719377)) (node (lf 6375989263) (lf 9372026969911710318676) (lf 6375989263) (lf 6375989263)) (node (lf 7583948847) (lf 9076707886164538376200) (lf 7583948847) (lf 7583948847))) (node (node (lf 12282224793) (lf 3309941) (lf 12282224793) (lf 12282224793)) (node (lf 3825541145) (lf 7822338307344378200092) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907539) (lf 1098966829160628236) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310421719) (lf 9224281840953506480140) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10551960982613844549646) (lf 981877083783626787) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819226783) (lf 8855256902879259574312) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 1157540563290570778) (lf 6241869853) (lf 6241869853)) (node (lf 2089087) (lf 945840589646282772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1188989886728896521) (lf 3309861) (lf 9076545771971115532324) (lf 1188989886728896521)) (node (lf 128105521160329) (lf 7379535378184181071888) (lf 128105521160329) (lf 128105521160329)) (node (lf 972891882211803272) (lf 8043699252721969889338) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577798375) (lf 5682236760618164142088) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603766799) (lf 3490125) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686353) (lf 9372080980121890029592) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 9372063014101892137072) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 7453124193896525578252) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393353) (lf 3219847) (lf 12416393353) (lf 12416393353)) (node (lf 11585104751533025091610) (lf 8043555122140730982430) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973385241) (lf 882794047180668942) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445145505848) (lf 1044913185855012878) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1351717) (lf 1144016568389681187) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 8043744278822639026216) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 882795697723179044) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 1098969576328445972) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 9224317882944665042980) (lf 110512261243017)) (node (lf 1351112876781576228) (lf 9371873810140984098832) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 12175328513094859710474) (lf 9371864833728054919240) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 128108474212521) (lf 1098953083653881864) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 783713206245908614) (lf 3408225) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12685058213) (lf 9371657643955939688476) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 725164211529007112) (lf 185823505596499) (lf 185823505596499)) (node (lf 1675407238955171892) (lf 6125012663782550487052) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10404369013426366930954) (lf 702640709056036880) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 8043618172535514284062) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278219) (lf 141298250317844) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979451) (lf 7748371179367729233934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 810742502202318980) (lf 1117012562409111587) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663171) (lf 7379508373079091216430) (lf 1663171) (lf 1663171)) (node (lf 17114587343) (lf 1157540564095877158) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 1126015363751493652) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42332338626571) (lf 3506491) (lf 9224281855247157641254) (lf 42332338626571)) (node (lf 11611185293) (lf 6346391613663047041048) (lf 11611185293) (lf 11611185293)) (node (lf 13758980293) (lf 9372026965513663807564) (lf 13758980293) (lf 13758980293)) (node (lf 16980517037) (lf 8560027915313891016712) (lf 16980517037) (lf 16980517037))) (node (node (lf 79724190736521) (lf 3211631) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564855) (lf 8043591149838238384156) (lf 1564855) (lf 1564855)) (node (lf 102762974726248130400518164) (lf 1157562552315494408) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 69827109511255) (lf 7453232280287582666764) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85835946946058649289785356) (lf 900805692213190684) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228341807) (lf 8855419026968287068190) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 135247849332756) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663513306) (lf 9076680867865308987406) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 819750800968704134) (lf 8855121781696298680336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747289221) (lf 9150512897748741242926) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827025) (lf 1126007669787672644) (lf 1827025) (lf 1827025)) (node (lf 3408145) (lf 7453232287984164061210) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 882795696314450053) (lf 3391773) (lf 9224317877447106904090) (lf 882795696314450053)) (node (lf 101716168335525) (lf 8043492064049366286352) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436416009) (lf 9150485880549023481910) (lf 5436416009) (lf 5436416009)) (node (lf 1990851) (lf 1126035157578367094) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3342663) (lf 8560235117180634153034) (lf 112711552835717)) (node (lf 7583703085) (lf 7379508360984463310872) (lf 7583703085) (lf 7583703085)) (node (lf 999913480378728590) (lf 9371927891819419615318) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523472943) (lf 9076743914961557405704) (lf 8523472943) (lf 8523472943))) (node (node (lf 12282224775) (lf 3252619) (lf 12282224775) (lf 12282224775)) (node (lf 12416639145) (lf 8043735265026314502172) (lf 12416639145) (lf 12416639145)) (node (lf 14564384979) (lf 1125988426924900364) (lf 14564384979) (lf 14564384979)) (node (lf 135805189939383) (lf 9224317869750525509644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8191210140627843104910) (lf 954870335063883822) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 8043618178033072422952) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 1098966830100152346) (lf 8389369933) (lf 8389369933)) (node (lf 8523800671) (lf 1125984577425457172) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 110510650499207) (lf 3227943) (lf 8560172045895129923620) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 7822320286348798918672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560262142083443753096) (lf 9371873833230728282170) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1908841) (lf 7453124191697502322696) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196810) (lf 3227987) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308986039) (lf 6641539521041959993372) (lf 16308986039) (lf 16308986039)) (node (lf 16174948559) (lf 88520082333708) (lf 16174948559) (lf 16174948559)) (node (lf 16577880275) (lf 9224011624975863758860) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 16845873339) (lf 8043564129339985739806) (lf 16845873339) (lf 16845873339)) (node (lf 14564384981) (lf 945844441963970574) (lf 14564384981) (lf 14564384981)) (node (lf 136905775456441) (lf 6051225688587089690638) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1315075283132653602) (lf 1144026463994478627) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548473) (lf 8855419032465845207080) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 1044925284308811812) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 945863679390810132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379454317793297612932) (lf 3408175) (lf 9076897052742051069988) (lf 7379454317793297612932)) (node (lf 11879686285) (lf 5829873772398985314328) (lf 11879686285) (lf 11879686285)) (node (lf 981897982156300482) (lf 8043744296414825070664) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835670185) (lf 6125012661583527231496) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 927837191354310790) (lf 3514795) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 1157532865501102088) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104933028021) (lf 9002704739286475030540) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073885339) (lf 927820693310300176) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107757) (lf 9371783745845017919518) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 107762944606228) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243630683) (lf 9224110705267177717774) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1026919682631049348) (lf 1144046259834699888) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1459212463857270853) (lf 7896026214343152943150) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 1157560355305472038) (lf 778329) (lf 778329)) (node (lf 3547567) (lf 1108019656671526932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3440961) (lf 9224416963235979001894) (lf 24740957921293)) (node (lf 3154436111) (lf 7379409281792660979736) (lf 3154436111) (lf 3154436111)) (node (lf 14027432133) (lf 8855401038958056620110) (lf 14027432133) (lf 14027432133)) (node (lf 15369609389) (lf 7748380183268449107976) (lf 15369609389) (lf 15369609389))) (node (node (lf 114910844559497) (lf 3309935) (lf 114910844559497) (lf 114910844559497)) (node (lf 2023607) (lf 7379535384781250838556) (lf 2023607) (lf 2023607)) (node (lf 134704470319301) (lf 725164211797442572) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 9076545758776975998988) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 846764701413228684) (lf 1080949679992365084) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228309023) (lf 9372026940224896368670) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 738678859909857306) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052310303523002) (lf 9002920913168100835342) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1035927981531652230) (lf 5829873768000938803216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 9150548926545760272430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1810641) (lf 1157552661139882058) (lf 1810641) (lf 1810641)) (node (lf 3522833) (lf 9076545766473557393434) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 17314365450) (lf 3375385) (lf 9002893898167406329882) (lf 17314365450)) (node (lf 57727112241189) (lf 7379400270195359711248) (lf 57727112241189) (lf 57727112241189)) (node (lf 179226167328840) (lf 9372080992216517935150) (lf 179226167328840) (lf 179226167328840)) (node (lf 1777825) (lf 1157552661676752978) (lf 1777825) (lf 1777825))) (node (node (lf 9887797112474236461066) (lf 3178821) (lf 8560199085085080240196) (lf 9887797112474236461066)) (node (lf 12819226791) (lf 9150296712871999160344) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 9150566958536455831630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554572898476) (lf 8560172030501967134728) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 29139004497941) (lf 3457393) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655861) (lf 8855274910680699322396) (lf 3825655861) (lf 3825655861)) (node (lf 1098999269854716114) (lf 882794047046451212) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538391) (lf 9002893890470824935436) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1302559) (lf 927828389891694622) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 8043564134837543878696) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 882794047985975322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619388) (lf 9003056021156922195982) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 9224470999834437779482) (lf 11208351879)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 9150666024534118629430) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 6124949611188743929864) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453732493) (lf 3539273) (lf 9224480033421971603530) (lf 918828892453732493)) (node (lf 11879702697) (lf 7600959361861928157208) (lf 11879702697) (lf 11879702697)) (node (lf 5436465229) (lf 9372081014206750490710) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 9224470989938833129480) (lf 1974385) (lf 1974385))) (node (node (lf 117659959279768) (lf 3424633) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622837) (lf 9371927859933582409756) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101266) (lf 1157509776159227918) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9372063017957162926262) (lf 9224470992137856385036) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270353) (lf 981883680853491747) (lf 270353) (lf 270353)) (node (lf 499745) (lf 7896107275837910876200) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 1157560354500165658) (lf 16980353243) (lf 16980353243)) (node (lf 1153061709118423230) (lf 1044925280483049492) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 110510650499205) (lf 3424553) (lf 8560199067492894195748) (lf 110510650499205)) (node (lf 12483674284) (lf 7822338300747308433424) (lf 12483674284) (lf 12483674284)) (node (lf 58829979623499) (lf 9371909862027747311674) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098088) (lf 693629111150739464) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113809185431687) (lf 3424597) (lf 113809185431687) (lf 113809185431687)) (node (lf 16241868982) (lf 7600770212876601507868) (lf 16241868982) (lf 16241868982)) (node (lf 16174948553) (lf 630578716837249032) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 909804095509004300) (lf 2007157) (lf 2007157))) (node (node (lf 50031738724379) (lf 3506557) (lf 50031738724379) (lf 50031738724379)) (node (lf 2056379) (lf 6863008537417445982238) (lf 2056379) (lf 2056379)) (node (lf 16711885013) (lf 1157559254183215118) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 8559982882616152113166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125905692598437) (lf 1144027563506122787) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515681) (lf 9372026945722454507560) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 1157560355171254308) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 945866977925742612) (lf 3252619) (lf 3252619)))) (node (node (node (lf 5033271307) (lf 3359031) (lf 9002893904764476096550) (lf 5033271307)) (node (lf 12684992653) (lf 7379400274593406222360) (lf 12684992653) (lf 12684992653)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579047833768) (lf 9002704737087451774984) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175854089) (lf 3260771) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639143) (lf 8043555121041219354652) (lf 12416639143) (lf 12416639143)) (node (lf 64327672045651) (lf 1044923633363648520) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298276040563618513108) (lf 7453223273088327909388) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 119859250954395) (lf 878287699444989976) (lf 119859250954395) (lf 119859250954395)) (node (lf 16980091067) (lf 7896134291938117009438) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 115454224113684) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445884986) (lf 9002758783581515202574) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1324087979945549858) (lf 6346364587667236257808) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 117111747322053) (lf 7600959373956556062766) (lf 117111747322053) (lf 117111747322053)) (node (lf 1056857) (lf 945863679390810145) (lf 1056857) (lf 1056857)) (node (lf 3178765) (lf 7453223280784909303834) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 13020217476) (lf 3490073) (lf 8560199061995336056858) (lf 13020217476)) (node (lf 26940786647049) (lf 6198817656675055681552) (lf 26940786647049) (lf 26940786647049)) (node (lf 21878194254) (lf 9371864822732938641460) (lf 21878194254) (lf 21878194254)) (node (lf 876579) (lf 1157562557281550418) (lf 876579) (lf 876579))) (node (node (lf 95117487743109) (lf 3293509) (lf 9002956971651933814852) (lf 95117487743109)) (node (lf 1450033) (lf 7379454317788934766616) (lf 1450033) (lf 1450033)) (node (lf 5302214671) (lf 9372026966613175435342) (lf 5302214671) (lf 5302214671)) (node (lf 7584178223) (lf 7748542312855034740744) (lf 7584178223) (lf 7584178223))) (node (node (lf 1243039678521868309) (lf 3178869) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 3825639465) (lf 7527172387765978988572) (lf 3825639465) (lf 3825639465)) (node (lf 1761367) (lf 1044923633632083980) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 8560199054298754662412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551816850933027127310) (lf 981891931754414110) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819292335) (lf 9371729708147047514152) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 909811795781828634) (lf 6241869909) (lf 6241869909)) (node (lf 16980599029) (lf 747682203089190932) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40133852274697) (lf 3195173) (lf 7748380198661611896868) (lf 40133852274697)) (node (lf 128105521160357) (lf 7600869285471334072336) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035209) (lf 8043681238323460374586) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 9002641686692668473352) (lf 16443547845) (lf 16443547845))) (node (node (lf 17043571204107) (lf 3342667) (lf 9076897090125446414440) (lf 17043571204107)) (node (lf 11879686289) (lf 9371846792941266337816) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 9372063002007264231514) (lf 7583965261) (lf 7583965261)) (node (lf 132506789224625) (lf 6051171644292049518604) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774804) (lf 3539321) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1531963) (lf 7379454321087469649950) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 747686058359308302) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950943320) (lf 882783596853755918) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1319057) (lf 1144021519950659638) (lf 1319057) (lf 1319057)) (node (lf 401441) (lf 8043708250025619996712) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 747687708901818404) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 882796790993436692) (lf 1056893) (lf 1056893)))) (node (node (node (lf 92919001391241) (lf 3375405) (lf 8560235096289913225252) (lf 92919001391241)) (node (lf 1417261) (lf 8855364976076177129488) (lf 1417261) (lf 1417261)) (node (lf 58829979607051) (lf 9371927876426256826426) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404841) (lf 909801896485748744) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938911367) (lf 3391835) (lf 96217938911367) (lf 96217938911367)) (node (lf 11363716799950966136868) (lf 8855148809891132719132) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033618231379) (lf 1157503178686709768) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 1107962482066096140) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738707979) (lf 3539327) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124077) (lf 7600896314765679738910) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1157562552718147598) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 6125057700878335901710) (lf 2056315) (lf 2056315))) (node (node (lf 99517413499013) (lf 981902372551442467) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105505) (lf 8043618180232095678508) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 1157532867514368038) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 1126010965704917012) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1155085) (lf 3359035) (lf 8560199068592405823526) (lf 1155085)) (node (lf 11879686309) (lf 9150287705672744402968) (lf 11879686309) (lf 11879686309)) (node (lf 114912724082885) (lf 9372081006510169096264) (lf 114912724082885) (lf 114912724082885)) (node (lf 8255266891) (lf 7231862342004387381256) (lf 8255266891) (lf 8255266891))) (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669479) (lf 8043564128240474112028) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 1107974028146950152) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 9076536751577721241612) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 51129237069845) (lf 878288799225069596) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992669) (lf 9371873817837565493278) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 141302814277652) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067229371) (lf 7748515294555805351950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 127005875314855) (lf 7600743184681767469072) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111478853765) (lf 7896134300734210031662) (lf 117111478853765) (lf 117111478853765)) (node (lf 106390194915959185433296928) (lf 1098986069003108385) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244303) (lf 9076536759274302636058) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 11074117765) (lf 3277083) (lf 8560235090792355086362) (lf 11074117765)) (node (lf 89464347826477860678582280) (lf 7600770206279531741200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7047028805) (lf 9372080995515052818484) (lf 7047028805) (lf 7047028805)) (node (lf 1876163) (lf 1157560360539963508) (lf 1876163) (lf 1876163))) (node (node (lf 112711552868493) (lf 3227975) (lf 9076897070334237114436) (lf 112711552868493)) (node (lf 7583703087) (lf 7822194189957278826520) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300559) (lf 9372081013107238862932) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523702351) (lf 9224281838754483224584) (lf 8523702351) (lf 8523702351))) (node (node (lf 14429708441) (lf 3342709) (lf 14429708441) (lf 14429708441)) (node (lf 8120639529) (lf 8043699236229295472668) (lf 8120639529) (lf 8120639529)) (node (lf 7986667603) (lf 1157559254048997388) (lf 7986667603) (lf 7986667603)) (node (lf 140204310323415) (lf 8560235083095773691916) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671579279) (lf 954857684640038947) (lf 10671579279) (lf 10671579279)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1044923634571608090) (lf 6241820749) (lf 6241820749)) (node (lf 8523833463) (lf 1044919782924828692) (lf 8523833463) (lf 8523833463)))) (node (node (node (lf 1188989886728962057) (lf 3326245) (lf 9224119724561060380708) (lf 1188989886728962057)) (node (lf 6789194545579406164104) (lf 8043618164838932889616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1044949476249731208) (lf 7896134307331279798330) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257831) (lf 6051171642093026263048) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3539277) (lf 43432789811215) (lf 43432789811215)) (node (lf 12550856885) (lf 6198817663272125448220) (lf 12550856885) (lf 12550856885)) (node (lf 7583965201) (lf 9372081028500401651824) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 7748272099076415275020) (lf 16443662547) (lf 16443662547))) (node (node (lf 14563877001) (lf 3244411) (lf 14563877001) (lf 14563877001)) (node (lf 11585104751533025091610) (lf 6862972508620426952734) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 1157532865903755278) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955257345633878072) (lf 1098956382188765198) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078370853) (lf 981894683016511560) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 8855401018067335692328) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 1157532867380150308) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 1107976775717404692) (lf 2105597) (lf 2105597)))) (node (node (node (lf 6198790635083801870468) (lf 3506477) (lf 9003056033251550101540) (lf 6198790635083801870468)) (node (lf 1351112876781576204) (lf 8043744265628499492880) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 12175328519691929477130) (lf 8855365006862502707272) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 136905372803273) (lf 1107960283042840584) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764486) (lf 3440993) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443220149) (lf 6641584557038233780252) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 738678858701897736) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 7231817308207136849932) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10404369013426501148682) (lf 711647908310794256) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074909) (lf 8855274911780210950174) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 91270269943828) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732002907) (lf 8560027918612425900046) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1026919682631073957) (lf 1135026961187029027) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1728707) (lf 7600869301964008489006) (lf 1728707) (lf 1728707)) (node (lf 14966972575) (lf 1157552658723962918) (lf 14966972575) (lf 14966972575)) (node (lf 3449251) (lf 1099005860212703252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957888523) (lf 3350935) (lf 9002956955159259398182) (lf 24740957888523)) (node (lf 12684992653) (lf 6420178589958019465240) (lf 12684992653) (lf 12684992653)) (node (lf 112713566560397) (lf 9372062994310682837068) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174915757) (lf 9076536749378697986056) (lf 16174915757) (lf 16174915757))) (node (node (lf 114908697059469) (lf 3244399) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577454263) (lf 6863008536317934354460) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 725157614727577612) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827109511223) (lf 7748380185467472363532) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127537679366701088780) (lf 954848888546943004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228341791) (lf 9150566932148176764958) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 135250735710228) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663513274) (lf 9224254820455253835790) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1035927981531660455) (lf 9150269686876188377104) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 125907840311429) (lf 9298086850338686091310) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105567) (lf 1157562556342026308) (lf 2105567) (lf 2105567)) (node (lf 3440913) (lf 7748380193164053757978) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 9597689991) (lf 3440925) (lf 9003056027753991962650) (lf 9597689991)) (node (lf 92919941079177) (lf 6641584550441164013584) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286921) (lf 9371846809433940754486) (lf 5973286921) (lf 5973286921)) (node (lf 133056343867586) (lf 1157562559697469558) (lf 133056343867586) (lf 133056343867586))) (node (node (lf 112711552966797) (lf 3375433) (lf 9224317903835385970762) (lf 112711552966797)) (node (lf 3288670225) (lf 7379517368183718068248) (lf 3288670225) (lf 3288670225)) (node (lf 114363102478478) (lf 9150666042126304673878) (lf 114363102478478) (lf 114363102478478)) (node (lf 1648386740367212622) (lf 9224317867551502254088) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 14429905055) (lf 3277175) (lf 14429905055) (lf 14429905055)) (node (lf 12416639129) (lf 9371909845535072895004) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 1157562552583929868) (lf 135804653068499) (lf 135804653068499)) (node (lf 9372063017957968363734) (lf 9003056020057410568204) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1318945) (lf 981880382318559267) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 8855274917277769089064) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1157559254988521498) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186634616894) (lf 747687700647411732) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110511187370119) (lf 3260711) (lf 9002893903664964468772) (lf 110511187370119)) (node (lf 8560118009301034123400) (lf 8043681215233716191248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1663051) (lf 8043735281518988918842) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8559928836122088685576) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593097067841052682) (lf 3277139) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12483739828) (lf 6715326497336932417564) (lf 12483739828) (lf 12483739828)) (node (lf 14027448465) (lf 10805583892) (lf 14027448465) (lf 14027448465)) (node (lf 2023667) (lf 693631310173995020) (lf 2023667) (lf 2023667))) (node (node (lf 17044376608779) (lf 3391869) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564859) (lf 6862999530218191224862) (lf 1564859) (lf 1564859)) (node (lf 14564384969) (lf 1157540562485264398) (lf 14564384969) (lf 14564384969)) (node (lf 136905641238745) (lf 6125012664882062114830) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1315079681179164706) (lf 963883583041880142) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548465) (lf 9150566937645734903848) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1157552658589745188) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 1044942872669356052) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454317793767399558) (lf 3440943) (lf 9224471005331995918372) (lf 7379454317793767399558)) (node (lf 1450157) (lf 6198808653873847435288) (lf 1450157) (lf 1450157)) (node (lf 113263389532354) (lf 8855401035659521736776) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150666052579048063176) (lf 7231817306008113594376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3539297) (lf 1187857) (lf 1187857)) (node (lf 65425170161703) (lf 9371702679952213475356) (lf 65425170161703) (lf 65425170161703)) (node (lf 1089990970954113218) (lf 909801896485855240) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641205973) (lf 9076491715581447454732) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120409073901723) (lf 954842291477176336) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107741) (lf 7600959365160463040542) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195803) (lf 141300398063636) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243630651) (lf 7231871352502177021966) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 9150404811357684154414) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761945) (lf 1125991177113255974) (lf 761945) (lf 761945)) (node (lf 3178761) (lf 1126034055449444372) (lf 3178761) (lf 3178761)))) (node (node (node (lf 42333143965709) (lf 3473729) (lf 9076897053841562697766) (lf 42333143965709)) (node (lf 11142112670088899641358) (lf 7526983234382605828120) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912724033677) (lf 9150548944137946316878) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980222125) (lf 8560036922513145774088) (lf 16980222125) (lf 16980222125))) (node (node (lf 6493974569610265067656) (lf 3342703) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819292327) (lf 7527109337371195686940) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 738678858970333196) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537923153974) (lf 9224119711366920847372) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 990879889489084556) (lf 1116978477548199964) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341879) (lf 9372080983420424912926) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 738675009941438490) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9076707889463073259534) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 6198808649475800924176) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9371909855430677545006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2105565) (lf 1157560357721391178) (lf 2105565) (lf 2105565)) (node (lf 3178773) (lf 9224119719063502241818) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1106053) (lf 3408153) (lf 9076680874462378754074) (lf 1106053)) (node (lf 26940786663433) (lf 7600761199080276983824) (lf 26940786663433) (lf 26940786663433)) (node (lf 179226167328840) (lf 7822239241346715402292) (lf 179226167328840) (lf 179226167328840)) (node (lf 2105553) (lf 1098993765584617505) (lf 2105553) (lf 2105553))) (node (node (lf 9887797121270329483274) (lf 3195205) (lf 9002920942854914785348) (lf 9887797121270329483274)) (node (lf 11745419407) (lf 9297870665461944008728) (lf 11745419407) (lf 11745419407)) (node (lf 1695823) (lf 9298140911126400680014) (lf 1695823) (lf 1695823)) (node (lf 138553767592108) (lf 9002893888271801679880) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655849) (lf 9150422815860589019164) (lf 3825655849) (lf 3825655849)) (node (lf 1098997070630109380) (lf 1157532865769537548) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775538359) (lf 9076680866765797359628) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 34636696870927) (lf 954849988058570782) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325103) (lf 8855220874082240544808) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 1157532866709061658) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 9076897040647423164430) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1368199) (lf 3440927) (lf 9224480007033692536858) (lf 1368199)) (node (lf 97318121808009) (lf 7379481334988652527632) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455598217) (lf 9372026953419035902006) (lf 114912455598217) (lf 114912455598217)) (node (lf 2007269) (lf 7231754255613330292744) (lf 2007269) (lf 2007269))) (node (node (lf 918828892453707908) (lf 3195211) (lf 9003056058540317540434) (lf 918828892453707908)) (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 5436465225) (lf 9150666044325327929434) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 9224479997138087886856) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117659959230598) (lf 3449251) (lf 117659959230598) (lf 117659959230598)) (node (lf 12416524441) (lf 9372026939125384740892) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 738668406630522894) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 9224479999337111142412) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319071) (lf 954870335600754742) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 8855337967672552390696) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 1125988427864424474) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708849987774) (lf 1098968476816801812) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 92919001325701) (lf 3457321) (lf 9002920925262728740900) (lf 92919001325701)) (node (lf 1425580) (lf 7822347307946563190800) (lf 1425580) (lf 1425580)) (node (lf 50032947060747) (lf 8855419042361449857082) (lf 50032947060747) (lf 50032947060747)) (node (lf 1621357445551554600) (lf 738665108095533064) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938927759) (lf 3539285) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 7822131141761518780444) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 725156514947497992) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 945832893064839180) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 32437673615371) (lf 3539325) (lf 32437673615371) (lf 32437673615371)) (node (lf 16845856923) (lf 8043600158137004769310) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1107974028549603342) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 9002704740385986658318) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517145063557) (lf 1117009263874179107) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105529) (lf 9372062974519473537064) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1125990077601628196) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 1044946171204288532) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812062219) (lf 3408183) (lf 9076680881059448520742) (lf 1812062219)) (node (lf 1548461) (lf 7600761203478323494936) (lf 1548461) (lf 1548461)) (node (lf 100344237589254090412032012) (lf 9298239987019668127816) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052578913616040) (lf 9076491713382424199176) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515703) (lf 9297933718055750565916) (lf 1515703) (lf 1515703)) (node (lf 64327135158341) (lf 1157552656710696968) (lf 64327135158341) (lf 64327135158341)) (node (lf 9298276040563618513076) (lf 7748371178268217606156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119859250970779) (lf 878288798956634136) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685058221) (lf 8043708244528061857822) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 115459526115348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 13946297033705294348346) (lf 9076545759876487626766) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1324087980348203042) (lf 6641512492847125954576) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 125907840344261) (lf 8855337970971087274030) (lf 125907840344261) (lf 125907840344261)) (node (lf 729121) (lf 945863684692525124) (lf 729121) (lf 729121)) (node (lf 3195149) (lf 7748371185964799000602) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 9463472261) (lf 3522841) (lf 9002920919765170602010) (lf 9463472261)) (node (lf 57727112224777) (lf 6862900443329807499280) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 7822347327737772490804) (lf 1646665) (lf 1646665)) (node (lf 23757406242) (lf 1157559260223012968) (lf 23757406242) (lf 23757406242))) (node (node (lf 112709673787525) (lf 3342661) (lf 9224317900536851087428) (lf 112709673787525)) (node (lf 3288719405) (lf 8043537104443686584344) (lf 3288719405) (lf 3288719405)) (node (lf 778319) (lf 9372062995410194464846) (lf 778319) (lf 778319)) (node (lf 8523751503) (lf 8560199052099731406856) (lf 8523751503) (lf 8523751503))) (node (node (lf 1243039680132481045) (lf 3195253) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825639449) (lf 8043681221830785957916) (lf 3825639449) (lf 3825639449)) (node (lf 5973401683) (lf 1157552656979132428) (lf 5973401683) (lf 5973401683)) (node (lf 136905775440055) (lf 9002920912068589207564) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613844549658) (lf 1144001175226703902) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819292319) (lf 7379508369780556333096) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 1157536165243994138) (lf 6241869901) (lf 6241869901)) (node (lf 16980549853) (lf 882790193923571732) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 40134926016521) (lf 3227941) (lf 8560036937906308562980) (lf 40134926016521)) (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 8855337977568157040698) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 9224002615577585745928) (lf 16443547813) (lf 16443547813))) (node (node (lf 25839664226315) (lf 3391821) (lf 9224480056511715786868) (lf 25839664226315)) (node (lf 16174686381) (lf 7822338305145354944536) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 9372081016405773746266) (lf 5436448785) (lf 5436448785)) (node (lf 1153054011328954544) (lf 6124958620587021942796) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 10330573028833030774792) (lf 3187075) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 67624193450011) (lf 8043537107742221467678) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385289) (lf 747675612126429198) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 909805195020632078) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 303139) (lf 981886979388424227) (lf 303139) (lf 303139)) (node (lf 96718788214909369626001440) (lf 8855364989270316662824) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 747687706754334756) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 909818389160312852) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 9002956954059747770404) (lf 110511187435657)) (node (lf 33538124849165) (lf 9150512881256066826256) (lf 33538124849165) (lf 33538124849165)) (node (lf 12175328519692063703115) (lf 9150666026733141884986) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835915977) (lf 945830694041583624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697607) (lf 3318163) (lf 113811198697607) (lf 113811198697607)) (node (lf 12416622757) (lf 9150296715071022415900) (lf 12416622757) (lf 12416622757)) (node (lf 185823237144659) (lf 88519813005320) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675407239156768852) (lf 1125976880844013580) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10404224882845128286218) (lf 107212852977692) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 7822257243650597011486) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 88521021014036) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979499) (lf 7231862345302922264590) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125906229502117) (lf 981902379597906006) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 9372026947921477763116) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 1157536166049300518) (lf 17114587351) (lf 17114587351)) (node (lf 3326211) (lf 1044950569250865172) (lf 3326211) (lf 3326211)))) (node (node (node (lf 15944059559947) (lf 3391803) (lf 9002920926362240368678) (lf 15944059559947)) (node (lf 103915460010125) (lf 9371648634557661675544) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432139) (lf 8043735291414593568844) (lf 14027432139) (lf 14027432139)) (node (lf 16980517093) (lf 7453223270889304653832) (lf 16980517093) (lf 16980517093))) (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 6862999529118679597084) (lf 16577405111) (lf 16577405111)) (node (lf 64327135043605) (lf 1157560353292206088) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 9224110704167666089996) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537051025421) (lf 783712100156727324) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091053) (lf 8043735266125826129950) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439131) (lf 134148203487252) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067032763) (lf 8560172033800502018062) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 127004935774343) (lf 7822104113566684741648) (lf 127004935774343) (lf 127004935774343)) (node (lf 125907571875973) (lf 8043708253324154880046) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827037) (lf 1157559257807093828) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 9224110711864247484442) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 13221601413) (lf 3293467) (lf 9002956948562189631514) (lf 13221601413)) (node (lf 89464347826477860678565896) (lf 7822131135164449013776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4899512329) (lf 8043618185729653817398) (lf 4899512329) (lf 4899512329)) (node (lf 1990887) (lf 1126034055449444385) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3260743) (lf 9224471022924181962820) (lf 95118293049477)) (node (lf 3288703017) (lf 7379481339386699038744) (lf 3288703017) (lf 3288703017)) (node (lf 122609439694991) (lf 9150566962934502342742) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523702319) (lf 8560235080896750436360) (lf 8523702319) (lf 8523702319))) (node (node (lf 14429659271) (lf 3162487) (lf 14429659271) (lf 14429659271)) (node (lf 8120639513) (lf 8043708243428550230044) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 1107974028415385612) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310323383) (lf 9002956940865608237068) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122606218076303) (lf 981879282806915107) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1044919784603189274) (lf 8389369941) (lf 8389369941)) (node (lf 8523833439) (lf 1098962979258581012) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 84122371432583) (lf 3162407) (lf 7453367401470543560740) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 7527172381168909221904) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1044953874296242312) (lf 8043708259921224646714) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16577781927) (lf 6124958618387998687240) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863553039) (lf 3162451) (lf 43433863553039) (lf 43433863553039)) (node (lf 16308953269) (lf 6346391615862070296604) (lf 16308953269) (lf 16308953269)) (node (lf 14027448525) (lf 9372081032898448162936) (lf 14027448525) (lf 14027448525)) (node (lf 2007283) (lf 8559928838321111941132) (lf 2007283) (lf 2007283))) (node (node (lf 119309428007049) (lf 3277179) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548475) (lf 7379481342685233922078) (lf 1548475) (lf 1548475)) (node (lf 5973286937) (lf 909815644944941070) (lf 5973286937) (lf 5973286937)) (node (lf 136905775554793) (lf 1107963581577723918) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10773132750418941878306) (lf 954875284275494988) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564833) (lf 9150548923247225389096) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 945846087204503585) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 1125991174495322132) (lf 2105593) (lf 2105593)))) (node (node (node (lf 7379382255801213173892) (lf 3522861) (lf 9076843009546522525732) (lf 7379382255801213173892)) (node (lf 11068316686594672459788) (lf 9372026932528314974224) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175328519692063694858) (lf 9150512912042392404040) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803241) (lf 1125974681820758024) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837190414786694) (lf 3473761) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16443154597) (lf 6862945485923151052828) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 747686057956655112) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664576181) (lf 7748326142271943819276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 102815008792731) (lf 878288798419763216) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107765) (lf 9150422816960100646942) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 141298384551956) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732002875) (lf 9002749776382260445198) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1026915284316102788) (lf 1144034160575987747) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1613893) (lf 7822230230848925761582) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 1157559255793827878) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 1108013059601661972) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932939) (lf 3375425) (lf 9224317884044176670758) (lf 42333143932939)) (node (lf 1433647) (lf 6641539518842936737816) (lf 1433647) (lf 1433647)) (node (lf 14832738507) (lf 9372081008709192351820) (lf 14832738507) (lf 14832738507)) (node (lf 16980418765) (lf 9224110701968642834440) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697059465) (lf 3260783) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499303) (lf 8043600157037493141532) (lf 1499303) (lf 1499303)) (node (lf 134704738771155) (lf 88520081440780) (lf 134704738771155) (lf 134704738771155)) (node (lf 66528440148023) (lf 8560036924712169029644) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 981870486713819164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341883) (lf 9298140884738121613342) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 141303753916436) (lf 122610245066907) (lf 122610245066907)) (node (lf 1144052860663316666) (lf 7748542316153569624078) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1035923583082487942) (lf 9297843639466133225488) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 9371873826633658515502) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826977) (lf 945866983227408458) (lf 1826977) (lf 1826977)) (node (lf 3457297) (lf 8560036932408750424090) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1122439) (lf 3473693) (lf 9076843004048964386842) (lf 1122439)) (node (lf 128104447402149) (lf 6862945479326081286160) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047028745) (lf 7896134305132256542774) (lf 7047028745) (lf 7047028745)) (node (lf 1908965) (lf 630578715964833800) (lf 1908965) (lf 1908965))) (node (node (lf 774704907479523460) (lf 3424585) (lf 9003056054142271029322) (lf 774704907479523460)) (node (lf 7583703081) (lf 9371765728147973521432) (lf 7583703081) (lf 7583703081)) (node (lf 999913480378728590) (lf 9372026971011221946454) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1648386740367212590) (lf 9003056017858387312648) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 14429905031) (lf 3309943) (lf 14429905031) (lf 14429905031)) (node (lf 16711622839) (lf 8855419025868775440412) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 88520215658510) (lf 14967038163) (lf 14967038163)) (node (lf 9372063017957968363702) (lf 9076842996352382992396) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270367) (lf 1080959575597105187) (lf 270367) (lf 270367)) (node (lf 516129) (lf 9150422822457658785832) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 1107970178647597082) (lf 8389369885) (lf 8389369885)) (node (lf 1153061709118619870) (lf 882795691481792532) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 110512261111943) (lf 3309863) (lf 9076680879959936892964) (lf 110512261111943)) (node (lf 8560118009301034107016) (lf 9150485859658302554128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 50033081294923) (lf 8043744288718243676218) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642281) (lf 9002650693891923230728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593105863934074890) (lf 3293523) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 133053390700724) (lf 6862900449926877265948) (lf 133053390700724) (lf 133053390700724)) (node (lf 14027432137) (lf 88521021857818) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 738667307118788620) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845889723) (lf 7379508364282998194206) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 1044923633766301710) (lf 16711885015) (lf 16711885015)) (node (lf 136905641238713) (lf 7231817309306648477710) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1315079681447600162) (lf 981897974504865827) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548449) (lf 9371927866530652176424) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1098968479837356068) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 1098986069003108372) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454317793767399556) (lf 3457327) (lf 9224480012531250675748) (lf 7379454317793767399556)) (node (lf 12684992677) (lf 6346382606463792283672) (lf 12684992677) (lf 12684992677)) (node (lf 119860459299010) (lf 9150548940839411433544) (lf 119860459299010) (lf 119860459299010)) (node (lf 9150666052579048063144) (lf 7453178234893030866952) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 1396149973103861798) (lf 6641602571436743295004) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 1744981) (lf 909815644542287880) (lf 1744981) (lf 1744981)) (node (lf 136905641074869) (lf 9224065668171392303116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102265185861787) (lf 981863889644052496) (lf 102265185861787) (lf 102265185861787)) (node (lf 12685107381) (lf 8043681222930297585694) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 111055640731668) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243499579) (lf 7453232281387094294542) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 30239724216359) (lf 5756068777307456864272) (lf 30239724216359) (lf 30239724216359)) (node (lf 178125984563269) (lf 9371765740242601426990) (lf 178125984563269) (lf 178125984563269)) (node (lf 761937) (lf 1157562554328760358) (lf 761937) (lf 761937)) (node (lf 3211529) (lf 1126035154961088532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 42334217707533) (lf 3506497) (lf 9224471006431507546150) (lf 42334217707533)) (node (lf 11879702695) (lf 7600770210677578252312) (lf 11879702695) (lf 11879702695)) (node (lf 14832738501) (lf 9298122896727891165262) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095116) (lf 9224119709167897591816) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 7674638256168252850316) (lf 3375473) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 135802505322663) (lf 7600896313666168111132) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1157515273583230988) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684412239320891446) (lf 7453367388276404027404) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 990895282853224602) (lf 1144000075715076124) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228243487) (lf 7379481348182792060968) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 1157515274522755098) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084829) (lf 9224281842053018107918) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 26940786663461) (lf 6346382602065745772560) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 9150666020136072118318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810593) (lf 1126010968322555978) (lf 1810593) (lf 1810593)) (node (lf 3277077) (lf 7453367395972985421850) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1597573) (lf 3424537) (lf 9224254827052323602458) (lf 1597573)) (node (lf 31338833174537) (lf 8043483056850111528976) (lf 31338833174537) (lf 31338833174537)) (node (lf 21878128712) (lf 9371765743541136310324) (lf 21878128712) (lf 21878128712)) (node (lf 1712289) (lf 1157559258746617938) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121271134789642) (lf 3227973) (lf 9076707919149887209540) (lf 9887797121271134789642)) (node (lf 12819226767) (lf 9371657641756916432920) (lf 12819226767) (lf 12819226767)) (node (lf 647243) (lf 9371927887421373104206) (lf 647243) (lf 647243)) (node (lf 8523751531) (lf 9076680864566774104072) (lf 8523751531) (lf 8523751531))) (node (node (lf 46732801155093) (lf 3506545) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655833) (lf 9297996768450533867548) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 945844441829752844) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204444672231) (lf 9224254819355742208012) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 52228882915343) (lf 954870333990141982) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 9150368779262130241576) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 909811792090505242) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025499227422780) (lf 9224470993237368012814) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1122313) (lf 3490079) (lf 7231871364596804927524) (lf 1122313)) (node (lf 128104984289445) (lf 7600842263873569800208) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 9372062982216054931510) (lf 128107668906181) (lf 128107668906181)) (node (lf 1876165) (lf 7453115184498247565320) (lf 1876165) (lf 1876165))) (node (node (lf 7527046286980976582788) (lf 3244363) (lf 9224416987425234813010) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 8043681219631762702360) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 9298239996915272777818) (lf 5436465169) (lf 5436465169)) (node (lf 16175145169) (lf 639588114242846732) (lf 16175145169) (lf 16175145169))) (node (node (lf 117659959279750) (lf 3473785) (lf 117659959279750) (lf 117659959279750)) (node (lf 16711622825) (lf 9372080982320913285148) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 738678859104550926) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 693632409685622798) (lf 2039929) (lf 2039929))) (node (node (lf 1319069) (lf 981884780365135907) (lf 1319069) (lf 1319069)) (node (lf 466977) (lf 9371846801737359360040) (lf 466977) (lf 466977)) (node (lf 14832804045) (lf 1157562553523453978) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 1107975676205760532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110511187370117) (lf 3506473) (lf 9076707901557701165092) (lf 110511187370117)) (node (lf 1523884) (lf 7896134284241535614992) (lf 1523884) (lf 1523884)) (node (lf 58829040082955) (lf 9150566947541339553850) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621361843598065704) (lf 747672307484491784) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113810124972175) (lf 3424599) (lf 113810124972175) (lf 113810124972175)) (node (lf 64324987297813) (lf 7895918118056491204636) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948497) (lf 1157502079175065608) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 1044912086343385100) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50029859659787) (lf 3359103) (lf 50029859659787) (lf 50029859659787)) (node (lf 16845856923) (lf 7379535385880762466334) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 1157560353694859278) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 9076491716680959082510) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125906229469349) (lf 1135023662652096547) (lf 125906229469349) (lf 125906229469349)) (node (lf 1450145) (lf 9372080988917983051816) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1157562554194542628) (lf 17114587355) (lf 17114587355)) (node (lf 3285391) (lf 1098989367538040852) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033287691) (lf 3424567) (lf 9224254833649393369126) (lf 5033287691)) (node (lf 1417357) (lf 7895909108658213191704) (lf 1417357) (lf 1417357)) (node (lf 12249052440094493458444) (lf 9372026963314640552008) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1007723) (lf 9224065665972369047560) (lf 1007723) (lf 1007723))) (node (node (lf 44533509398537) (lf 3342691) (lf 44533509398537) (lf 44533509398537)) (node (lf 16577405111) (lf 6862972507520915324956) (lf 16577405111) (lf 16577405111)) (node (lf 46734814781461) (lf 1098966828892192776) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618382004) (lf 8560027917512914272268) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15944730714125) (lf 954846689523687448) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 8855364983772758523934) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 141301337702420) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946306040904549089338) (lf 9224119712466432475150) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 100617059377319) (lf 6862873421732043227152) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713432342661) (lf 9150485876150976970798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1056849) (lf 1157540566109143108) (lf 1056849) (lf 1056849)) (node (lf 3244301) (lf 8560027925209495666714) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 11074084997) (lf 3162395) (lf 9076707896060143026202) (lf 11074084997)) (node (lf 89462576903014139050622984) (lf 7379409277394614468624) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5436416069) (lf 9371900851529957670964) (lf 5436416069) (lf 5436416069)) (node (lf 1892581) (lf 1157560359734657128) (lf 1892581) (lf 1892581))) (node (node (lf 95118293082253) (lf 3162439) (lf 9003056050843736145988) (lf 95118293082253)) (node (lf 3288719401) (lf 6641602569237720039448) (lf 3288719401) (lf 3288719401)) (node (lf 647183) (lf 9372081009808703979598) (lf 647183) (lf 647183)) (node (lf 8523751471) (lf 9002920909869565952008) (lf 8523751471) (lf 8523751471))) (node (node (lf 1243039680132513813) (lf 3277173) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639541) (lf 9371846795140289593372) (lf 8120639541) (lf 8120639541)) (node (lf 6376054867) (lf 1098955282677243916) (lf 6376054867) (lf 6376054867)) (node (lf 136905775308983) (lf 9076707888363561631756) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86441664369572614550798350) (lf 954870334661230632) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 945844442769276954) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 909811792090447892) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926082057) (lf 3260709) (lf 9002758795676143108132) (lf 40134926082057)) (node (lf 128104984289417) (lf 9371765723749927010320) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044953874766045380) (lf 7822338323837052616762) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 15369543845) (lf 639585915219591176) (lf 15369543845) (lf 15369543845))) (node (node (lf 43431850270731) (lf 3457357) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 9372026936926361485336) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 9298276037806919712880) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 7231763265011608305676) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107194376) (lf 3195259) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1414164371881811994) (lf 6862963501421172195358) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8120901717) (lf 1157516373229092878) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 945833992576466958) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 319523) (lf 981891933633462330) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 9150512894450206359592) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1157516374705487908) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 945847186716147732) (lf 1056881) (lf 1056881)))) (node (node (node (lf 110512261177481) (lf 3440941) (lf 9076743930354720194596) (lf 110512261177481)) (node (lf 11068316686594672459788) (lf 9298086833846011674640) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175256455500821782538) (lf 9372080998813587701818) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608430249) (lf 1044909887320129544) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113811198828687) (lf 3375457) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443187381) (lf 9297870667660967264284) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 141296371138568) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675405039931916340) (lf 6051225687487578062860) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10404368998033204142090) (lf 119859854393379) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107771) (lf 7896044219945569435678) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 90170758299668) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 7453223274187839537166) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125905692565637) (lf 1080983764853276707) (lf 125905692565637) (lf 125905692565637)) (node (lf 1614019) (lf 9372080991117006307372) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 945847192018108454) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 1108000964973576212) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740152582155) (lf 3473723) (lf 9076707902657212792870) (lf 24740152582155)) (node (lf 12684992677) (lf 6198817661073102192664) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849541) (lf 9150539935839179931724) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517069) (lf 7748371176069194350600) (lf 16980517069) (lf 16980517069))) (node (node (lf 82209907429036952849055752) (lf 3342697) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 7379508363183486566428) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 1125988426656464904) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7231871351402665394188) (lf 2023543) (lf 2023543))) (node (node (lf 51129237069837) (lf 878304192388087836) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341815) (lf 8043744273325080887326) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 141303619682324) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578660539) (lf 9002893891570336563214) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 127005875364007) (lf 8043465042451602014224) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 8855364992568851546158) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827033) (lf 1157560357318737988) (lf 1827033) (lf 1827033)) (node (lf 3375377) (lf 7231871359099246788634) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 13221798021) (lf 3375389) (lf 9076743924857162055706) (lf 13221798021)) (node (lf 97318121824421) (lf 7895918111459421437968) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047094345) (lf 8855337975369133785142) (lf 7047094345) (lf 7047094345)) (node (lf 1892547) (lf 1157562559563251828) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3293511) (lf 9224480030123436720196) (lf 112710479093893)) (node (lf 3288702993) (lf 7600842268271616311320) (lf 3288702993) (lf 3288702993)) (node (lf 122059751022794) (lf 9298140915524447191126) (lf 122059751022794) (lf 122059751022794)) (node (lf 7181295663) (lf 9002956938666584981512) (lf 7181295663) (lf 7181295663))) (node (node (lf 14429905049) (lf 3211639) (lf 14429905049) (lf 14429905049)) (node (lf 12416639157) (lf 9371873816738053865500) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415315) (lf 1157560353560641548) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 9076743917160580661260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579343) (lf 927837185984806947) (lf 14966579343) (lf 14966579343)) (node (lf 516157) (lf 7379535391378320605224) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1157552657918656538) (lf 6241820701) (lf 6241820701)) (node (lf 8523833407) (lf 1107970178647539732) (lf 8523833407) (lf 8523833407)))) (node (node (node (lf 92918464454791) (lf 3211559) (lf 7748515306650433257508) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 7600959357463881646096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044953874766045320) (lf 9298086856935755857978) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 135255501365414) (lf 7231763262812585050120) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 43433863667727) (lf 3195219) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308986037) (lf 6420178592157042720796) (lf 16308986037) (lf 16308986037)) (node (lf 14027448521) (lf 88519813898248) (lf 14027448521) (lf 14027448521)) (node (lf 16846348531) (lf 9002650696090946486284) (lf 16846348531) (lf 16846348531))) (node (node (lf 972878685320454280) (lf 3309947) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107355) (lf 7600842271570151194654) (lf 12685107355) (lf 12685107355)) (node (lf 8120901657) (lf 1157536164438687758) (lf 8120901657) (lf 8120901657)) (node (lf 136905775554777) (lf 1125977980355641358) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10773132750418941878306) (lf 981896874993221667) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105535) (lf 9371909852132142661672) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 1157540563961659428) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 909834881834975252) (lf 2105585) (lf 2105585)))) (node (node (node (lf 7379454313395251101828) (lf 3359023) (lf 9224416962136467374116) (lf 7379454313395251101828)) (node (lf 11879686309) (lf 9372080975723843518480) (lf 11879686309) (lf 11879686309)) (node (lf 120410416455883) (lf 9371873840927309676616) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789159081) (lf 6051225685288554807304) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927837191354318991) (lf 3490145) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1098981675520925860) (lf 7379454319987958022172) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639938) (lf 882794046778015752) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104933028053) (lf 8559982881516640485388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194837147) (lf 783705503086960656) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094009373) (lf 9297996769550045495326) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 107756703195156) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727731871803) (lf 9076536752677232869390) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1026919682362613892) (lf 1144046255204073507) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 46734412161093) (lf 7600878309163263246382) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 1107976778603741222) (lf 778333) (lf 778333)) (node (lf 3514795) (lf 1126027458379579412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217674763) (lf 3408193) (lf 9003056034351061729318) (lf 42334217674763)) (node (lf 3288719399) (lf 6862900447727854010392) (lf 3288719399) (lf 3288719399)) (node (lf 13758980237) (lf 8043744299713359953998) (lf 13758980237) (lf 13758980237)) (node (lf 16980418733) (lf 7453232278088559411208) (lf 16980418733) (lf 16980418733))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577388711) (lf 9371765730346996776988) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 141296639574028) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826975031351) (lf 9002758782482003574796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 85837127663781805736230924) (lf 981891931620196380) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228309039) (lf 9371927861033094037534) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 137449758998548) (lf 138003407855819) (lf 138003407855819)) (node (lf 1135045111048782010) (lf 8560199055398266290190) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1035927981128999046) (lf 9371630615761105649680) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 8855401021365870575662) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810649) (lf 1157540566511796298) (lf 1810649) (lf 1810649)) (node (lf 3490065) (lf 9002758790178584969242) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 11208302727) (lf 3490077) (lf 9224416956638909235226) (lf 11208302727)) (node (lf 101716168335497) (lf 7822176171160722800656) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 9150512902146787754038) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 5682227753418909384712) (lf 16443580645) (lf 16443580645))) (node (node (lf 918820095555379332) (lf 3457353) (lf 9224416983027188301898) (lf 918820095555379332)) (node (lf 7583703057) (lf 7379535382582227583000) (lf 7583703057) (lf 7583703057)) (node (lf 122059751022734) (lf 9298276023513268551766) (lf 122059751022734) (lf 122059751022734)) (node (lf 1648379043382935598) (lf 9224416946743304585224) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 100066162573446) (lf 3342711) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416622761) (lf 9150566931048665137180) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 141296773791758) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968232630) (lf 9224416948942327840780) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270365) (lf 1144009971319816227) (lf 270365) (lf 270365)) (node (lf 499769) (lf 7600959370658021179432) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 1107974029354909722) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118619838) (lf 909817289648668692) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 84122371432581) (lf 3326247) (lf 9224254832549881741348) (lf 84122371432581)) (node (lf 12550791341) (lf 9298059812248247402512) (lf 12550791341) (lf 12550791341)) (node (lf 58829174317131) (lf 9150548933142830039098) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129453998121) (lf 9076437670186895654920) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593105864873598986) (lf 3342675) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16241836212) (lf 7379409283991684235292) (lf 16241836212) (lf 16241836212)) (node (lf 16174948557) (lf 134151224172660) (lf 16174948557) (lf 16174948557)) (node (lf 2056435) (lf 747674506507747340) (lf 2056435) (lf 2056435))) (node (node (lf 50029859676187) (lf 3441021) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 7822230222052832739358) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1157552657113350158) (lf 14564384921) (lf 14564384921)) (node (lf 136905641107641) (lf 7453178238191565750286) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99517413531813) (lf 981897981551394894) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 9150666016837537234984) (lf 2105533) (lf 2105533)) (node (lf 6376054815) (lf 1157559255659610148) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 1107993268392067092) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006739467) (lf 3506479) (lf 7453367402570055188518) (lf 1006739467)) (node (lf 11611185293) (lf 6641530511643681980440) (lf 11611185293) (lf 11611185293)) (node (lf 119860593516738) (lf 9298122893429356281928) (lf 119860593516738) (lf 119860593516738)) (node (lf 8855486620552901755048) (lf 7748326140072920563720) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854093) (lf 3195235) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544570728486) (lf 6862963500321660567580) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327403610195) (lf 909801900177178632) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104664461525) (lf 6125057699778824273932) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 119857371906203) (lf 1143993478645309456) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107373) (lf 7822338308443889827870) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 111061479538708) (lf 50033349713947) (lf 50033349713947)) (node (lf 67627146502203) (lf 7748380186566983991310) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10846928735012546469922) (lf 5829855753602429288464) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 178126521434181) (lf 7600896323561772761134) (lf 178126521434181) (lf 178126521434181)) (node (lf 761889) (lf 909834881834975265) (lf 761889) (lf 761889)) (node (lf 3293449) (lf 6125057707475405668378) (lf 3293449) (lf 3293449)))) (node (node (node (lf 42334217805837) (lf 3522881) (lf 9224480013630762303526) (lf 42334217805837)) (node (lf 11879702671) (lf 8043492068447412797464) (lf 11879702671) (lf 11879702671)) (node (lf 121509793800333) (lf 9371909873022863589454) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554573095084) (lf 7453367386077380771848) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 7674638256168252850312) (lf 3408241) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 7822257242551085383708) (lf 16577388711) (lf 16577388711)) (node (lf 9003002018649834406084) (lf 747686058225090572) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537855774774) (lf 7748515293456293724172) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8117414157133615939724) (lf 783713199668355102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 7600842277067709333544) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 747686059164614682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084797) (lf 9002956941965119864846) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31338833174565) (lf 6420169578360718196752) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 9372026949020989390894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 1157562556744679498) (lf 1777873) (lf 1777873)) (node (lf 3293461) (lf 7748515301152875118618) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p37708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efe0f18667106e20ec3df87c7125e246c3b386ff0a9e142c26d42778f621ed46138c1b0a661edc61284af0f6619f433f8d1318521e9c1e483b70d8e0d541878e0d0e66196c3198921124637543e887d3127624043c486a50b3a09dc14f8af717ba28bc04d8289018243d2703c7b11356381c32791c18d82186a703c7b113561edc3d9867d2382344c3da8c27185238343638e07180d47063da87b30c0a180435986e30c360f8c327842e9a271ec43da8c270f6e30943d986050c0218e431d8c1b1a26470431286b30cfa1b8c8e2c3e3085d470668987b10f6e30943da8c270c76306c31e8b950c7226ac1e283bf0d820afc703862905ad381e3db87b307920f1433f81bf047a012601e80489a271ec43db8c250f6a309c31d8c1b0f664704703867f0cfa471424083e30f661ec461487b5184e30843628d12a38b1ec43db8c250f6a309c31e8b95078a0efc8e291c3837e0b5a703d1c10f621ed461387b3185218042fd862709fe30843628e07238637b2406c7d9101947163d887b5184e1ecc6148c070d8e381c30085fb09fe37b461091c389ce35ba8e0c7b10f6e30943da8c270c76306c31c86050c0210bc3db87b30c4a19f43d88c250f6a309c31d8c1b07c646fe35a86e2809301240054d759aea1ca46b551bda2ae24828ddc3dd2373183444191b7925a23726cdc6290cfd344e3d883bf0bf60f2c0c08af71a2635bc0b38d9b0c0243d48d78a9d020a30842818341236b1b0416151af8c020f2c1e2801d026d43d63d889ab0bf60f2c1e283bf235e002c6b7818115ee43d416b91aca36717ec1e583bf030146c60c08af6a35f366c68987b10bf60efc1e5817f15ee059c6b751ad86820aea87ac7b10c020f2c1e290f5001e308409b810515390d1635f8345058546ae30882c2a353019c22850e78c5a22ee35a90e68f8b000c45d88f70f89469e1a2815ca34b18143008015001a10e23edc92d0fb5468e88381e4a34302240c05141907e4504204519f858e06f28cec7b70f6619f28cdc6550e91466615481bf22fd465e15481bf04652b968cb834f06962b928cbcadf06b22c1a8c7c4bd231d46562f9849ea3270edc2f9819882fb069c0be5191834e0d841c183cc94e702d40598a72a31f0f8c2185183879e12dc2e2918b2306182422b854107fd46366818d050799462e2cf85a107fd35466a88d4f0799462622b849894fb29f40588a96a30f21dc1d6518585821b0435a8502a30712dc24c5181a30202d40598b34a3032d6c0588be2a2ff08cc11e863303f145f61e783fc8e4706fc11e471f8e3e1854391517b8d760b028bcc619001545de3ec88daa2eb1f4c491484d927a21328b9c76d0b09235e0d385af013605fa460c93d11811f5e3eb88d70bd545c61ac916f8b32095423488531163236445849479292251a8b6d0510abe4122430c93d10c1204648c88109b6736cc6d883cca2d718841fe51698cb21d226e3ca850d8e2a0a67dccfd19f60f326e2cdc51b8e0f328b3c6b70c354596319861aa2c7187430d516186ca0aa41e6515f87c610e26aacd531aaa0f32898d131106d22e645388b8a2bb20e43f5c9190fd5456e1e8845e90d725244355159868609228abc93d103145561d68903120a21ea8a9c8b922a32464499514f84be02728a6c6b50d763c82656c6bb0c35313e88381e0973b237c3064b9b8ac244da3afc60507960f2404980fc8ea71ecc3d887530eaa1d6c3af8cac8eb31edc3da8b9d172e18ec5cd47538f661ec43ac8c4b0ea6313a3acc7590e9a312289fd13f080d452e4668896a2930b640935147a1de20d23e0c7c11021326e3db87b519351f3e3e7888ca28b1f3c41f5143907e102c8a0c7cf11311fa649887e8a27f225c466883ca27b1f14001513b8022002a89cc183024d308e3db87b50c7e19046114c9b8c7e190464d51378a2644d620584d122672244898c931116d229e48c88a6a24f1ecc3d891270d7e1dc2897c3e1225b220c3dd87b98f72000a895c5031841449e3d987b1224e184487f51298f9e20ca893d11f0bf617cc880858107a2449635f861aa247189c88e51218d7e43fa88fc7b30f62185487f511d8f6e1ecc882511b87a2005423983fea233436c45a510d8f6e1ecc88650d1800643440de47fb925a1fea88bc06102ce0542881c1af2205445600e800a917b233445e51138d96238e30684cf11c6444647b88baa21f08fc33f510d84c219fa885c7b70f66115c33e510985120922883c60d106e24c446f510588e219f2881c27903c944063d987b10d7a43fe1a18772a1fb080c0f150fb802a002a87cc1071add43de30787b70f6a181430084310cc943d630085fb002e1422879c167021d43c6471860ca1df24b441447e3925a1f8a3e0c9190f8143b6078801b01a9300637b8c00a1d71bdc874c6f51919439e3da87b305aa1b92872d0df08a9438e46688a88f87114c45387c321c31f0400150dfa17e229a86ed0c11149436e4968882a1b3011c09b50c7a18e20da86bc60d11ca1f263e587c900054356010800aa1a7000c868c829125a1ee2867c01b001543360d7860ca197102c864c891218f1efc3dec7bd00054316306840b2187237c860c931112142fe3e190bd91c2183285dc7b50f662f4c5f886c717e542e6643868f190142de48c88e0a16b24c441b50b380d2121c22a50b1835e0792857c6350e39) (ReplayFast.packedGroup 6 0x4561e583c50c0204dc8d787b10f6e276490641138f621edc43b87b319660d6c0cf87b519621e9c0898117022a2de413b830906f20eb43d887b71046067c07487b51962181430083cb07920f1409b92052422295402580fd241e198c0548d6b1a1a059c0c552118f6e1ec44ec829b17864836022800aa40b1edc3d8804d00a2295414d8bc281c721dc41188050f661ec43db8cb306b6067c07487b519621e9c30283cb07920c3c9028aaf241a17642948c9d0226045c5bc827706f20eb40c880a901fa295407187b70f620e6c06f819102262de2071c7b10f6e1ed4658920d0a66319c2948c9d0bb220149028aaf061e21dc41187b319660d6c0cf80e90f4e044c08b8b7904ee0de41d681910536038c5e18051198d483e025804d23c148363d887b50f6e32c418787b319661b1c3d389210e6620149028aaf0c020f2c1e281372406481e023804523c1480e8d79202a40b0c3c0cf8537020604aa8f7c1a10b3a040c8f24d759aea35ba8ebc7b50f6218d417b86bb0e3921164828844a1f306848f74c8b8f6a1ecc27c86b30dc51f561d6812d10f21f4e492880681d303a43d887b713b2002c00a8013240a2abc3d98cb30f6a32c430085fb078a0efc3e990e707920f1400680150faa08f430f91d68fab005400692050c0a18043ea4bff90f20eb23eac43123b11f4e28482d7192243e460840e981d2008430283cb0792007407f40e9803a1ec43db8a55240a2abc0748c670056008466587b70f6218142f9849f091e322a074c0210c0218142189207232a03a43d887b714aa1ed46589205155e14dc0d0806b0f6632cc3d38c8b03d22ffc05a829101d6123424387f51a6e1f5423988d5137216642f541e987920edc0f4828881d31ec43db8a55240a2abc0d0806b178600a414d801d241a1f4c3f980ef01d202a4903520d80521ec43da87b719620c5429b81a1100e04b2905c1a1025e03bc904c807124a1fca654c5631951481e3d887b70c0a0f241e580ff14aa18042f984a7096212b46458c67137212642398430a40b46bc90092038f6e1ec44ec800a90c7252443152018c020f2c1e2800d026d47fe49491fd91b2202a6f6c4131bde144c6f34ce999d210546f651e9890e37e28f2c35b02ed28be3638a2e99b347a466c841d1bd147863db87b123c218ec8f251e18f6e1ec48f08c668e470f241e28722a3f71edc3d9861d0cfd47e62f580eb23e623528fbc5eb23eb201c49288d2a3e71f543fa51f1929220828f7c12f238e05da8f6c931122d47ae31686e4a3d3105466c51e790660f7a8f2c6411785478e31681d6a3c318f45d351df8f661ec43da8cb50f6e32cc3028601087231ac31d802b19c9477606080c323b7300c3488c8ea3b31edc3da86630f6232c45578bc318ce19040178ce4a3af1edc3da86050c020f241e28233086218cc32d50f98d8e43e28eac0250015474e21483faa3a30f8441981baa39f1edc3da8633044619728e6c0410086198a3ecc7d90ff1472e35a861a8807100c6dfd0c30c1931ce3da87b30c0217ec37286e70d661402638c02101fd31468dc83e09817237430649b9a392302c16287b30f6e1a0c12587b113721ed46398c7518e218143008dbf0d8a472c8ce861d0c4e1eec31d842f18a11eee6dd87bb1bd1472e3d987b704c21a0a6dfcc0b0f661edc34187b113721ed46398c711b7e073433e4c0b8f661edc34187b113721ed46398c7518e2302c8e486c704c236fe3d987b70d06092c6df919d0c3a189c7068ded0c7618f41ee8833037147263db87b30c4a19f28e3c819127a20128dfc7d51205199636182d68cc719943078662a3630d041614cd999b2104c672512b8e661084493889f920a227a376c6250d6a1b92373c6ed0c221b9a87ac615057d381e009800a9bef0f241e282350476344e00790ce984f1f644244c25845a0752610d1af0015306e3da87b30c5646fa603c25f01412f761f18508972b0f7c4d5d0db111d14be30083cb078a04da13bc7b10f6a309c3d98c290c0217ec68982770c4e18743128e0d0d8a142461042778f621ed461387b70f6618042fd867d04ee26ac29785331842306c1f1850095ef158c6fb4a9d853e12cc3524a2f86aa1e224d5c2770f6e1ecc33e867f0f6217ec1e583bf135628bc57b809b030128be68987b10f6a309c3db8c250f6630a43d3860107960f142ce835b0f1226a449d83a506260c543e88b95153a23fc09b86a500a212bc60d49ab8f621ed461387b3185218042fd86c30d8a44aa4d4c35b0b3a1ccc3c487cb92421f1e49e893a84ef1edc3d9867d0cfe344c3d887b5184e309461487a70bf60f2c1df8277172a0c4c14e87c70f961ccc49089230fa21f4c49d89010d4a17742598789145e0d6c04991b08f971ec43da8c27135618041e583c50a6614dc60d8a9d026e46bc023800a8f8f1ecc3d887b5184e30a41e283bf0d861b1c603910d05ad1efe30283cb0792024c08047bb8f760f821ecc3d90f77223489481bc84ef1edc3d9867d08c219fc1258d130f6226a44d587b503f609dc35986e30dca186c26e84f9058a06fc161832b0f8e18cc31887bb07920f141df83b71b5e370c88087bf1b891eee0da882910621eec3e5883511160f840f18dca8f8f36ec6f487c7036920ce41887cf919a222a13bc7b11c0e1edc3d9867f078a0efc13b91c3180d1f1e41987cf07c1)) (q (ReplayFast.packedGroup 6 0x1fcc396806b16f600dc52b829f096603bc0148bc71786323c0f4889a978718148ca40378f6e1ed41e58605079203fc01c80370cc52dee396806b0f661ec43da8cb50d8612bc8d78ab1062a012c31c87a70a6e1ccc49189250fe6068407180a91042477452b4821853e12cc075472d8f661ec43da8cb50d8612bc8d78ab1062a012c31c87a70a6e1ccc49189250fe6068407183cb0c0217ec1e283bf03022c9c3968a57053e12cc4108b7b0152008c07580ed00f201ec0158029179e31d46358bc7232e463c3734b7b81c61ec43d984af0c0a17cc1e483b7004a127c14491da91371a44601412d834204b2410c01d095d1cb61e586050792040400d80fc895f1ecc3d8872d095e012c31c86c30f661ec43da8cb501c61edc3d3889b18d6198c299804500822ac452b83151041226e3d987b1009618e436187b5196a038c3d3804700862ac452b83150a6e20863998923124a1cae4808a9c895f181430084af086212bc39587b30f621cb64ed800a8e570fac60d44af8f661ed41e2804b0c4a1edc331865b0c2a18cc372919723f5012e3d987b10f6a32d44ed80e3079618042fd83c5077e012c0c084af0e5604dc558872d18d618ec672802b14ae0224005472d8f661ec41e584af077e17ec025818113b64694005472b895e0efc2fd83cb009606043d987b113b61442257c01d0f621ecc257404b8e560074025472b8f621ecc02584af8c0a1804257843718d512be3d887b3235e2ac425783d50f6a32d418a86c301c61e9c1e58605079230440158c7114ad12be3d987b10c0a180421c8cd918d5012e3d887b31786304c3da8cb513b6038c1e586050c020f241e2804b095e04dc21c8ab118d618ec672802f178e08f40e2800a895f012c3d887b30f6a32d407186050c0212bc31d842f18d512be3d987b10f6a32d42578537062a009c6258b268a23003400544af80961814300842f0f621ecc36187b5196a038c3d38c6b095e18ec2998511178e0a7418987331246249448086a48a231ec43d98ab113b64832025c7b10f662c9c0cf86c30f6a32d407187a707aa2b443968c6b095e18ec2998d6b1c062f340138c1108420e641d2830906260c5444d88a1113a30a45e38ab112922364492804b104224a43f98a57022e044439580ef19462dec0b3851103192f3607187b30f621ed465a863b13b60f2c302860107920f1409b8ce5156200ac52b90fb02011cb63d887b3164e181430084370f661ec43da8cb50e5a202e1898315178e0144558472d804e2b4436187b30f621ed465a80e30f4e1cb4558853718ce18f45e3804f14ae0a7c259880b0e5e31cc63a83e3192604145e68d6698e7067c03d87f581de1fd448288090259202e07184b3053e1ecc3d887b5196a14dc0cf89231252249446c87f3101603bc097807b020a31d41f18c9298cf1ecc3d887b5196a1cb45588537004e312e0cf86c30f4e1ccc49488d9101604b2396c02715a2067c31286c30f661ec43da8cb501c61e9c026805114ae2f1c14f84b30c7a380c5e68e0f0e5a1abc49186e3124a0f8c3f98c7500f603ba5e6c7b30f6218042f986ef0a26148c6514bc38f661ec459386250d861ed465a80e30f4e0f2c30083c5058a0c3c63986e707aa2f345588137004e2f0c608c4af0c7614cc8954bcd8c4a1ed43d982c518e61b9c3d88cb501c6040c6b5863b178731ac1f191c896f31abc30f8b258c62186a591c64f0c352c262ce91e514aa1e22568c62b19152abe0d083150a6e04ac8ff873294ab250c40fc8d9103d27667058de70cce46ea4dcc6af0c3524ee0c9828890ef189430d40e981d22c8c584814915a103a60748b59027e312a40cc3c9078a0efc1db8d0519f606b41ec47d1a2aa1a92074c143027a2dda071c7b70f6217ec1e583bf01d2038c0c08b248ccb220c1f0411389a61402071c7b30f621edc659835b0b3a1ed465887a7078a0efc07187d11276044c51787890cca3042294c0390015119631783fc8227044c00787b70f62276488a418b8a3e045617c871e8227038c3e887b10f6e14a4361811508ca1ec43db80e30fa2062c0898c90822b1edc3d8818b192218141e483cb01d2040452a88ad0f6632cc2ce86010bf6045428483d507c626e403d84ad08d114a63db87b101c61f4449d87b319660d6c2ce87a70f1104563d887b707960f143008137155e040c6088605079203a40808a5518ce476408a81bf00f22f32232cc670f621edc30283c9079603a40808a550c020f1409b8ccf00562aba0c5c7b10f6e24ec3d98cb306b616743da8cb10f4e1b143c441158f621edc30283c9079603a40808a550c020f14663802b026e2aba089c7b10f6e18141e483cb01d2040452a80e30fa222b440c87b319660d6c2ce819f0bf617cc08983d507c626e403d84ad02ea119409c91270876346c2c28ca8822718042fd90e70a11038e3d987b10f6e32cc1ad819f01d21ed465887a70c0a18042fd83cb0792201449080e31822044c5578537062a04b40958027020a04046488a55005200ac5e18c67031606c40df8bcd00f214a421c81150a1114a614b83d507c626e4256916e83171e9c1e483c5077e0b5c11e81158d8618e439941138f621ed43db8cb102260c4c08a8bc282271ec43db80e31822044c64e87b10f6e1e9c49087b5196214a430083cb078a0efc09b9203001e481c16b86c30e65) (q (ReplayFast.packedGroup 6 0x1a8261bcd1700c2435a616c6170a9e157422f8d3697b31edc3d88bd917d5307660e86f318f52e065e28b810d1e2ece3db8bb297cb185c00586150c1e1ed43d986010bf60f241e283bf057e07c40e28be498470bd40934c198c2e008c005861507920f1406a82f5057e07c40e2804122fd1d665e287b70f6a30643a88759189a19046164c198f6e1ed43d98c3697831edc3d981dd0d1e2f043a78bb897672ecc64d8c5a978b1ed43d880e323c22f1431f8c6897cf1d9c8a984d097cb45fc008850117171b8c16b4b818f6e1ed45c04b898c7a18fc5f34b838f661ec45c58b890e9e2e0a5c2cbfd170a19045f24bf98c2e18542bc84da97ef064c0934bb78f6a1ec40718ca10c7a2eda5c0cbf9170218f45fb4c178c2a0b0a3aad1cd020100de3aa875b006d2e463db87b51722308c60b863d18312e4e6e1800f19d92e463db87b517222e4c31d8b8e98eb004488a4c73a20e078a638c00f22292ebe30b800b079618041e2811f007e04da5d6cbad175e18ec5cf4bc58f6a1ec48f08bc497f71e4c3504a578f6a1ec452b4be38f6e1ed45f88bef0c762f8a5eccc7f0d1e31e252bca5717f61bcc3788bd897f71ec43da8a5704ee1bd45fd4c6b8042064c06c48f1926223c25dac63b1769319e7098e0915a237ba632cc970ea2326261cc617079617ec1df80210326002c61c80d291cf239c3064c4b801e002a61cd1a102b930de6578bc10c823192614c6170c0a180421784371843006c89d4c1b8eba1d5c01b4c1383260592608cc03190e1d446424c038f661ec461a8c390e9e30da600c41307b92f6e34c869101c52f3e0d78c4e966f1edc3d88b6b16ce1a3c59b4bcd8c1a430c2034bc797c6315c3478c5280bb460451b405b80ba001402d4bc3833e0414188812e8dbf00ac14b807924151b4e36986df0c352dee1b5880a964f0aac07e4ab18b8e1e9252bcbdb18022fe24edc2f105860e1c08f4435898e0ac407f4433886617fc21a4923896a462225ec4bd0b421822451c4c501f9226e37085a90f1d21263d983230db21d12405c1a703010306060800a900f049c091801d064204da3fcc35b0f0d1fde35b8b248f83004431091d28e57189c1fd452f8c4e0ffa257c53b0b9612dc30443eb804203420a6c19f06ae01e40bb40a780061f040a6404b862a14dc2f591f5025500de1df83c50bf618041e587b10f66276c01b83eb0a5e12bc5588509014e012c6498181164e042460982d7001e3082257c4af0097012c297801b07d600dc3d987b113b635bc005800f113512be1f580370f661ec41e586010bf60efc28480a7095d14be1f580370f661ec43da8cb50796181430085fb07920efc053810114ae068c2978ab1062a14dc3958925100e04ac28484af830212ba395c7b10f6618141e483cb014e040452b83eb23be18e407187a70e55029e3d887b30fee0fac0068013014d0fae3fc80370f661ec43da8cb50796181430085fb07920f141df8011002a005c0c0810105ae04dc5938a5718262ac40818d6f199e1b240158c9307d631aa3fcc7b30f621fde4ed800b0042012a3fad14103c50ff631383fc8e5b0a1412444af9926041459340a7806e1ecc3d883cb0c0217ec1e283bf05ae04dc44d850918262ac46b781071925013e6a18d3f0e52351a026c6292219012e02587b30f62276c005804f0f621ecc30283c90796013407f8a570c0217ec1e283bf026e06045588b270e5a005c4058cf7199e037468f409788e6027a027c7b30f62025c593806b0c0a0f241e5804d01fe295c3da8cb501c618041e28137156212bc39683d50fea31ac3fb8029178e029c02747f7809a1fdc66547f58a6e12cc14f81a30c7600ac07784210ff22204451472d8f621ecc1e583c50c0204dc55880370c0a17ec218850918d6324c0158105199d12be01b87b30f6218143008015002610c444d8ce918d5025e02587b30f62276c0058097012a1cb45e7404f8fee347a026c7b30f621ed465a80e3004e013431d863d18d62f1c5e18051009e2ac452b81a1062a14dc25984af0fe9029e01b87b30f620f141df8b27020a040c6498c1307c60b5c0df80a6895f1ec43d980e30f6a32d4026863d178e212410d84ae909301ac07187b10f661ed465a804d0c7631ac31e8bc700a22ac431c83c9078a08d440580370f661ec43da8cb523ae35d2405c0370f661ec41e585fb078a0efc0c082d7164e040c609404d8f661ec43da8cb51246202c4918bc316f610a402687b10f66009c6018909110221244818905124e1ed465a87a7179a2f1c028822d156214dc44d87329807038c3d386a4979b084c0ed84ae8e5b1ecc3db824b0d0512ae082859721f1013601380370f661ec43da8cb501c60f2c30286010bf60f242f085dd096612ac52b8c7501fa013c0268093012201ac5e38ab1179e2c9c189835721f204143964bc381c61ecc3d8829d053e2f1c0278a569247248c5bdcd3f0fef1ecc3d886050be6123c3fb49238f6a1edc3318223095f18142f983c9076e12ba44dc0370f661ec43da8cb50c0217ec1e283bf05ae142460986c919251fde24f8c8e8e5b142464944af893e0a243d987b1191e226c071404b97861ec43d9804b191d07a646c87f680971ecc3d880e307920edc3488c03004a0a2201bc7b30f621ed465a80e30f4e1b0c0258639095e46bc55881a1062a14dc3998923124a) (ReplayFast.packedGroup 6 0x185c5f28023001609141258633185218d430a83c5077e136422e84dd07e2118446b809905ea0afc0f8804d058a46640fd80270f76310c5878b93188237ba621c3c9078a0efc1db8dc5188237ca587c7930cce2c3a3ddc04d022a18cc3dd81ad1b752c3e62181ad161e35f2621cc4310522c3e3d883c9078a0efc1db8db319fa35442098167161d20a60de860d236e20a2621cd8523a235f2620c1ad23a12f9608a86150bf617cc5f28583068230b612481ef05852f9608a86350c0217cc29187b10c0a2f946a5849f1a8e34ec61687930a2632625f2c115050a008c17a8be495ef30f457b8d90987b15842ae8d8c977b1ed43d880e3195618f45de4bfd8f6a1ec43c986f5195506d63db87b301c6329c3a88c44822b18543d987b121fe2ff40da811506820be460b4bc18a9e134208acbfd022a06d428f8c3c9707005c0ea47bb8c1e1edc3d9867d08c2092c307804d223a1eea08ac5f30bf6160c0da87b50f622e0c6ee8da71782142c08a4bc1835e185c64b8dff22b6117424290cb00c211dc68d4b838c6230a430b8df70c1e1edc3d98c3d0a161c6460b80210016443c30b82451882456c22e8099090a1ed45e08bb917062e245c24bc19ba6365c6218d0c97732f145c8868f17822ee46e885611b01310e0d780612195310630787b70f660f2c30285fb0be60f2424b80d50116040400884830cf930f63da87b1022930e68a190b0978f1edc3d88bc6986f1ecc3d88c7d18fe1d3c63b4bf98f661ec46308c590e9e317a5c5d13f21612c6e3d987b1187a306c621874f18812c5e626840a91bb246447947558abe31da0dac60f0c6e06d41a08c391826442c58d41b58be617ec0da85830c6e1804291860f0f6e1ecc41f8755162e276446e867e8eab1d5431b860f0f6e1ecc8878b1b8c2e185430787b70f6a1ecc30285fb078a0efc12382c10042002c65981cb0cfa120c1f88b8a8eab06d412483410c6e17cc2fd8583048a1804291883f0eaa2c5c4ec88dd8c2e17cc2fd858308ba11848ad84850496183c026911d11b927663d88c8a91bb1edc3da81af0cce2c6c5cd8db713b21034306866311ba07ec496882903712c6e6c8851321892c5e6d18667004237640d78cb3186d1d5631b85f30c0a125c01086170f6e1ed41e586050792002c659875501a9222e3db87b11bf63824243855d18c920fe2f985fb0b06185430787b50f66386c70585130f7e456c242840b112224c445b84cd09ba1b8c70b84e5223a37ca3dfc7bf090e37fa40ccdd91bf6345c70481af0cd6157403190e48f7f386c7058da71bfe157c89b41b58c1e1edc3d987bf221e06d21ecc3cb0c020f1462d41b58f7e09d430b8615036a136c31b84d709ba132430787b70f6618142fd83c5077e091c16182c104960b641628021001632cc0e58b7b05ae19f43618ad108c2120c5fc84570f620f241e283bf076e32d440c90b11bb234046c08d551b5e372c3c98167035a0f6458b84011635206641e883f119a21cc3ff888b11f6247c3338c670f261a8437f840107b620646ad90f31b0932d66ee8df3035e0f840f28c51a16a22123dfc6170c2a06d426d863704920d0401086170c1e002c3df919c8ccb1e4c3b340db81b6034a0dac0210c6e142c30787b70f6606d43328341196a199c88786170016185430787b70f6619f402684610f7e36bc26c81ad09ba0fc46288dca996b0d040108cb30c1e1edc3d9910f0c2e002c30a860f0f6e1ecc30285fb0cfa1efc26c83f10906456c242840b1963224449888df195d319e1f08c66995f199c86647bf8bf617cc2c28457195d199601086170016142c30a860f0f6e1ecc123824905860b04125827505b2046c16281cb0cfa19946ec8daf0f2606b437f891b11ee20bc0de46658f6e1ed40d781e5107a233444b840b0812121420680d30cc601043df41b5804218dc30b800b0a16185430787b70f6637740d781b50682369c65884d9221e1992659c61700160f241e290fb001a004c11990f68ccb137430b80210016142c30285f31966121424b840b08ba223c23083f1125a19946f94cb38c2e0084005850b195e37fc64bc487192d32c630787b70f6617ec2f985851962443c657ccaf048932c6307910a995f185c3db87b508b603548e687be836b06bc30a87b70f6a0f241e283bf076e091c12482c30582092c13a82d9058a072c0f28dc5107a20dc4668931112e20ac20481b5081a07ec3314ca99b2e37e4652c66b00d232762b18454992f01a48654bfd8c0a17cc1e483b71a9634bc64b86310512127c69f82490682348c64e854f17fa0cac33386311a7e06bc3db87b50f621c7c16c860d11be23844988919112220dc49981e503c61d9c5ed868f080e328e3208c88993b185c3db87b108be34dc243856318cb42e45f64bfd8a1609241958667035e1edc3da854f0c1a237c47089311232224441b8933081610243b38bdb0d1a2ff432081e0987b1ecc3d88c651879325e6a58d471a5e06bc30b87b10c0a17cc1e483b70512127c12486670f260cac64b845f1a6e121c64383410ac6348a64bc54f19271d9c85f893298c748048d94bb98f6e1ed46318ca50c822ee25c2c7b70f6a2e12648c1af2345323e026823497ef00845fb4c8b9ba236043c985130ac2326262dcc5b18d3011409b4c5b8f6e1ed41e58601078a43643314c4d9126199c3c9891911e6)))) (q (q (ReplayFast.packedGroup 6 0xefc30886230c3e0b5c16048298c0a180488e842e8fdb432420347a7919a1fb23afc1ad105119763028601222a10dc1fc41c787920f140e382348c9f181430083e9085d14ce35d83e585f21c721ecc03d0f6e1ed430e865c83df08ec0e4911483db1ecc3d891208317181430083e5085d013e08f8c69001500f630a83c50316185c01e81ed001607ac15f81c5079218cc11e80450586013c05483cb0682464c08f403d809e123c1ec804f01520edc1e48289048a17cc302849f031607ec3db87b117ea2fbc4cb81ef007a18c46ec8687189d00f602780a9076e0f24144818b0c2e183c1e28235047622ec0df81c12176002c706803d17c507be1ec911f009e02a41db83c905121bbc0f786390c6d0f665ed83cb009e02a41db83c9051209241a09193048a17cc302849f0316185c3db87b5078a0f642998631046a08ec12f81c101fa002c526803d0c9e09e46e9464f8c9e02c451b863b1495193e5b3863b16b514ce13c8dd887b30f2c02780a9076e0f2414482490682464c122911f0be6181424f883f0316185c3da87b30f621e9c2fd83bf0dde18dc31c864f07b2161422d875f11ae2abc1598a4d14a21bc452384d3022e2cdc0588a3713d6293c5028a2b148a14cc18686cb135129465b580b114a129365b480b114992abe02780a9076e0f2414482450c2e09241a083cb2326062c30a83c5057e465c00e9115008a047a1ecc637009e02a41db83c905120924122883f0316185c30a860f0f6a1ecc30085fb078a136c26c83d905660474372800b038208cc008850887b30f2c02780a9076e0f2414482490682464c122818b0c2e18541e282bf232e007488a83d9023d09de3da87b1155e43a413b4aaf8de21bdc60f41ef8be6181402780a9093e1ed45f8883f0c2a183c3d987a717ae30f45b181ef17d60acc08b86e5161e42ec5e98a9709a62abc0838be883df1ecc3d88bf517e62f7c5b18751187237720c5c18b0be6181402780a9093e18d43198bcd03de30a470741efa23e062c2f98605009e02a424f8633185a123c70886670f262ebc13a81ef0d4209dc47c914b17452ebe027848f0be61814054849f0f620f2c1248bf50682464c5b580b114a2009417a8bae985b062c5e6804f015217cc302849f1853123c0f24bcd8c66185c3028601085e10dc5d6c01f2275062e02780a907920edc144818a97471ed43d890eb08152dfe39486fc83cb1edc5d181e50c8218f462941e58f6e1ed4644863f18a9062e0f2804f015218142f98bad03163764318849f091e2dfc6e9418b907e440402781af03ca1edc3da818b0c62198c70d840d091e199c5e6418b907e1ed43d8818b0c6d2eb60f2804f0c0a18046198dd90c622eb421784370022185c88a41e59852013c05487b10c0a17cc0f2849f091e2fd43c9911f1bb92f762bc845e83cb20fc880804f035e30a412480a90c2e185430787b70f6a1ecc30285fb0be60d046168663093e103462082d905660794372883d161e23342c2889708b62f74621c50b08112f7641f86170c2a18042fd8bdd09ad31062f98605009e02a424f848f17af2f5c61ec7b50f622fd43798bf0985317cc302804f0152127c12482450c2e1ec41e583c9223e0d048c98c33091e377459b87930162294407f8c29222930ce13c804e985b1bbc31b491b91ee246a0dec1ad037924d647b893498530f2c30283c9011603f25bfc7b70f6a2dfc5f8863d17dd2d8e3da87b117ea1bc45f84a4796c602c45234c1d8f6e1ed43d987b1186631e463f8c7b18fa2ea431e87511c21306660e8c7e97cb011411e4bc7816a02dc50b483f907e1854616911f0be620fc31a8605009e02a424f860f0f6e1ecc2fd83410b06456c2478bb5221e18042f985230f661ec45ec8bf517e62fb43a78916976b17cc2fd85830c02148c3db87b104ea2f6448b8af721712e163da8b84975b02a41db83c9051217cc302849f0f6e1ed46e9848f178e2f145d1868f19452e8e3db87b51759245e48b8e1a97132e8c6ec4b879c1e144c7014b0f8be6181402780a9093e1ecc3d8848f17ea2fcc5f690bb0e9e385a41fc04f01520edc1e4883f051217cc302849f0c6217ec88f82490682160c8ad848f161e2e1c2f985fb0b061edc3da8bef17e22fb45bf8af70c7a38425c3c5f30bf6160c30280a9093e1edc3d882791ba237742478c3d21712e165c28b89170e18ec5be483f907e013c05486050bf617cc1e483b7223e386c24f828904920d042c1915b11152ece3d987b10bf617cc63f8c7d186e1d442c1834118652e8e2898dd0961f185c1e483c5046a31c411d47bb8f6a2c3c3dd483f809a013c05483c9076e0a2441f49d98016025440549178a26382a41fc6010be6148c02780a90c2e1edc3da83cb07920f1412491590682464c48b82d90c6e20fc20686630466007488a8045024120fe2f985fb0b061804291804f091e20fc4ec827917152c3e3da8bb319362ed248bc5f30bf6456412483410b061804291804f14ae09e44ec8ddc822b38446cb8b9b1c05013e30a87b30f6243fc027409992622244203404f822a18d431986150c1e1edc3da87b30132352c6a386670f2619fc026824b1a5206b4414860d058a237c37282bf1262013c16c89170df5026608a860f0c0a17cc1428c19092e442c04c47bb9766317431e8ba28133181408a85f3050a09241a08c19092e) (ReplayFast.packedGroup 6 0x2f6432e804d03ce0d0460e465d8be617ec2c086010a4637fc70589170eaa369a13bc6010be6148c3028497050a45646ff8917090e2f62071c1ed1bb9013613b87b50f623062022c0e3009a01141e9803d079618142f983c9078a0edc360861b07ca127c5ee8199004a0bd40e4c00b03ee047c0e48be48c9f0094611404d806e181430083c9078a374c6ec8793009a08d45e29123085d038e01b80450c0a17cc24b80e3009f1b0402783be87eb202c1f6c267048d0fa624784871a6d038e3da87b10c0a18046e98dd91b9a1e4c24380e3191a1ca431d8dd518ae2b4421743e5807a0d1e17a81ee809f0f4c01e83cb0c0217cc1e283b70682009417a81ef03ee0664027418b8bf617cc3a5857f0c02148c5c48dcd090e30da022c03d031607941e880450c360d1c1dfc2f505850d1e1e8874b0c0a17ec2f983410b06456c22e849f050a19e41224045831607941e886010be6148c3a5803d068e091c01282f5024a07dc00582bb008a1c8a1a3c03d0c0a17ec2f983410572160c8ad849f03df0a1401181f883cb18042f985230e9600f41e585fb0afe009417a81f9024e049414291930682058c1618c6322f1073e2fd85f30e9615fc3d88c371636121c1a08dfb15ee1e4c64c418b8c0217cc291803707920f146e98dd917121e4c0c58bb70e5208d48738dd4839b0f4430d418b8e961ed43d987b10bf617cc64f8ca10ea21d3c61f8c9503030d042c14119850a008c30d82b903f100de01b81810c221ed43d8803d07c904561a38248806f00dc0c0861303b606bc1e483c5077e0edc0f68e1b1c2207bc08a850b03162f140e684091122225c49888cd11be20f408c8b910fea42c408e820304ea002c6e281cf048904660d786f3023218320e6c41d082633c463a8df283171814300842f07d20fb208ac1db0302045401b81ed1c3607bc70886130c2206bc1e483c5077e0edc26b864f0f762f1437b86f10232183446f8931106e078c8588203041209d46e28cf1048a073c88a41198f6e1ed41e483c5077e0edc3438bbf009a080c6e24115806e06040f686130c22076c30085fb0be60f241db8523122e045408c824904ea0a248d582d918721d4c242858308bd046601b818103da384430981db0bf617cc1e483c50682160c22e818b191e1eea08ac5fb0be615fc08c87be806f1ed40c08611007a1ec401b871d0e36142c16c81af0cce32c40e6840a806f06040d78115065600dc8d582490c1a0b6413a88df038742d48584115822a070c2a781af03ca383c1f9c6670f26324a0f2c1db030207bc08a81c3035e079428584d307da2f1433387930c1a237c49888910812104c3138dee87db184c3028601085e062c1f6865c83cb076c0c081ef022a184c30887b709ae193c5e287bb0f26079424784010d1a351c5d28021040608245c9800a83cb137430986050be6079424f802100160fd46f7841307df2e5420341ef8c260f241e281ef0469071e20983de8387071c0c086130c22076c30285f322b6117426c84db090a127c230818b09ba0fbc2858df70816223c496888307c237a46f78793178904560c0861303b618042f983c9076e148c08a83410eb1045630085f30a46071c3a581810c26076c30285fb0b06456c22e8485093e11840c58115038600846fb800b178a0fcc3c98ded1bde22ec445c9ab07b9070e2058bf9113245140e14115822a383a0e1c1db035e0f241e28c9b0f76078411a8275038609120e3c1810c221ed43d8803d07ca071a0e6cbdb2345071e0c08611078a0efc0e382c1048e073431282d6838f18142f984970e960604309861103b617ec1a085851116136426d864f0a16071c24791e9090e37ec69b87931bee2f120e3c61103b606bc2058891112e24c446688a5107a32a40f281fb038e078c16c82be9117076c0c086130bf61d2c2f9858515ee222c24791e9090e37ec69b87931bee2ef2445c6010be6148c30284970e961ecc3d88bb3190e32145c3874d111520a61e483b71051222e3db87b50f62321c6418c810c7a1a3c5e741b59806306c0da4181830214ce01e87b50f6214ca40cc3d30c3506d63d987b1182106060da83d3007a470208cc3cb0bf60f241df83b706820b0c0b281630232064c0058289048202540c041b583b6181430081b5079e10bc1e885fb0be60f241db81ed0afe20641a0882982ca24ec12448198bf617cc1e8857f0c0a125c30085230f7e2bdc4d989bf080227320dac1b5111618042f9852303b60f241db875984920a243a9c193004205740908c63001518fe2fd83bf02ca058c06589d8836b222c12381db076e0f2444581ed04920a2413a85f30bf6160c3008523036a117c24280cd019e18fc48b9149187118fe0ed888b03da09241db83c9051217cc2fd8583036a117c06780cd090a09d430085230ea62c6c5c38829024e37dc16c8bcf0eb218fc5c541b58be617ec2c186010a461efc57b8b1b036a2e1c6fb8267177a1a343c9881891171edc3d9867f0be617ec0f683410b0600f430d82b903b6181411f89eb12622244445845f090a4654203840b1bee10345c3891717722e124f5c5f30bf607b42c186010a46076c30288df1116117c8ca8df7195e384448b88291701222e2f985fb0b0618042918605092e1efc4458a5717b62ed246bc0dd01790f9e1f384309177102c2038ded083a31d4676483f878a)) (q (ReplayFast.packedGroup 6 0xd9415083cc9747342468383cc972b36446c783cc97271ca43234b9189ca1b425c4c4e51f612dae3198b6a970f45d43994b8585b2078a5c0c4151cc12dee289840896d708740fa4b69863e08ea5b3c2d5057d2d8e2a784ce966f142c4e649d988522762593c00d01f92c6e3bb8773071e1e8a587c58b07c12c2618e860495ef0f74568c833037122ee24488bb080d2ac613a90b0955f08240f14a9d8a9e142c52b489f8842227c3e645738ad615cc3044a7d802a0fea539c4f909ad295e35e84da949f18cc5274a51a25a0f72527c22105d207da526d0df08a1292e20683f6917322e42674a47a00613a47c64a458c0a198a51bc4e9099928be25d8496945708040dc49eb9b7e27324ecc0110e852736243840a937f121c20249bb904e0eb24d9c54f08a926a62a78c129293437422a493d8d7e24c249dcdbf081124ce29e860492630f3c310861a925b103426e917c924b104c2044923883a102248cc2c5122f1ca436748c7918e1832487c3fb07fe103426e890b8812241689984cc9207064c1f548c38c5e230a47bc7690c3523ce49087c70f0923ae86d83da88ff11fc1ff408581ba0212474c48921952396206840891c3105420448df89ca13a47ce48dba076139c7d248d989ce0f8246ac1fb0371234e45e8830915b139c45648d181ba43843f38084919f066409343bf8d7e0efa466c4e50999232e31783fe919318bc00b83fe918f22f426648c3802e076245dc451081a11841fd48afa1821022456c4cd22320f82454c6bf0585228e244840a91431bfc26887910a9e1de236fc4b10dbd0ff61e783fc80970684025489d833e2c2244dc7ab135112ae29884aa912f29cc53e48918a622f0a3fcc7ab0ff1220e3d68a2e8f6b1ed48cd4881863e458243fc7b522d11cce3d687328e631eb43984175833e05d20b8c19f02e105ce0cf817282ef067c0bb479b8f521e6a397c7ad0e5d1e0e3d58782837306b40dc41bb835a06ea0dbc1ad036d03be0d180ee81d7068c07546a58f5e1a92097c1a1025d04ae0d0812a8f0b1eac3c247898f561e223c0c7ab0f011e1e3d5878690ab220442a487391b22282413c8d9104d000e4398002900321cc40047e190e61f8240ac8cd10291ffe46687fe8fbf23343ef487d920a22ba42ec90510b92146482885090f724944634879924a230a43ac9251139219e492886690db24f44654857927a22b2421c93d10d920fe4a488c8906f23dc487481391ee204a3fec8f70ff91f9e48c87e6905324c447547dd92621f72410c92d12151fd649688e88c1b239430645eb91b617aa3e6c8d50bd51f0646985ea8f7f23442f547bb919e17aa1d6c87d07591ede43d83ac80071f3400147b3879e43ea0c6c19d0319063e0ce818e81db068c07641e3835e078a0efc1af03bd07860d781e0832306740c847b1812a2dea3d2c5c512451e8e3d88ab08f431ecc44d479f83562c9a3cec1ab1145025e00a809688cb005c232472b879e1caa297c3cf0a5d1e3e0d188208eb31ebc54e4755835a467a3a9c3cf23151d262a0918e8e8f0c7c8cb47458026453a3a1c3cf22d504060d5810081f706ac07d40ff835603fa1fdc3cf07f503f60d580fc82f7069c0bd4179834e05e20bfc1a702fd116e1e8845a8d5b1edc35643f9879e0fe21ffc3cf07fd135e1e984d689ab0f4c26a43f7879e0fda26cc3d309b1136e1e984da826f06a409b445987a2116222ec3d108b91c8e3da87488cbb1ec43d2463f8f6a1d1a302c7b50e8918063da8742833306940cc45fb8f621e8a2f9c7b10f4114ce3d8879e89431ec43ce449b8f661e3a21ac1ab0869117e1e787c087d30eb443c83e7924a210a1f2c3ad0bd645dc43f43d990ea0eb21e5c3ad110221fa1e4c19301a50f1607880a0876f06bc87e404f8a26013a0f6c60d216e23ca0f2c4a10be2126a0e7c6bd22c501263338bfa807b09d4124403780920f4c01b803d03931b048b141b59292215a0c5d0c1105501260f68048830306bc3fa40498a660122026c4b30bd6235448289031539012601b81810be61814024849f009a0f4422d803d0f6e1ed430286010c3a11c432d91cf086101362f98605093e180429181e507d2386c17a804c830301241db83c9051217cc302849f0bf6062c1e8845f030209220c5c049076e0f2414485f30c0a127c30085230316245c1f48bd8809306d41e886010be6148c2fd804908be160c1a08752809306d41e885f3006e00f43db87b50bf601241e8803706820924123883f221618fa024c58308ba00841ec800b0092187432d40498c0a180402483e6836b00f41a385fb0be615fc30284970c02148c0c589171bfe1efc243834117b226ec31f8246831717ec2f9857f0c0a125c30085230316073c33381af0c1a237c4988837039220a40da8af717b6121c8588bfd1bf5072647089191266239446688a90cce0cac1a08af70ece1e4c6fd90b31b45038e1a08248806f14cc01b404f8aba44d2022c48f226d00de02783d1008a00dc01e83cb0c0a17cc1db81ed1bba038c360861b07ca127c5ee819905ea0722071c037008a07b46ee86050be60f9424f8d4b091e038a0e4c025007a0f241e281c884ef004421b40e38c0217cc29187b70f6a386c7088917009a31ec5ec8c790c7a079c5d4404f806e0114071804f008a07b470d803701c618142f984970c02148c13b83e9122e) (q (ReplayFast.packedGroup 6 0xe542ea8198930712ec080497f8c52074a4acc62918ed222e20a888a92af18a486f495392ae260c4bf895292af265c4ab80b712b1265e058897f132d448e14183cca23b097c88e512184c218a4340511fa20217ea4dcc62d13714476122824719ca4322887c6311969443615280c901f9442e2728d8c93af1d443ae89d293830984123499d93ae442c4ce86991381442e347868d132d441e2e3876f0be544061c983890491275e4e189d70d22267a87fc9c3131a02cc4af4dbb871636ea866c0170c5e4332465c45b002e18bc465845d17b615042e2859f096e182225ec5c3097943f618c81d2a1f7118c1ee50f984c218a434250f78b9e2f624bfc0b5016625fa875c261048943a66728288a193004c12f8c77217643240ec48b98c16157c45c8c88a1cf157426750df800a4336123824503aa0764862835d2199436633f8d6f048943261ae90c8a1a7091c12290cd870a432615183cca18f16bc40550c583b20c7c0ea50c39946245a85fc00f0452075a85dc25f002631dc18f81d8a173037401844c389861ab285bc00f043607541b281d6a167087431981d5000a07da12ec25d048d3e961ae82469c37318c10d860f03ed385e1b082469c27174432e4e11864a047a10fc01f043e07c2707c7291ad6191a706c5c50b96136a705c57714ad3826124835f0489380e2e885fa9bff0cdc6fdc15d1bf30dac12343e9835a06bc014831107d2083a5f7c22317dd37de26382b11be730b407e46ff8f261bfa25ec53b097937be24584549bdb1e4c4ea4be5863a2f94391870510ed0ce61328339048d37a613383ed0146379e1b0815902f9377612283831bb30c646e64dd19ba209226eac2830491374e43082ca9ba309146e6c2a906be0f326e5c4ed07bd36fe2678801117d36ee1c182489b4f095c12249618046365a4a8c1ab0352007c6d3494d8356069c0d78db31b761d146df89611b8625446458cd512e2003c4a6800a9b87322c67f49518356069c0d780dd12a2322c4b8cd7f02ce354a4b0cdb31b76069c0d587451b7e180c30381a9035e322c6bf8d5319fe370c0b3802712c225444a6802b001625c400b84309b4f003c6d34dc3834e06bc6bf8d531a5633540b3800f129a433a6dfc1ab034e06bc0128d7f1aa633fc0b389510012001401091151a56037466a4dbb835a06bc6d58025035a06bc6458daa9b6f0014645c1a50352322a6d9c1a5034e36be1a0815c9b4f086c0294da3835606946cb4d8d9b1a0f826cbc28501a1364623083e09b1b44642674d85881a016a6c0c6c109ad35f633f868106d235d62d6849a9adf12e415386ac9ad7452c4764d678c1e1a1433f84bf897e1ab26adc5391a97172c3044d47800a43043ee90b5081200cc0f1850b02520b640924d438d7e0b0264ec66b193934fe85a90c108121bd40f14d3b85aa0af269bc0f1001a0f1404f8d3386d605f2697c1011a530a941224d23863a2c2439187050e1a458a68fc53d0c7d346e28f86b909ad21fe193887e9a2f2134129430f861e1b1c3974d0d8b9a0e3c38b85f29a1311c422d4d058a960ca409b4d018562040262dc2090c8e316c0f14b238d6a0b4c15e46518ca22c8a67ec00d101533de8e3812a81c3209c3eb80e1031d33c62a5872299db188c0e94ce98aee117253ec48114f933961228385048d33662d085a709b1333e052809f055603fa5d4c22105d607da01bc037175115ce01b8572897b00dc25e44af806e12ba665c0372305220601b8880998f00dc8c84609806e18221e6c037079932d635682a71967096c1224cb1a25a0f7a657c4611957121422d4b2196422dd2583c13f160d32a602f87c8994f1b442678ca3917a2442650c8d3099d327e1ef88330375325e12582449663325c1f04b2f96262d8409e8c30956b2ad45988143165d326e2698580993347cc40e4c97835a46e2493d1bf124d31ce0d78c72992b08240f04c93881a101a647d0d314552c86624813d1641323645287e90179322e17a811e878b00341e24c8980d2115260cd0df089907b60f680488df3306437c4c878f9e0f7a568cad107bd321613a8244990706bc883910299030d040b24be78f262f9a63fc57908b92d663a78b5898fb11cc22d4b7d974a2e9c3478b7c98f7142c2024c79915e22da201c6f1080531de12f801303a931a6377879a98c7003c6314c678d7a186a37cc7930df1319610181e098c7086c0ea4c61858e06ea62fc50b05b231762428c3898b745144774c5985b2315e16282be98ab06b46144c53920a102a5e0cbc122b5313e39486f8989b452c2034c4183f6092c0dc4c3f926a1d9a61ec66721ad30de13c81e0986701943e44c2d84ce0912614d1b907bd308e314861a983f1f1c3df408982ba02240684c1d8aba134260dc77d0efe0f9260cc91b21e111460318450982306bc85e408580be0212468c05f11a11a1e343860c980706e45fec82b216a078a5fdc26709052fe6414864697eb431c0f1409988a202644524bf384362fba5f8c47708b52fbe00f81f497d7104c445c88b080d2fa620991ba97cb0c7431f4be38b3e16125efc24908b6033c5ec4bdb802e0fea5ecc39103312f5e6988d330c112f4e206865e979b121c2284bc58a7e04da5e1c7c7230d2efe26e854f09b12ef60b380870fce43825dcc50b176f137426b4bb585b242c25d9c5d303312ebe1e9800a9753) (ReplayFast.packedGroup 6 0x2cc8724331834e06940e281df1a9a05740af81a914f2298c5fa8d590c0617d40d585fd1aca1404552859709ca05cc40f89430afa15fc19880b101662a545518a8b847e115c051457d8e961db4554835b0f090cc60d281a703be35340af857d02ba06a453c80050bea06ac1da8d1d01a62bbc2fd91b683bf07140068bf5000a180c2fa81ab034a181c2fe81a903be29e455380ab06622a2c6cb8bd6866306a40d281df14f2069c5318bf5038a2a9c09d8013066236bc6bc4331835206940ef8a79034e298c5fa81c5154e04ec00683311b663342198c1a5034e0cc40af815d03be00145fa8ba0866306a40d281df14f2069c5318bf5038a2a9c09d80ab000a06ac690833115220f7c44287dd006608046cb8d7e952300140d581a50352077c53c81a714c62fd40e28aa7027602ac69080d101a613742cb84ed0212139c6cc8a991b1e1acc26c82b315360de4577817506ae08fc5484aef8352069453c83b5102e47c40c785c115561dbc70143318352069453c81a714c62a7c1b9834d15de13742cb84ed09ce05d46cc8d8f102e1acc6c091f110d60b0c0c783310b821d2c6868aaa95df180c2fe81a9154a0f7c4468801021a0b148c24aa78352069453c81a714c6004c0028aef154e057454f813d19612a9e002801315de06a40d28a79034e298c5d0815f154e04fc658cd79129a2f440848cb097a325343dc90ef0356069c52881bd08c22e3612580a295df2bbc5c68ba18352069c53181a50242047c0898aa502120acc54c4b8d8352069453c81a714c6057454f813d1b052bbe0d481a514f2069c531815f154e04fc6c141df838a00345fa8005034a06a40ef8cd70052048408f82d91916142c0c08dc883bf00140e28013001a077c0d281a9171a00a4577810507be221485a811f05b22e846d88bd1216233525e8c1ab034a2f440d281a700ca36bc6684db18356069413a80ad190f03446644b978c3e1cd43304aef800a0714009800d171a00a40ef8b97034a069c0d481210a16321c1598aef020e34461ef88af915e2212643c1a5034e2afc0ae8af919a205145d04bd19b2e33225d0c94d0356069c00187b914a22234877846107be028c083824b03792e5e0d281a9023d2e360ef83c3034e0f1c8c68ad7191608ca59ec1e7023d28c635a82be83bf0f0c0d581a5034e0f1c0d48cd30052047c0ef8abf15ae08cc0f380d1145a2ba20efc1a9034a334c08f8029078606ac1e3810303be2e3459e823303ce03445e88a2d8162349a0efc1a9034a047c1e181a7078e322c159823302ba2e5c595813d1af107165fa83c3035606940d383bd078e0ed46818db703be283c55f91bb165633d4081918d167a071467d41df9b6e2fd4681894d078606ac0d281a7077a0f1c1da8cf503be0cac8dc815d1406321c67c91bb198a051400791c70f71077e67a8db70356069c0ef8a03146246cc0818a2d056628a20efccf51b6e2fd468183c3077a0f1c1da8db123762e8467f8d111b86321c16c8cc503be003c41a91c799f6470686d90ef07be041c0dd51bb835606a40fd802900b633126dbc1a9034e36dc53151b9834a069c195813d02ba33e26dbcdb71a2146de1c08aaaa31b04140818c9e9a23344467a4db1800a06ac0d2918c9a2346dc8dc8db1035606a402d8bf50032340c00281a50242044c55284ed0212344416a8a988227180c2fe8112a37306a40d28a79034e057c553813f19f146de6d881ab0352016c6628cff17ea00648d98005034a041408181210a1646dc0148180a36f180c0d585fd147228a416a8508a36700140d281a9235d36c667f8005034a06a46d891af85b2047a8c6c275016203446794db183f600140d281a90242142c0c04c87804e2fd468183c30356069c1e381a91406298c0148ad71b6209d46e182d903ce08cc67f81c503be33d4577883d020e321a6e1c1a9034a001408f4db1834e069455f81ab140600140688dc315d12fd60088015198a0ed41e383c3077a005c67d8bf5040236c467f4dc3816233ca5fac0050352069400a811f05b200441ea894d1916370c5458bf49b6300545d0c1db000a370a545c005078606940d383bd078e0ed40d48ba1002e005467d823319ea331467f820115ae2cac545813b020633e45c6815d0566047a5d0c0050c060f0c0d281a7077a17f41e383b5035246346e48cd7002636c41198d5904022b5c5958a8b027604146c18ba102be044c09051ab8356069c03880751405469618d81f6a21b12ec88651a3863e0c5c0fb5177883e1ca41ef91770c8d4686009827103b1326e2cf85c31935467e2b084d0a33b064c609919b82ba46662d2880aa32f123c2098406979b19a45e65195862a14dc096920901d9464e1e991918a76148a8c7c3190546079c11d472f862a1cba8c5c01d024d462636091890586460e1c381990a3a460a8c4c6c1071a046c0cc91838b92136a8bfc561099d09be0fc81f7057e0b0c1c282a3063e0b4c1e6426d84de09ac1e6426984d209b41e65119899a44641ef47a186d21e828bbc7cf11d945be26186ad098e015a8b5c6330cbd45a615083cca2c318d48b346018a7a18028aac7db00610bee01282fb03f1453e26280fea29312ec8a1c5c5093d44ee31981f6a25b16c40be4c07802611dc603512b8436003c00f86230c662dac0eb8c63224f07dc1c58317006d31de31781d6932f))))) (q (q (q (ReplayFast.packedGroup 6 0x32765d28899080d32661c9828911bf18d432e48db91be236a649c5a51a651f163e284ce98bf0cd4123493b882624ea60cc32117eb151409b41f5850a07d20abc15717cf16940bf409b8136431a5eec3230dba1c8a080c2ab02012f5e032800289f713ec27e860897a311c422e4ba5835e000a595c66900ce2caa5d0c6af10ed2e7e35b8778971b117425a915a96fb1ac43c5877696b7126c1b182d105812cf6414882a966b12e43564b2b89164392585c8ab08a92bbe1a0824695d317542f94ad787a22f72554c28704fe0f3223fc01508fd2a9e37183230dd52a96160831705852a8e23984588183099c61683cf0902005406080a0953f0e0c0ec8dd923c52a6e0348487139a437464e4a99896a1af466c86bd14ae356c26c4a9587ba10fc203474389e61d0a548c4e7099d11961e78464951700348674a3f899e454c3b24a399a12171422e4a038c6224c20b9c6b10f161ddc3b983930f4501b62fe81a7034a17d403684c902e616048d3857e82e7280c2a7806d147205ca51ec1bd228e42c251cc485034a06a489a850b0042048251ac1a5035200140904a2987a24352501c6070bea127c0b949e993d2017c0328cf893d333cc0308d2090f306ac0d2882282e72fc40b948258512456240dc50b02411c5e291812282e706ac0d288230e2e017c0328172902f199c5f3471799e601846d98d208af70f442bd417183f61982036c17107a21c5c036857b8c621aec8b1442f8c0617f428183f686631ae48b1406d866205c41e883c3035606941e388170af6017c2f08961085e05c440b83310af6017c2f081ab034a180c3038437103601b422b88238042034a40dc81b0af2364c20e8cd080db06ac0d391ab146a01b4585481b99c21074700442f803610bc6898234902f0cc40b885f5078606ac0d283bd0c0e0f1c1da81a900ca01846798ba312c215dc67f85fb0d5a205c242881b01a209d4411842f03f608d40f0800f107a01548a58c92885f180c0d586070352014c02d8011085d208e0308cff1a16180c1e181a5034e181c1e38cc5047610dc104841d15ae04ec595481b99fe342c30183c30c0e0f1c00d80cd198a08ec21b8209083a2df240bccff1a16180c1e181ab034a181c1e380d30036331411d8437041210745d38b9f0d1a2e9238bc33102e20f0c0d581a5077a0f1c1da871700ca01846798ba312c215dc68c8cff1a2a00840d581a5035203440698275090a012447d9145235e42c238bc33102e206ac0d281a90af6017c2f089610e2e15e46bf802107d6047c069827518be048238bcdb31b1d178669c85791a410cc619881708afb080457b457b87860ef41e383b5174615e467c418f882a33420b8c20b031e34d40328170841706ac0d281df8042034c0e2c5f50c0e125a0c7c18f0bea17f41f68db3068616120c7c06900c605ce6d98cf882e336cc6c441138d72186a056c66b183102ae30181ab034a069c2fe81a9000a2fd40e28013001a02ac50189e9141e05c40828103147228a428486dd0dc21b0c51e8a3f062a14dc1ad859d015a044c0af8a3b027e05d46c18cd11af2206c8c69175041a1cca0b8c1ab034a02ac50781a913d2069c50181c5001a004c5fa800507860ef41e383b5199a32ec6ac8d51015a05c40898a390b2e14c408f817303be082c0c68d4d0b8205740c78a40841706ac0d28a0f035227a40d38a03033604ec2be8bd10622082c1a9812b0fa62ffa0efc823104a455c3e98177073e04aa0c7c717220d05ce1cb839919ee05da0b8c1ab034a283c0d38a0302be28ec09f8d4c815b06940d4812081570714006801317ea00141e183bd078e0ed40ef8ccd1ab235440c780290af605cc2ee85910b2e327c5688353052e02b42be80ab027603ac64c8170815b333401483bd07860f1c1da8d511ab2069459580ad16b905ce00281c5002600340ef818f0af6333401483bd07860f1c1da8d5117ea35640d281a70bc205cc0af8b5d1a9a05042be45e1800a0714009800d03be063c2bd8ccd00522fd46ac83bd07860f1c1da8d51034a069c0b9815f0afa04ec6a6457b999a00a41e181a5034e0f1c0d48ad704662cf40d381a5157e06ac068857b15d105ce0e2800d03be33340c78029077a0f0c00983c7076a35445fa8d59000a06940b98b2b015b08cc2be81ab034a02b42f08d971a3917860d581a5034e019403380af1a9a357c5ad8a8b02b902b60d581a501a22cd40568d1c82e735641de83c3078e0ed46a881ab034a069c2be80ab027634746a6817301a2057440e88510bc22bdc1ab829704a517860d581a708c208fc051457d929a06ac0d387b914a243bc2308b8d0371063e0e281df17ea35640d481a714c6069453c818f027604f454f80050afa25340d5823f01461184528457d8352069453c81ab01a22a542bdc0b11a390cc60d585fd08ee37a20c7c1a9034e298c1de81c50786004c1e383b503be35440068ccd17ea00141988597031d0cc60d481a514f235644a683c3077a0f1c1da83df110a436c3ee87b9006602ac1008d1d1b4635520c7c1a5034e07140ef8d4d02be0cc42bd801307860ef42fe81a9031e1b0c16b849b15321b2c554418f83be06a40d38a6302e620748f9881b10f2205c8f88331099235340d28a7909de17642f0857d031e0e6c075457d834a069c0af857b1aee15e46af866b0a9e06a453c894d0156) (ReplayFast.packedGroup 6 0x2d4401e86030786066c0d3804b096610bc3918db70c721d644838909237e07a41e58aad060e2e640b0887f0e1630ac07485350b821f320bbc16d035628cc0d48aa10ce219ec6228c3100f6166c50d881d02ee2c740818c08963b0f0c1de81de943706ac51984b30bea181c8f9887d0f1e119c054848b0dab10ec24e8c3482db00f40d28b51027606ac51981a9154226bc1e183bd0bfa0f1c1cf83a106ae05b41a9816906b62f2c6048c490ce2311450d8027005200ac36a8b9918561b0c0df849b047a1afc3284a1b835628cc25981a91542180c077920b03d214c429b8907187610bc352863917b91b565e58c09035628cc0d48aa1135e25341e183c7004e00a40158b9918561f240df8831047a06dc32886d51b7923de3c484ad183d1f4614f84b30fa123160d381ab140e2c0401e8297053e2b8c33889b4901b19bc5ab4781895a01ec3df885708cd03960d281a7007a2df458884ef027e260447b80e90b6e1ea40d58a0d0b222984361819b0dae1b645a68b3b0a62041418680e489df00f45888a6116fa1b0c0d581a50336069c4b78a01157a23dc2dc80e90f521e0436b86d915fe2bb42c58531061a041c072cd770ac615846af84ef16ee23144608cf5101a1efc072812e8f0306940d38abd070216e40d58a0114c2180c1e181a9160e2d5c2c78781127225044a391bf0f361bbc31f86390eb22c0c32a865314362b52588cb7d0d8600f430183c3035606940d381a9028605244fc896b14b223dc074875d0b6e0dd45888acf069e1e0c49c8941128e46fc3cd86ef0c7e18e43ac8acb0caa194c50d8ab2962306940d481a714b21b5c36c8ac5157228ee0838d76936b06940d38b1d027a2dc22f9c1a5034e00f42fa83b50be603a430183c30c7e29fc0d581a90caa194c02d8af3136a00a40178a3a95e706940d38ad9027a2cb2521c90f14852ab6014831101de05b41e54a438c060f0c31f81ab146606a455086550ca62e6450dc05b005226d6677879319d5243e30383c70e6a1ab247bc5f5076a17cc3838ba0885f00f42178c4691bf00f40d281a71641208e1ba879a8da309841214551a1e61fec3dc442f834a069c58f4161807a06940d38c15168604fc579403d834a069c0b0803d07da33e2070c8210da100f601e86070bfa01ac41188f701c2120c1e786bf11bd03860d281a702c223dc6c4803d16fa36641e183bd078e0ed40d489b51b26184435e86b7172a367c070842f0aa2243c40d840d1215243e0028513121d15462748d4c81c30f0c301803d16fa06940d3816111ee36244da8d930d6e18141da83bd078e1af45ca8d990e9632f40d5819b0bfa06a46c184ff08c6286c6178c6d14862c445af8aad18de0d342dc85510a6e03824dacd990c0617f41e783d31b0613fc2318a1b1369364e01e87790bea0ed432e803d034a069c0b088f71b12208c5be8d990c6a186c61186690c4e35e46c1846314362cc247bc45d007a0ed46c948df8eee1de42fa83b511be19d633a88f69b8718d430d4d93a2b6091c33d8ad38eee1dd435b8e12904700f4411824708ba19ec6d78774943713b46a64823834a069c0b08d891046091c0d281a702c235fc01e8b7d1436364c4a683c303560f1c12582611af208d410181b921de302c2218ad900f6288250dcd9908c2118c6c18d7f078606ac0d383bd078e117c668824704c235e41198d4d05ae08041638a1b00f62b4a411c1a5034e05846c48063129a19a42438a4c83bf098416b403d834a069c0b0803d104635fa01ec03d0e5a06940d381611a42370c0d281a702c2077c6cf8dd91b49370e242848b22b63622411c1a5034e05840d58dc31a42386424288229c3306940d381611b4a077c6cf824904ea3766333894d03d9370e05481db1b0b0ed41e3910883bf06940d38161049209d40d58dc31a42077c0d281a702c2091c1308d790e5a35fc6d2866722b612144a681ab03522e745e790c103f608042038d8519a1370e1da8249078e02a414486bb05ee0b0a5bbc47708b921c62fa83b50bf503861b980e110e20cca2bec51318a5063e0c7857c96b317ec3abcb590eae1d445bb4b5996b22d426aac1a7034a06a452c852b0a6e2b1c3848acc96e71f2434348f3901a1f646aa418991e61cca095c18909660a7c1f283ad02d647f40954189853e0622025c29f0a6e0c541ad804b031306240c383ad03d247f45b9404b86b61674259829f0a6e0c541f285eb030a1f643c78167009536de0d28b51034e0e041bc80e90e1630526add1fd03d214d46ad4d658c060694188830d165a2d0436e887e9297180c1e181a5129625143cd86ef0c0a1b0c36b8d648e1317d41da87090cb936c60d281a706de0dd45a287998e1603a23c2c1a5034e04f438580e903562864259834d0c06066c4248b091a662dd43ba86c31c321e144a187990fad1c2e2fa83b50e1619726d7c5f5076a365e32e887b0bf535963c28b749ab700ac2588d55825e059c077487b8d6e1dda3e0c6dd163114563e0887b0a2935460d581a5141a0a7c5a94d35834a069c5aa813f16092c1e0d281a7160d29860d281a70352298409f8a7696e71e3c0b3812a963f2c7c09e8b729a6704f42ce8b7494ff06940d381a914fe04f453449bb860e26ec0c84d0d834a069c3ae875116412d5e0d281a70e9e2c1e5838b5699771af42bb915b1c261de2658c513146d)) (q (ReplayFast.packedGroup 6 0x251c63444ff8352069c53481ab140e25340158b0d14a212461f18df0865b03ac0d3804b1602237c1a787ab034a2b241b981a914d2180c1e1819b0fe207a43e383ad0f060c543618605085d077e0d281a700962b240d58a070bea181c05480b3093e2c520bbc8df02ee03ae3a585f5076a06940d3803d11be012c0758b0082ef069c0258b01069e1eac0b781a515920dcc0d48a69007a180c1e1819b0f0e24e44a18945128e0f2c1838315061a2bd42178af10e1603a42e0879b0fae1bbc29887c10c0905be0d3804b160206945648373035229a40d58a07007a066c1e385e70bba12b425984a7165e26d458a86730cde237c572816f0f0e25141e58311062a2b642178655166905be01e85f5034a069c1da874b01d71d4403dc5fb01d1012e01e81a5009629fc09e816f00f603ac1cc832d1b6210bc29b817711be34cc3fc893f0fa604b401e804b027a06940d58a1914fe05bc03d80eb07320cb40bb8d3311be1fe44a18d5b16ba25048df837116720dbc5a2802700522cb48c786390cae1d644da4177807a012c53f813d02de01ec07581a5034e0dd4074837116720dbc5a281ab14320d340bb89b503be2ad433b81a5131617d41da82558bf6197438a916683bf12cc03c825310a621340f488ff01de1a9401380290c72463c5964177834a262c2fa8607078e0ed433686ad0bf61fdc32e407b8356069401e804b027a28640d387af0f5626d45ba866f0ce22d84051807b197105be0d581a5007a012c09e8a190bea069c1da8297053e2ad44da86711b2e06ac0d2803d009604f450c829f136a069c14b8ab50ce62d8403d867111be1dd43ab83ed1a31053635a82d681d7069401e804b027a0d3453f819b034e0ef42fe80eb0bb2176c29585310a6e14d45b78b6d085e2d743848d6501d20f2c4a5874b1a1a1b5c24d40eb834a00f4025813d14fe069c0758307062a0c345a2842f16821c2c074812b11be34cc3ba8d0d0ff2250c49c8947029a16f45b7870f0be61e144da414d8356069401e804b027a28640cd87d709661e6c4da86ef0be504ae30183bd0bfa212436c8b9f093503ae0d581a5007a012c09e8a19069a29fc301819b034e181c8c383ad23fa356c5ae812b01d605341f28d330b3605ac2cb8b2f025e2db4337802707c626d421c86390fa105b632b86ac829b02a40d2803d009604f42fa86070922127c5b240eb8336012c1a6918702560f2c4a287b723e606ac0d2803d027a28642fa81a7076a05bc07585d700f201ec55a8b2f0cf6237c3c3874b16b104ae0d581a5007a012c09e8a19069a069c25684b3165e26d43398ab500f2345a025c03d035606940cd81a70c0e0f1c0d48b51154228cc0b6814d02ee077c21787ad0a6e012c5be887101d20e040958255188905be3db83e523e605bc075404b83522a840ef842f0a6e1eb40bb816d035628cc0d28b51135e00f40cd81a7077a17f427f8c4500960a7c259812b18920e040c2837d06f2126c074919517c205843b48027005200ac5cc8c2b0ca2463a27fc1a516a226bc01e85f5034e181c1e383b509fe0e0407486ad0bf6197436ac6310bc71adc8b144ff83522a840ef842f0a6e05dc0a6816d035628cc0cd8607078e095612a83a98c721ab212ac7ad11361ccc624892b0ce20f2c14b8bca83bf05dc0a6816d035628cc0d48aa1007a180c1e1819b1b6e077c65f87230c721f4462287b50ca62e6402d802919cd077e01e8db702ee05340b681ab146606a455081a516a2066c0d38b7d10e203a43d481df188a0a7c09583cb0bb614c44a28c3b0f121b5c62441df834a069c01e8b7d10e2290c0744177829a05b40d58a3303522a840d28b51007a066c0d383a9060e0c541868161085e302438580e90b8205dc36c86dd11be30ec2ce8531020a1e2444e894300f201ec3eb8bcb165e12cc3398c4482ef06a45508315085e0c1c0b089af0c06348a0a6c1a9154226bc30186c3029a0c1c18a81611a4610ba0a6c3bd0bfa1b0c0ef8c49093606a455089af0c0617d41da814d020a30ec28485030c4e1af41618a570c361de438c865c829b06ac519817717960a5c0b681a9154200f40cd82550bc6176c29b814d085e207c6db83ac84ab0ef42fe86c303be312424d81ab146605dc5e58079052e06a455089af007a180c0d281a70c0e1b7c61582550bba166c2cb920b165e30ec013802907c62e6421c84ff0d7a194212ac1ab146606a45508177179633dc0a641df8daa10bc3628c3b0d8e30240d48aa1062a077c0d58a3302ee2f2c03c82970d8605b401e860307860ef42fe82d70a1206c41f182551856356c42946d58d8606ac519817717960a5c50d8c450f5605b40d48aa1007a180c1e1819b0e4636dc3da8653173230ac1888d5b0759077e36181ab146605dc5e582971436311403c81a91542180c1e181a71862028c0ef842f0e461ed432991bb1731077e0d58a33095a05dc5e58079052e1b0c30183c3077a17f436386c5181230ec16b850903620f548b841778d8606ac519860307860ef40bb88df03be0a6c14f8b99188a1ed421786c7238630220efc17711be16740d58a33034a2d442fa8607143631143398c31095a01ec0ef91f310fa03ac23380a901661b520efc1ab146605dc46f8a1b188a19cc618807b03522a841e183bd103a47bc0ef8c08943716743d5816d035628cc0d48aa1034a) (q (ReplayFast.packedGroup 6 0xf0c0d581a50336069c0d48087027e16440a18a0d14ee2d5409580e510fe1c8c3da8b470c7203ac5a98d510a6a1ebc3ac89071ab61f5c18385b70f320582072c12b009600f4043813f034a050c5aa8607078e03946a886550d5903963618087007a012c0a1813f034a2d540728b0706b616443c48941237e24e44a381a716fa21c40748b570b6e04ac0d58a0d0c060f0c0a283990f361bbc31f86390caa03ac3528b52828b1b0c043803d0096050c09f81a516aa0394583835b0b221e244a28943034e2df443880e90f5204ac0cd83cb028a0dec0b04145834a26040d48a770356283430183c31ab62d1c32c863f0e1a2f92095c04b007a021c09f81a502862d540d48a77035628342c881a7165200a409586c316fa21c407280e9160e2d5c1ad8789127e1f4c4488b4d0dba2cec0818d76825700f40258087028606a40d2813f16aa260430183c30c0a1c8c31891630e0a1c0c09140eb896612c45a98653168d021e025803d0c060f0c0d581a7028a13bc39180eb010e2984500816f025612cc2588b030ca62be2095c1ab034e280456a8029053604ac076416f8356069c50081a5157a02a40598afd025f17d4303849e825706ac0d38a0115aa00a414d81a5157a16e41e186030e4618e40cd85fd03521fcc0f487d910ea241c3528b030ca6016c57c8cb70a6a10842f583d50b16142457f40878786180c02584ef0e4618e409586ef007a06ac0d281a7077a06a40a489f914b205bc5598311053600a40438acb0ca6016c55f8ce70a6a12c40bb8847042a084c0d8818701da1fcc3e9812f058e0b5c55c418783b606940d383c7076a02a413c8289156d05de0d381ab034a27e425885f50c0e07a407680a9091e127c5614087834a06a40d3803d0096052452c81ab13f200a414d8311029625340cd87af09661d6447e89071212251c0f48c2701de085489e90e10ffa1f9c0438d5501d21d744114087a3fa0c443eb812f0b1a162c87981b3010d03ae01e804b028a0f0c30184ef0e4618e4075887f02ee25340d581a50336069c5308a01157a2c0c57c81470b721ebc25987590a6a00ac48388730fae10842c6858b225d05de1e18603009613bc3918639007a25340d581a50336069c0d4814b029227e452c8acb157e1ebc25987590a6a00ac48391bf10e61084001888d02de1f342c68b0e82df012c01e81a5034e16dc2d980e90e122b1a0a2c1a5034e34d40a48acc8257012c30183c309de1812075c04b0c060f0c0d380eb160a13bc3da40eb809600f430183c3034a069c0a48acd16221ed2025c03d0c060f0c0d581a700962c04503812b05360a7c56c89b501d610bc3da8655121e18fa075c04b025600f40d38b010356281c14f89b5028a0e940d48a690a6e04b4025812b118a237c0d381ab140e0a5c571803d16020a7c4da8673162616641d088050f8e03ac3c3416d830e47dc0964145834e06ac503829b15b206a45348607078e00ac0b68b0c825706940d3804b159206a453481ab140e2c044bb83c3077a0f1c0bb830d015202c40598aeb162a12740a2839f06960d245718af1025610bc29b816f025a009c014802b15b22c340df823d05ae1ad4328416f834e012c4bb8177061a02a40d28ac90356281c0588aeb01662c5424e8b01028a0d24578812b085e00f41a58ae30ce226d40748595030e05bc1b988031012251c8df85970d4a18f45794145834a069c01e804b12ee05dc18680a9159206ac50380b115d602cc58a849d01d21ea42ca818716020dcc0d48a690c060f0c0cd814509fe10bc0ef83d917fe251c3e9879b025a1bbc29886050dae2c6227fc537062a1f5224ec5f50c0e0f1c1da8c990bf61274196c67508b905162ca81a70096069456481ab140e0c340588aeb007a061c0548177160205141b981a914d225dc4a685f50786066c1e38027005200ac56c8b0d0f920cb421787ad062a0f645ff894722ea13fc2cb80e90ed232643288c230479165e0d383c7076a1e6c3798af503ce0a222cac1a700960694564803d160205144a68594861b069c0258b01007a06945648145129a0c342cac74b10e203a43ad90d6861b069c0258b01007a06945648145035229a40d58a07129a0c34013802915b21f24418859506960d2457181b915e21d1c0df872d1a4d16560d481a7009629a40bb81ab140e0c340148ad900562c34196842f062a1eb4580803d034a2b244a681450f92009c1b989770c06066c3038bff22ea13fc29587690ca210da295c6bf0ef113fe0d481a7009629a456c8b0d065a10bc18a853711da069401e894d077a17f424d86c310e21ccc07483ad8d0e1912196c1a9034e012c534860310fe2df436c86d715e228ec58c430d82ee05bc0d3804b1602069456483730356281c30183c3033603b40f4830d065a10bc30281df10922df45788cc106920eb2196c1a70356012c503816f03524654534430d834e06ac0258a0702de03b40f481a914d20c348ca842e861b05dc0d3804b16020694564837312ee066c0ef832d075a0d2c1a48ae315e219dc095870106190cb60d3804b160225dc01e81a50f5e1ea466089b501d21da4336830d8e0e186a0efc1a9034e012c5348307061a2bd4578870b025505de0b781a700962c0401e81a5159205141b981ab140e237c0bb85d70b3216545978b1901d636bc074877503be13fc07687ef065a) (ReplayFast.packedGroup 6 0x52452c83150a6e06ac4fc87ad03361d742db837501d62b3c2c7834f0f0e250c4a287d7079612b4259829715822b2c3398ab481d701ec1ba804b010e00f40a181a50352069c0a48a59062a06ac4fc87ad0c06066c30380eb0b1a162c5608ac50cde19ec5658ab5069603b63e886390c76471455f40eb807a012c03d81430292039c1ba85b70eba021c0d281a9034e296429b814b0f5a25340cd87bb128e20fc3cd86ef0de22b1c07584c90aca19a486b40eb8c0617d429140e7834e06ac0d289f9095a12cc560866f159501ee04387ad009600f40d581a50336069c5308537062a01ec3618b7d01ce04fc2c88a0d10e203a42db80eb005612c40bb80ed0fae0e8414b89430f122ad43388b0681d7012c0d281a7007a01ec5be80e7027e21c407485b7035628342c886c3010e298429b87ad129a066c07584ad0f021f5c21e84431252100c39740eb809600f4073813f034a069c03d8b7d10e203a42db81410b221b0c0438a61062a14dc3d68607078e2d2407580ed0cde2c1c1d4889a81db06940d58a0d03362d4c6a884b3025503ae0d28b49168e06ac50685370f5a25343018607004e00a459487c914a205bc076843912420f8c4608b4d020a13c2073c07b16fa00f40258a61129a06ac0d281a714022af40a380eb00562be4073858d0b16156457d8a5109222bfa073c04b007a06940d38abd129a06ac5008a6101d6051c3e4802b005201ec5be887101d20e042dc86c3010e0c5429b87ad0336039c076892912561f5c1e584ad09662bec58186730cde2b92076c8ed062a14dc4a683ad0e65039e0d381ab140200f40258a6101d600ac57c802915aa069455e807b16fa21c407483810b72021c29b87ad03360a7c14880e716062b9c3dd865710c60582075c1a5034e00f403d8b7d10e203a40258abd0b7206ac50086c3010e298418a85370f5a066c07580ed160605b41d0829715be19cc3388afb11ee2c1a0b6c1a7033629840d58a01034a2af42dc80ed16060e040e284ad030e203457d40ed853e12cc0e240eb834e00f4025858f0b1a2c1c57d80e58cf6091a03dc1ab034e012c01e80eb027e28040a38a61077a17f4072858f0b1a162c2aa8b0715fe126c03d802902da2b5203dc03d009603942c78b0701d604fc0d3858d15f6162c57f81ab140201ec581896f028e021c4a681a501da02a405880b315ce2bf424e8b7301d105b60d38afb12de06ac500894d005605b457c8a510ca20f8c35e8de481db06ac0d38a0109660a7c30185fd01da07a448387590c7614241f18af882db06ac0d38a010c06181c013802b22be2be2072c1ab034e012c01e80eb027e280403d8b0309660a7c2dc8147010e298418a85370f5a25340cd8213009a1eec2f58ad50c72218c3ec80e502da0584573868b21ad05b60b680ec82c3012c01e808714c20c541e183c7004e08ec8c781db05ba0582072c087007a012c53085370356069c075813f140201ec58184b30f5a16e40cd85eb0fb2013431c831504262b5414f818506fa0de40768ae702c2009c8c7407b834e012c01e80eb027e16e40438a610a6e1eb42fa81a503360ed4186832d15aa03942f587cd0fae1f6443e8943073e2b7c1cc8afb0cde0dcc03d8b06873f0c340d383c3077a19c4583888323862bb21ccc1ab034e28043018607052e01f40778469004e00ac1ea8af90cae10e21b9c30d034e19cc3378ae50f0e2c1a072c04b007a03ac09f81a7065a2b540d58a0109622be432b80e4865b00f4025813f061a06ac0d38a010b72021c53083150a6e1eb42fa81a503360ed410984ad15f619bc583832d00f71d2c3a7807a865b04fc0d381ab1402066c53085b9061a084c2568afb0cde2c1c3398ae500521e1c49f87d302590c360d3858f0b1a2c1c3378afa842700a414d81c582da17ac3ec80ec830f06ac0d38a01033617742568afb0ce619bc5728b07079625143c340eb810e00f40258a61062a180c0d581a5034e17f45068abd01d62ca4014821301d207140c384ad09662d245a986730cde2ad43ba835700f2346425584810a122d32109c1a501d62ca40d58a0d010e012c01e85f5076a084c25684b316922d4c32e85fb0cde21ea109ca61034a06ac50680290536069c55e859113020c5429b87ad0bea066c1de85fd076a23cc4a289090bd6156c3fc8b0709361da40a28b5301ca458c0efc6310cb9051631e875881d706944c081ab141a00f40d38607078e03ac6a88297156a19cc5a484ad038a051435640eb809606940d38abd0b2206ac5068087007a298418a85370f5a066c07580e90b6e05dc5a3816f030e071425684b3094e2d245a98b4b0ce619bc6b78ab5160e2ccc1ab878706fe2f0a0e2c03d009606940d380e9030e16dc55e8591010e298429b87ad03360ef42fe87d712861fe4583852b0935061e1de85fd0e96126c5ab416f834a06ac506819b0c72195c0b74177805612c4095c8f30bd503ae02581a5034e2af42c8898103562834043803d14c20c5429b87ad033603ac0958639028a05be0268b52828b17d41da864b0cba178c2fd412b834a26040d38abd0356283430383c702561ab45a9412b8bea0f0c0cd83c7076a12cc2f588f30cba17ec01386b7047608f431a8c2281d706944c0804b0bea0ed42da85b316962d3c32e85fb038a1c44389832d0eed039630383c70d59021e025803d0c06)))) (q (q (ReplayFast.packedGroup 6 0x2e605c915d21612516619883092872ff40dd492b80ca435a490c4611956101a487c41311322234484c407195e3002483c7270c8d241610181ba91ff189430e908e91fb080c418883d11ef06e42de8c6491e70d5c0ba48e981e2027246fc4e51fa5231616281ba9183226445f85e691772004094810c9173123c203489d9b46183c14281ef03ea3774396458f841a163a32ac6270c3a40e2210c4210ca9226e20a8dca912344a463047c58f8a121c45c487fa182273243dc415080d21d61a182468f8b157c03487c490e717b42fc849690e310541f7484989da2cc2423c5c901a520fe17b81ee90470504087481f89ce13ba40ec55f090e44d22c4c413040616242de8ad0901b14e4280480984c6317a401c09d014216bc0be47f984b2091a3fbc5c517c51fce33488e68fe3080c1008e3a8fdf0be409247d98c221f5619d82c3071609223e9d15b08b6170c2d085828fa30c8c39147c18cd227aa3ddc1a7035602723dac4d909b614e428447b18d46198a3cdc45b0b8a160a3ccc2f703e51e260fd81ba8f0b091c1b282d68f070d947d2478185ae0d0c18b91b48edf0e2c01b476b882a327a3b4c89908111d7614181f88eb70e0c1e6475986c205f23abc76d0ead0d8e1b1912c8eaf0d8c24d474f841a45da3a1d15b171a352a397c02505d238440fb47198bda17bc28447138bf217fc2844711803e07da386c88d07bd1c2e26b870b09b503fe15280fe8e17167c2844709911a0f82383c3930bf509ce139825907991c1641b86ce8e0719a4306470187c212c426746f985ee0afa378c2f5057d1b7e15282888db301a486b46d7835a239c8948201145616f45e7468799ca0a2400682a5014119de0348ba48ceb0cac10b466d882a0f7a32cc513118d111630688e70f9e238c1f084450005195641881ba8ca72ed415e465188ee2fc45bb85c5093e17e425d8de88c77167c2d3845c8be701a400145658aca245a2f5c1290065179e20584851781178e20983df13562dea2eec343042d176e122827503c1176630983ca8baf080451581e10b7b092c64244b5835a12d22dcc413038916de2bb8ce91532456a2cbcb85057d141e1a082c08a0b141c2fb85048b2b09d46164591a2961f3c54a458f83761b2432345898826319462883de8b0f0cd41e64447974a239a221c443088e1f122b2c837105d156e2098c288ab306bc2aac55d0cd6238a29bc2030826327a298c54f0f9e364422e452b882a080464f44ff99461b3a278c5ef0b0513be22d915b08c2153c6c644b591c62cc4258c54f08c21172256c4e5099a22dc45a90c121b60f84657840a8957019c45d44a7834226ea24ec6670df1052e012814a8923019c47443e983460fa2044c005011105de314817688d31b045ad44398c5a2a7a217c385219110860d687c8828f12d40a344038d6629ca1f1c47114710f2e0069114875b040469743a984fa369a0fac02303e908e636084da846f08e41e08236874b109c3a143a184c2255a1cfc63117510e6e00f8e1a8733188c85943978d6a34ea1cac59d0ff103a601280e880f70e2403d409b86d6026a1bac54317b90dce31491a086930e54574432d92a244aa18ac32919e10c362638d00853f189c53e42558712441a11dc62f17b508d60128a4e842f1b0416042138b561ec20efcd3f0c8d0716272818796f6144c48241858a9e142c26d417784c2074c0ec800f048a463c15f416f883e0f7a0b6c1f703f2086410b912282c312ec07e414b85ea052c8d182be82970bd415f82c302930d7416b41478bf217fc25b83fb07f218ac2814145891e09e461c4143866a2aa2095c59308cd03b62c485ed0b0d03ae27488e281d318d417f81f881cf1aec17c82be81cb168c24d408786c61dac24d407b8ede01362e385fa809717d41da81de807b17d40d281a7076a00f407580e91b2e06940d3803d01d603a4025807b0292050c043804d0b662b1c072896b10e21da430d8677048d03962fa83b50e261972043c74b10e101360d281a7007a03ac0748087009601ec0a181a90292296429b81ab13f21eb42fa819b076a01341cb836f157603b40728acf0f0e250c3eb84a715862b4c2fd40e5810e1eb401e804b00f6050c0a481a50352069c52c8537009a0e5c07580e906de2aec07680e710aa0e6c0d589f912d617d41da80e5158204ac55a867704a904ae03e825281db06940d3896b0b1e16345678ac10bea0ed42fd865d0e2a19d2026c1a5034e00f4043804b00f6050c0d4814914b20c5429b81ab13f21eb4301819b0c0e01340958ab50696039c2c7858d0b162b3c5608ac50cde03b456540e7928a06940cd81a70bd61e1c0738ace8257069c0d581a513f2066c09585eb095a12cc5608673159504ae0d281a702550136043803d009601ec0a181a50352069c0a48a59062a06ac4fc87ad0336051c55a804d0257163c2c68acf0cf62b02026c03d034e0694025807b0292066c04387ad028606ac4fc81a914b20c540a38ab501d603a429b896b0bea0f0c1e383b502562b3c07387cd237e19c433b8acb053e01340a283e50c722acc1a485fb0cba2ae43b481bf0c3618d411a414786960a5c1e5412b810e00f4025807b028606940d481a70292296418a8537035627e43d6819b069e1e1c1e58943053e0a5c3eb8acb156a12b43398ac081d7021c01e804b00f6050c0d281a9034e) (q (ReplayFast.packedGroup 6 0xb7417082c306120c1c37786b513a225a42a58604856307a403e894d035e0d0419a833b079a066418082e50ba6269c4de82dd016a21a442e827a83d30dfc1b8837d13aa26b44c48341132d064603e8190831b01f48ac899b031a273c0c8c4c71be50636347869113aa26f48808e02813b04f41a6832e80fb01f44ae82b1139e02744cd83b30d1e1a444ea89bd22b2380a03ec09d13360eec14581af031a264415482af132a30ec4e78191131202c41be827b10be07a43c7806b00f201f44ba89b70b5e05fa0c6c1fb013a266c1dd828b035a06bc1a585bf1e96095c4ca8c3b03222624696818c8b7f02744cd80b11312038c0c8434b804a0bd40f8418d869606320c8c09d13360ecc4cb819913aa174c34c89bc831b068c0d780b106fa09ec077885f036a25a441383d903220c142df89a7022e272a04ec3b3054202740c689d510ea17ea259d0310f2640ca185c17912e906361d9809d05420a941518991054e273c3d78aef033226242e0838112ba068c4ca83bb051606b40d7834b031a268c18583d90f6e47c442288510322083c06e824e831b0eec4ca828b12ba0e04077896906960f040c6897502fa05e42fb8803001a04da0c6c5c10702068c0d68079049e212c42691f1230e0634182813d134e0acc4d6434b86b20d5c188c9d3225a25d2077c1ad035e00a418883e9041e0d441a58841134626b443182b305ba269a04ec5ed0ff217bc2f682a512ba0a9c4e784b305462644150827d07820eec077817d12ba06b40d78745013a00346208e6881df17bc2f6899513220f041dd828b035a05fc4ba807906ae093c42981e901de009c620c029026e25a23fcc3410ff23102346c68d139d31061dd83411016058a61dc341048130e615880fc986b0f3409882e5023d30c600286b505aa0afc21cc439058130be3ed8201185747040194c298d66135c002862b0979309e35984d8983f0e2c15383cc8ab706b42ad4c158d0219f41b685a90935302630a8c0388ba136426d85a717ff14e43a147ed883a1fb2406c59f09a6203225ec4bd22f9114e031846308a51d862ae866b0ec11b9618b831d0dc912f61ff84bd09b12ff635a887697e709d40714be5907a440a46bc27911ad2f8630f91ca97bb092c5774bdb830602fa5e9c41504020602253c379094d0fa614d83e8979710ec5804951803e2542569c62315a52d1630f8b4497870f4c63346f98d721be25e0c0251915015e00680f10036015a1e2cc4107892ed61e8800a97532abc628816e973f107c10690b8907f18d441f4b998406300a566c01315992276011889c970b139c7d64b75995e0f72388c63304461c420fac0230c6607d25b9c22d001e075a569c00700122b4a475c8eb11692dc6206911896db098412386810cfe11d40434b1d89ce13947e34b1396262c725b5c78b0d092d968a5892096c7098443a4b61917e22345754b5f86561cb25aec41312152c7686090b5080e2c740f0422189ca242a0facda3050a1cb40fa8245067e08846e64b5b8ef62d6a380c8bf111a13943804b5b84961a123c4c2c50f1121ae435833296b3104c101818096af10345aac7270cc12d4e10e913a96a31ea43d58762969f144c2664b4d8cd23df25a5c88d117e1c025a4c513102d2d1e2fb84f095a718cc5694b458d5e1cd43714b438d5e370a5a0c6bb0c6207324abc4e712ad013e243804e9677139c40f84850af92ce6289919e966706bc0d68fde866f099419b8246965f43bc4624b2d8abe3222594c5cd09412c8616a8372963f091413f8d66963b07ec5e94b1989da245a58ac26708ee1a02332c6670cc92ba63338ae896271a8c34f4b118f161baa587c8bd18392c363339048961741043359050960f01a40328f74960b199c8544b038cce3d22580c6690cce404257fc6671ccd241e16289070dd10546408815095fb13944714afb8cce3ed257cc55f20e12bd63e7816e95e719743b848f7a28a44a447b4af18406133489881e295db17342fd4aeb89ce1c02574d0f112361bfa56cc0631da125464a88ad895cf019c0318eac95cb1abc39a86e895c71cd438d4adf8ac6114a56cd0b717e6086c63181f703ae0a841c591a307992b5628586fe95a72dac10e81d7224e0752568d1a3006d2b3e1c4865c959b447412f87ba95971bac37183231a3d24ae0d7892a9593092c1204ac7858e245a562c279017d2b0e20f8a509583189430e8f82957f06b44954abd835a435a47bc20311ed07b633381ec9577018475846538f92434441e82c50ca52ae6078809e956f22f448e4ab588c22f32559c6271d812ab62738a56954313a42674a9f891e3d3a54cc06909122f5c5854a7f863a1c8a43ec50b11451f3643e87cc94fb189c30e8fba94e718a4312861d20a529a627288c694c3189430e907694af189430e8fd2949f18748054a438c3a189484e4a3b91562f3251cd00d0c3e402a4bbc62912ed28ce0328ed4921f2e944874a1b8c4a187478d4a0d921223f247fc62711fd281e3138efe94031874312901a8aa313b42a849eb8c3a3c4a4ddc6250c3a42924dac05f1e7126be274855180c206b4163855093570184001498b82f226061b08df892ef189c77048df89ce237a4b7c4e709ca3b2232ac6290ca9255e897800308c222fc5b1845c9297187477a41c789ca071a4a3c0610f9102ee3f480ba9213104c8a587cf1211) (ReplayFast.packedGroup 6 0xb046a1917b0536091c0f382e500fa2aa44c689b106d6057407d897c80fb06b40d784b280f3092402081b5019e032c4a6828b1552064c2e4807d05ca0c848da807911521f4c092428b819e17240c9878300fb085c6a1807d04f7160c131c5a108b5079e4a6825d079a0b3417282ba836b09241c881b50383253417a802504fa0b0c15d86152346098a0dac24907220a240c6c2a1048d037e2e285c7133901f610b8d4301d901e68da82c30d7e03b2020c07d138201f403c8041031a037a0c8c3a90799063619d8335129a0b9c0c640df86760cd403e8041129a037c0c6caa91b4e0f3206fc34301be266c0c8837f06fa06320c8c0790632264406f899b051e0c6c4b481a1063a27443d683010566268c19a8341008202a40d7827b01de06d44e983d905de0d4c4ba40df80f20c6415982b900fa08fc0e0407d80f20be406f8343067601f40d681af051a40c206fc07d00f206b40d7819107160e3c179915901bd064603e81910582079c03c894d062e00dc12341e7835a06bc03e807922b20a3417c903080fb0bd403cc04100f201f487a81ee80fb079c8ac807d035a06bc14586bb049240c419d828c851701f403c81e722b20af419d828d05150a4636082be851b1bbc0d781ad206614cc6f6428b80f201f40d681af2062093e35d82be83cf01e403e8041050a0a1c15f8191835a06bc35d86bf0536037e8188ded206501e603e89a7008206b40d780df050a36a46d68079135a46d41b7902b03ce0c7c0c8899083cf037c020894d0f062aa20c8c1ad035e01041428dad058a0c841678969205e3e6c2748ca7099e0d3c45a83e90ff6257408780c51902262407dc13d166501e6020894d066a0d0c03c8143047e0c04167831f132a26441b8829510c60f641ac835713a606444ba40df8082037c18f894d04920cec6e840df934e266c1bb80a9035e2644147830504f6037c42d409d804607c203ec9a7008202a44a681af00fa0b441668aa913360ddc04e827b10b6219c07d8991060a0b720c6c18d131103ee020894d05a20b3455481bf04890276147828d132206fc4ca407d934e0104054894d03ce0aec19d8079013a25a407d885b00fa266c554823f064a0ac203ec94d035e09ec03e828b079906361a489d481f7269c15d8079035e268c18180df90ce0b7204ec9a7057601e419d89a30606079c02080a9129a06bc0d0809d15520f344cd828b04ae09ec4ca82b1036a0d4415783d90f5e273a04ec9a7057601e41a089a30606010405481ad06e221a4432885d10c201f44cd823f132a0ac41a8832705920b2c4e881030d8e25d41b189d280fb0f040d7827b051e0a4c1488991139e257411584c70d5901e61a1833b06f60de44ea89890baa17ea020c0df049e010416881e68083093c4d380df0082063403e894d035e01e44d6839706de03ec16683cd07220e4c640898913aa06743d482df12d20c1c04e82dc85bf1ea40ce89a7135a0dbc0d7830b13a20c2437982df013b2194431884307b202741a783108617152c30282e18d760b0a07dc24f057601e612780df031a01f44a6833b047e0f3416682b104320c944b4807d129a0cec1e680df049e063411f82cd056208a44d18995068206bc314842f01f625740bc897500f2040c75f42b183a60a7630882be849f01f40c6838b129a037c0f4821185ca0f320f4c33504b9079e19a82ba838333b40bb40ef835a0d543638dd3230d037e0e082f50382037c020818d00fa25340d689a703ce32044c4819d06f207a419a823f079a265418083b310d22194431884510a2218407789a306a20f6412782c91af601ac0b3830a81df0c041bc81ad035e0c84191831f12d227444c887ad041e084407780270c7a257421a89ce83d307040f389891902037c03e81e885371aec35f853283d326b44a681ad05860aec30a86bb0d7e14cc4ea81e9079a0d9c1b4897513ae04f47f641e781be01f44a681e705860aec30a81e904c71e0c1e641e9804a468a0f3c0df031a01f44a68341066a2f644cb83cd046a17c42e989d50d5a1a344de41c181be063403e8288832316c424d40df831a06b40d783af06760e441c58283072626b464089891666275409e897511520cbc4eb9032808306340d681af0082257414b8995032207041418f4b01be099c76f41c18082257414d8991031a0a5c4ca823f0322070403e894d035a06bc44083cd04c60aec0f38f4b01be3b7a0e0c31f06320aea0c8c04112ba0a5c1308994808301f44a78191139e0a6414e8995132201040e0825f222a03ea020c18d047e253402081e70506220415d404180fa06b40d7804101f608cc3a3808f064a268c4ba896902063e6a020c94f008244520c8c435129e01f426383cb01f906364cd818d05260a444e7819112b906364cd81e900fa25340d681af031a25741588989016209ec42d83e710ce0b8419a833b079a0c041d989a706320c6c4c889690052083a1d9c30106e306bc16e434d8b9a2b3a177c5b1185a05fa170c99b035e07a40c6895d05622624058827b10b2210c0da8c81034601f44a689ad013a25d4121832f13a61eac1a783d906020b841e6424386d6090a170c99b03d20ac44c481af031a2574058827b10b6219c17782e0865f16c41f6817e85df266c0c6895d0562262405881ad035e0bbc3688f4a8563266c0c6895d05620922170c9a7035e))) (q (ReplayFast.packedGroup 6 0x644149432f835e0a3c4e3897313421b1c4e2832912ce040c7c58fb50ac23eba188c30904ba0b34000854f035e098431490f903a6169c23a821906210c2612e82cd07720c2424d82610c520cbc10c81d28613097435a82cd04c205dc115807c84bb2534184825d13820cd419d83cd04ae0ea4197849b0d6a0b5403e822702ed0cbe000854f035e16b42d4845d0623032c182425d8002153c1a0816304ba16c41fa430b8002153c6408341129a0aec0718247072200da184c26103d225346cd8245054e33941e64305860a41d47f9856320d10c1618285610aba3fc2182caf91ff5032e36084d8811700042a7894d035e41f47fb85610ac641cc83680798d82300a020c63b17fd0006020807906820d0c065800101160c1487c800100f20cec19a894d06120f3412b834300820394869807c86130004065807906860cd41a08041059a0c242d180e50b0618b413090fd05210c26000804100f20d041a180cb01160c1487c430781ca43e2182c5a108ae1612045c001019601e41a1833b066a0d04020894d02a6022c1e682cd05220c64182823f12fd0c16875800081170c1403c800104ae01041a1833501150c166d38000836b0b34173829081bf16842c2408b85460a9c03e80e51b3501f616a862d03a50006065807906860cec1a08041035a06bc06f80011e960664045815300f606d4180807c836b26344e190ff016e1b7c4cf408b811606d2181c2f90e49022e020807906820d0c0658001067606642fc858301160c0668d851f05f2039c158d18b04ab306409141b58196000424f408b81be06bc0d69031008201e412a848506760d04065800103323d2c1a190330656182c03e898d0ece24bc47880490162257c25d849e800306bc0d680790686037c819832b0c16022c13a81b5090a0004818807d00921d9c13dc93511e9000604581b5019a01e419a894d1552000435d82e701f60afa0dac04100f20d04065834302a6022c03c8335129a2aa400081b50561054e13d80ec81170004065807906760cd44a6802107d6036425d8497176a091404582ab186a0402000c1af035a01e41a180df20660d04599832b0002182c0c18153102a24dc3b3830105f201f2180c079065606bc0d6834301be40cc3058341166600040c18153102a24dc3b38303060a0c04073807c860b1e441a18335129a2aa403e86bb01ce0c8c38e4303835e06b403c834301be40cc195860b06822ccc000818302a6205449b87650ef61d9c30a82bf060208fc03e8631163d0c0616281af035a01e41a180df20660cac3058341166600040c18153102a24dc3b2880f0ff60cec19a8041129a091418083cd06460b3c8178f9b185a055c76f816721e61b144bd4301835e06b403c834301be40cc195860b06822ccc000818302a6205449b876700820cd4156825902ae3b7c7cd816712da1a3c4bc42298676253418f81431ba1037e065807906760d044a680df03320bd4142809d03de185412288810de1037e03c833b066a253406f814d84fa0f34077c2e3004a1cbc07d90f481bf01e419d8335129a0bd4012811f06960c9418240cb808217242e1864f045201e402085c50b8e17242e180cb01de17bc1a1894d048a037c0a1814c81bf032c06f82b185ca0a42114c0cb01be0a4403c80410b8a171c19d8335129a08fc4ce82ad0421037e03c80410b8a171c2e180cb0ae203bc2f8834306760cd44a682b3045208fc44082b103e618cc65a80de856325340d681af2052267415683cd06461c7c158422984520912158c07d090e270a114c5ef0082170c03c8229059e032c360870b0b920f0426b83430f420f4c15886270c3618cc6b342b187820cec0da8288845301e402085c50b8e17242e180cb01de17bc1a1833b066a25341e68245028609f40a640ef8d8217bc19d8335129a03bc16682d5079a1c2c12b80170c5e08a40ea40ef8d8217bc19d8335129a0a4413080ef06320f34114c2a3055e2672077c1d30c5a18bc38540cb8196098406582b1059a0c0c11581770bde032c2f6894d00f20d0c02090cd0a020ac41668303064e08a418081910b92171c2f88335035e184435a911d01ca0eb41478993130a271c4d089c912b627140ce87ab07020a5c07742b180f2010406583070b8617242f7833b066a25341e6825721a6201c158430786760cd44a682b306060c64182cdcd21a50c0e314826103a5064619d8335129a0ea41e682e306760cd44a683a9079a0b3487a833b066a25340b680050322184415b90df03ae08fc10c8dd08323253419a833b057e0b340c8418d8d760bdc31a8724819701042e485c30c9e01e41a18341008203b42e185c90b8e17144a6818d0196050c01082e5024d032e22d80d901ae032c4ce418d80f201042e285c30b92171c2f78343029b06b40d78f4b129a123c4e1807d01ce0be440340cb848a006c049830c80f3092406589c100f2063414483af07620e2c161814d057506360c6824885df2294478804885bf00dc43a42dda37e21ba03cc249050609f44a682c9079a0b8c03c82c30c2a1cba165c7931fd50b261328246852b167c278850285270b3417182ba851f0a3c830906309d23eaa147c28f17123eba147c4ed09ce41ca065c07901960922146c4851a110a2e3a985828197032c0dac94d0f062aa401080fb85ca0c8408f40cb84fe0a1c142894d0576) (q (ReplayFast.packedGroup 6 0x33f4050817e807706840cf81a3054a09fc4ee8155033217b43ac4039806a06840d1819d13be00e408b803b034200d40cf819d14b20d840cd8cc7035e0c7418c8a75150629bc0478a71047e024431c86410c7a29e42618a80812306840ce8a8314ea17942ef83a701222a1414988830f961cca048c1a1033e067452c85e90bca0eac1d385b10ce205fc54081150d4a126c48086c3170d023e0d0819d0346277c4b283ab074e0e8c01381b304a2213c1f382150c8229e4035c0430a5100ee0d08035033e067452c83610346277c2f485df07560e9c1d1819b05b2009c03580f101ee02440478c2d198e06bc53d8a7104ea0c6453a837304a629bc429884f036622c41f38d2508ce083c03380b8807305e40d18035033a06844ef819b033e29646dd8249054a29dc2f285df074e0e8c1f6824700760c7418b8319150629bc0bd874b02b22a1414981890c72190431e8a791502010c01c916e82f706740d08a751506067c52c85e50bbe05ec5428883127e45d418786ef0a6505ee1b585b1101505e60d18035033a06844ef819b033e29646dd8a770bd217941d583a7150e0fb4123803b06d60c7418b8319150629d4537817902f616c4338849b15021b0c31e86a5124e1cca0bdc19d03420c7418b8a8505261d443768e1482f306840cf819d14b20dac53b85df07460e743a58159150a1dd44418be7127204e443541598342067c0ce8a5906d617a41d583a3073a16c4338817f150204e431e86a505ba0cca08bc2ab1a5100ee1248247054a0dac1e6403582220c6c0cf819d006a007401d82fb022e25ac00541178b5605e40bd880b06c237ea01dc229042616ac70b8cfc806b045c0d1819d006a00440068047007e08a450a8a17141e262c01d831109aa46640ac8dfa8077068c0ce8a150452004416f85a5184e00ea16fc98119f900ee0d1819d0b5e16945088a1907ae132c6f140358346067401d8a15130e00d20bcc0f7011e331c123403b85be05e408b803b1b020c4201dc3cf00750c461888de31ac613b470243118622355c2748dea862313942738d6c82f305e416fc613222905e60cf81a3033a0c444c0817905be0cbc40585b10dd600748bc42df833e068c0ce831106360b7c1a78cc707d90d3e12c834981ee02820bcc2b3065e0fb40bc432f833e068c0ce831193f225ac01a430b84be09020bcc17923320592184c257044a075216fc2df003a067c0d1819d0612002c4b5809112a90c265da819f033a0bec26084830b5e16b44b590cf0f3e30e433f42fb834606744aa800a85bf0f3c315803ba2fa00ec00542c98d6a0b5421c42bd8b56140a149c1a1033a371c53a426f86ce202a01ac035001508a60d0819f0346067452c803f13f1070623388b310aa094a0d7c3170eb506b635a8617001209ba0b1c4e91b7e43ca0a6c31710ea1dbc8ac409d8f162df43b985c70b3e160204dc2ff004a07da045c6b5058101e603c808b0abe1584844408ba11a158c8404079a00e3ffc2ae8ffc8003253403c86bf068608a40009159154a2aa2000c22900f200042a783430d7e1de44a6808b01360af41c7824722d2092204dc07922b2022c03c80010a9e0d0c35f8779129a0e4c16f408b811601e41d883c11049022e03c8343077d01e6000894d035a022c04d807902c609741498291236a0cec04e81af052606b4000808b0136058c12e91b506760cd40e08079129a053204ec293035a0004045809b02c609748da854f01960a443d080790c66027413e823f1acd0276045809b02c606b4000825d0d82153c26d850b013a01e416481e5052646d419d86350a6607044ce8df712a50b260d68f391eb22a6c7a7429385ea01e212ec1ef1fda3f942ae8fe283df45b42b185612081070603c82f5013601e404e81ef0b9e253412e828304fa009409282930c2a07dc19283cd066a0702149c94d0de20b0c190858684bb026c03c809d03de17c40b181e5132e2674012834b03f20abc31986ac83df06645ec82f50676305c17d409d80f20bd40f78615013a1cb20b1c07904ba18540b1872d05ea027604e86f082c700042a7915b00f2058c5c6849f0ba6193a12ec16300f2079c000854f22b6026c08c8bb30c9d04661e8872d113a0462114c3350591084613e8cb282c700042a7915b0b9601e40f381630c2a084415c81ef171a127a108c0790002153c8ad85cb171a1cb424f41e7867637520b1c94d0002153c22e816322b6172c03c809b0de20844191831706420b0c0f38e03013a42bc0cc8716842301e4108894d079a09f46e8834a84230cd43c182c083cf14fc000854f22b6172c03c809b057e0b0c19d809d0332064204ec285045202720d7c1f3110209120c8c025023d058e360816280f3026c04580010a9e25340d681af166640cc2b18561205201e48154163819633645ff409b8002153c4a68c810322026c185838d01c600dc577409b868200042a78163011606b40d783b1154a1b040718247013611740e09033205615748144191868200042a781631902253415d838d01c6091c150836b0421022e12e83b10782022c1a081e681170974166830901161ad48f5831d057d022e184825d03220b34000854f01160c4413083490632074c1498611048e1d643da832e8693098412e81910622022c18482cd000225341488247219a1d64197c505065d0a4e00b8c768323) (ReplayFast.packedGroup 6 0x36cc381870d13d20dc2386cdb30356069c3a287bb1af21976125865c8e07467c1f48d488ddb2f046d98d7f1b9e467c6ed46e7834a0be40d48c4302451b7e2428c7a810302f42de80808db3450485846a58cf2078234cc66916591a3e0d581a5034e2814509813f14911a3644a891b16fd19ee2898d448cf30b7441e465d840206da2d4c021035606941f585a901a51966860829c8ca7189c34246418bbe1342083cadd14ba041c570463da22e20441b54587835606a42c3460d8c66458a305c4710e5517ee247818e87e30fc426c45f38c6624c22f8c669072d17a6272876a80bb0a2402e45e585ba2f920b8c62102e1178626785df800622fa02ac1ab0352014c02a81fb081a06022eac01d0241173600187688b7f000c38645b199d6147c6704597834a06a42cb40b7835606940d389ff016e27e20f9c21d0c6607ca2cbc2f9023d06fe0fd81bf0b2d16be3948c5a8b5b246c1a745a984ea31722d3c4070b43000c44c4587803a0152197c489080d0bee16e883080530cbc30385f503560694014803d22b608fc1f5849e809713b415540298052092c230806d009606ac0d482fb06de103487788d500b500060008ca88acf00043f645558002196229fc0010f8114ce0008a68888b000422245298002255a278c0011355131e0008ae8896700044a344478002111a24ec0010aa9124600086d8888700043f9443d80022bf221cc0010e0510d60008a98885f00045f443f5800243421f9c00118650fa60008bd687cf00042f943d9800224ea075c00101d50ece00084428757000486b43a7800212421d1c00116550e7600088e2872f0004872437f8002231a0f6c00103d90df6000849c86f300043e1437780020fca1b9c00114990dc600087bc86df00043dc436b800243821b1c00122790d4e00088e6869f000487843118002302a187c00121790ba6000860c853b00045ce40038002000a0c7c0012195029e00080a6810b0004889404b84c200a4197806d049611841e183bd078e0ed40428bb5001a353c67d804b1b6635e2042c01d0051012e0008bbc80530cbc1e88261049611840d581a50622115c13386790cf619cc0c7813905d200a44b0804b010a17d418786c102a502160d581a512c2186c319829d15ee0f7410688870fce0212025c00107860ef41e383b506a633ea014c001031e04e41de83c700da0f442fa83c3076a08cc1a7830f02a63714360861b00522b0c6dc402987aa180c0d58607035218c40258dc108621e4c20a8ba7148200a4555434f831e0f441a781390bea17f41878582869f01b42bb834f1bb60d560008c3c869f00041258c8e810b342c0428d3c85d30984197831100da115c13386790ce6118433d818f02720f442fa830f02a61b041308679065e0f4430d8cc519a619cc33d824b08c206ac0d282e912c20d3c66442e98002334c12583c3035606941e3823319aa0ba466480d704ea08fc32942e980020f5465490d1225e23f416284dd19c61bac174434f800211841a78ce3082629421a7c001069e45ac0fd894503710d3e1ea86030c0e10c20c7c00104960f0c0d581a5034e0ef41e383b5069e063c67d8d7902ba08fc06b835391a2349a0c7c00104960d3c1a98cf9031e2344690418f835606944b0818e861f17d41da8343224a1afc3b9830f05850d4e12581ab034a069c56b815d047e035c1a983c3077a0f1c1da8ba30bc202143f287e70fba20b44438b9f145606e41ee8e011b9e07ec206916a86a7000440f8d1d11a233d21a7ccd115ae338440f8ccc831f35fc668818f1af10cce20a82fa865f0f5430385fd17f50c46133826106220084097c12f22b50c461ea801917690c3e38a865c85d3180c1e1860705d101760d581a500b90bee0008a5085d318c42188a4485bf0f4486742dd80021f22155c001225d0a76209841519c501768c0805d144a02dc507405d8356069402e40ad800202b2149c62316e5094635a8b66842b169c2814213978a06420bcc219059a05e414e81d683d718540f582be841f10743238d6b081106ce2098d108343171c11c419f8c6a1e620cec1f7054607e20c4c65d0f46173411c417f8a7e151426b417b8a7a1f420bcc00521ea07da0b0c4871eb905663118c2482af14e42d4860882ab0e2c1c283b1075e0b5c35a82c2822f0e34092411586d2126a062c199017300840924091803a047a047c43d0b1a1efc436856680d718a40ea403b8c1e19f201cc62f03a900d601a81a1034600e41c6803b07da092412382650542066c1e68319063a01ac0478157062e007408d80531016004410985b10dce135418889ec811f03143cf85f9101501ae15081a1033e068c4ee80c50f3a01aa01dc039006a06840cf81a30076099c048808f13b902460aa898a811f00e401d825b006a06840cf89630682046c05c801b018e002c0cf81a114ca299c021840114c501ae0cf81a114c6046c0b08a670802299201dc039071a00d41d583a7074606840cf819b004e091401d808f018a02444b18a5d01720cdc0d783cd14be0c7418c8a6b14b606cc128884f07ce0854320806b14c502e61c68199003a17c4593800a812303141c68cc705d20a22047c0350bbe0eac1d383a30342067c0cd81a3004e27744f1815506c2331c0d7831d063227944f989e103660944427885107ce250410a88830c7a27d44f885b10cde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42c68a412f834a06a408f82d9005e01542068db3027a20ec48d86ff19de161c006812f1a3104f60d281a9023e0b64036802f00aa10340d581e3220642c40fd827500b6321a097c83d1076246c37f84b31b49042e10581e280db00bc02a840d178236cc0d581a5035233546bf801d0122161c02d859702420b64006800f03f6375c2858cff1b56018416e8831123a06e412588750dfe376a017c055178236cc2fa81ab034a069c2fe81a900da35fc085802d005e27744ef813f027a25c44f789e7082a33fc1a18dc9012e1612085c055078e2f041e18027021608cc0978db300da35fc6d58d5312e233fc0a0802b02061754210414180aa04bc5e08db31afe17d40d581a5034e17f40d48a6f027e04f45468a890686161404b84151b91042e5e08db300da35fc02a840d0356069c3a28cff1aa625c4030841506de37243f187fb0476119423084dd010600ac085406d80da01545e08db30bea06ac30383c7076a06a41f58d21093e0a242478279152e00ac513413b8d762c92097c1ab034e06a44fd802b14b501b602a8db30bea06ac0d281a70bfa06a4036802d040e00bc10289dd13be04fc09e89ef13ce0d0c2c18301159e27dc2e083810f5201540cd841b083204bc0d283011aee1e4c6b9412f82d605a41f2406d804e01542068bc11b6617d41e181ab034a069c30383c7035201b41198745027600ac0a0841507d627a40db81670d4a340c67982750476225c3d2812f0931050602a813b00560f1c5e083c3004e01b411981ab034e1d142068db3082a0fac4f48140836f33d406e8d1c828306a40d381a514b21a941b780b10ff63474698810b09ba119209dc3c717820f0c013806d0466050409d803d068606ac0d383c717820f0c01382330e8a36cc1f589e900aa17d4303812f093216c43478401174a22fc8cf8d49091237f20a0c3eb178236cc2fa85fd0276160c1a18d84827706ac0d387451b660fac4f486790d8206fc2ed406d80da36cc2fa83c3035606940d383bd0bfa0f1c1da813b13f6282c2ea813d027e0b7450e8a21107a0d0c2c18301159e288c0a08dc10f2637120a0c5f50bfa36cc0d581a51416069c4fd813d143a0d0c09f8a210b0606a44f08055081a10540f182d90246134c50f8465020a356209dc055035606940d381a90056296c537813b02821d1409d86a507d602c467981671a39050635283eb145901b6013805517820f0c0d383c7035206c41008233036e01b42ea802b14b6050454645d580da06ac0d389fb028228820dbc20105ba06da1f5c1a503520faa2d8c5f50bfa34e42c08df51a0e122406e868e836f180c2fa81a5035220c441e81e303c20b6413a8245049606dc16280e705221c5a105c4b3107905ce0b982d680bb139c88c40558dce01740d281a900aa0b64091850b08120fa444c405d834a06a402a82d9023e00842d886030bea1c5c002809119922f0469581230a16102444790ef05220b140d581a70baa1d143dd865d1a4d01565e0805d0dce015469580ab87d21bba02ac6e700aa19ec5e0805d1b9e1b041e98027034a06a401088790416048400584850a16063c036806109b211743a480aa80bb015433d81a5035201742858a350246048401086ed1a7208e40368371216a2abc85881e31a7a09d40fd82011a4e188c0eb82b304911bb637686e68ddf226445c45a989ba360202ec0550302080420488990b5236cc0d581a70dde349c3a289e91749015633d85b1016e01742d8867b016e2f040d281a900aa332466a83eb8042206c2d4405587a616c45e081ab034a0ed40d4801d0242142c02a800d0baa34ac6eb887907d6082c242827503da376c1a18cba8bab36cc2d489e90b9901560d481a5003a04842858bc1219e015469540b78c0617d40d281a90a461754670405d834a06a4377850b146a08e40908d81003a33345e08cd50dce019402e8cc505ba059c41e8c9d216202d413a80b680bb2f0405481ab034e0f1c1da809f0f4a1d2402e46ef881222641f486e7978236cc0d281a91afe1b9c668801d0122048416c850b0ddd1b9e33d8db31b1e06940d486e70a16048c0908d8105b2008426e8d210e0620f48a587cf080e12142448d8908b611841ed8d091b051c0e5e08db3220635fa373c6e71b662f046bf86ef8b52051469046e79b662f046bf85a91a42102437388930fd6223c87787db0cf6363c0d281a905b20a4408f82c5000a1c3467c80dd0062077424780bc8b5306940d485a88dcf2f046d98d7f034a06a43738d210b5300848d785a88dcf22648a2888f21de2f046d98d7f0356069c05489e90e8a175c6bc467b8b622f046d986030bea06ac0d281a703521324291871702420b64010801d0cf635fc6688d211b3e144c5bd8181113208048a28d7921621d145e389e9193919ee0d481a50c0617d42d884c90a4604840108bc10dce144c33d8dd70ddb01942478c9c8dcf06a40d286030bea16c426485230242008438b82d91782102444a88992222246c8a287030d7e0d0c8ac88a104ea42c46eb45b19b6606940d486ef05f21aec09180910586142c1a186e7112a44443768cd10b62467c67746ed834a0c0437388990b2e00846d983c3077a0f1c1da86ed172a0fa469c4715840206ea376c1a5060206a417c81230a161aec16183430dce225488886ed111e43bc86088990b2e008400280e7058a) (ReplayFast.packedGroup 6 0xbd4448c865057d0de60318378910f12bc1fd4883858e245c10188911225220603183aa90f3104c6e5486f88260172436c6b10c4a2c42435c203128521a68da807b0e3d219e00285c50b920362432c85b2369218e2b8872290c313e461344fb87c613ec2498d0890bf452c21c485d8e421c741c48aec90b706740fc91a30f3910fe0c782ab087e0eaa42cc4f708351ef63de89168edb13a41638ca6813f027c64980a08eb71acc3b6875a90ab183c30a86e890a318443e4c4130f922492427c49308b50fc631584f90d660fdc1f8917c880b105454a840508aa142c2a783df09ba1352426c5190266049236dc66b0db5212e1e5826e908b1aec0928d050e41210e33584890db5032625d80c890830b14518482d89ca1272413c5c30b092096209875085c7089c0ea417985c605e240dc2cd006d18f603382dc84c7172431e858301da033c131474d80ce19a46f7463d8b922f6205dc05f01ba02ec1b8454980c218f22a2c6bf1015120e33382e887fb15242a285ff0bee0ff424141af86ba06ba2fac6230bea45920ebc38303b2075c18c85968d9b1d3436648158c5e2542408c63115c5203e2ef84cc85030a040f8480b8686201e160872f05851fe66168b151ade2fc23fbc6b909b2135c2b485170835057e2e98ad681ff05940af8361218d032606480fe828f2ddc5f885c508ee00543058627028e14bc2a0875308351fce3948bf905391cbe18b82490e5e091a15ac2b3056a2c6a3f6c2f106760aea05ac0b503c11f9e130806b048e09140ec90c505461e723f2c6890c891f6e2098b808f971844307851f0e411f262858bb707bd1f0e2438c4d08710c5609283150e411f068a587cf16ea101a3dcc6110af21ee426d47bf8d9e1ef641083108f7719ac1ec47b98c2215e402084d8816b02d401847b789123daa3d6c06106c51eae26b8569095d1c8e11c804101950c06391918906011e9615d8465048d1e8e1608aa5006d0d1635f8345029a141a2cec2a5229d0d6e18c83cc84670c94119433d867a1de41c782c282eb16741ad81748f3f01a40308ec28a971174439427787fe09dc1fb44c38a76106a014c02904a10abe19383cc82130abc32b84c2820b019c1cb410382062a3c0828bc8820704240818a928127130404943298a960ca4302451b8d72146c26d479d86ba0e141e647998c660bd430f86b5035a186a3c7cd090c4e2f4424c860a886f12dc21b477588e6161a3b7c65916f5180e27c86028ed701844da4769987e0d3a3adc4d30dd5173e2e780908ea319642034749853a43042238441080d1d1e20a8c2e8e8b12041ff47438cb21022399d1e70379045e08b819886270c4c1018732811f16d4251808e8e5f0e2c01b43bd8242049c2a283bc85630acc15847238602147c135815b04710f1e01083c68e2f17242e782388e1b199c64142ef8cce122c17784548e07108c1fd46ef89ae1fdc26d46ed8d661b9e27c84bc839f0f4c0e746db8aba0e5a347c41307b512f625e84d6859308248bb402980520b2233dc029186106b601481ac897b00a425e465d80522b420abc02902ad18260148c1e808300a4020460780521d0a301c029185117f60148c08829b00a40a641af805206ba2fac02915a516de01485b684e700a413944fb805213ea0b6c02902d9050e014814284d300a4134426d805209b21d0c0290741176e0148aa88bab00a46e845b18052434a2cbc0291b99161e01488ca806f00a401b4573805215ca257c029095d16060148806893300a466544658052220220dc0290c110f3601483cc8833019c00142ed8db6150c18a872305da0492170c2ad098509ae17c82e08127024c080403984d60abc01c440187c20fae86d831081fb03f43cf8d28878f064c5fb83c382420ef618d813687030f3c1c043b5891246a21c0c62b1685081e11f8680840b18bc5c141bf80220b7a085c3cf021506de313916083570f3c65641a98c6a32b20acc00f02b1069e0c781a58a1608e20cdc62516d505ce1f388ab02d7121c65241698cd6158c1bc4141890a0e5a09fc4cf080e1374525413d84ea1a92097c4131939048e23182aa823b1adc390410b8c4e186a035c26100d502de2388ce8812f0b7447e406d80c60b7202ac6bf007b0d0c161402f868646d2014c02f1b6617d40d285fd035200a417c83010b2e1aec091809105863384010850b19a20d0c664858319de158489a8485091204ba014cdb300520d0c01e805500da17d42fe83d107a61602036cbc122b20f1c1da800b00420a2202ac06d005e00a402a834311520b646a182c510ea456412581cb04ea28f466940558686350c02a840d07860ef42c3800f02e64562014c02f00aa10340d281a9021628d409181210b0e0b640108cef1992025c0148ccc812f01542068a350b0e00bc0d481a5024200846648ceb1b6633440d58239016e15845cd851316de02cc5294029805e36cc02a840d0b0e3344032806d0bea17f42a7858505ba20f48588275048a092419580290c7a3312014c1ab034e027c04b802919ad042e0178db30c0617d40d581a70a16042c0028021003a04742918cc919a233bc14891b500ca0b141958ccd027a33143a287bb19a6092c1fa413d9992019431e818f0a9e158c242812fa2b63372085c50b00da00bc02a840d1b6606ac0d281a9023e0b640978d9f19d6161c02d800d03f6)) (q (ReplayFast.packedGroup 6 0x3c7a058c61d0c4e3c0404086c3016227ac27284ef0e0212144c08c530402144c7148f1d05f20c52058c61d0b6e3c7c33385bd1d8d029e05880a7129503d639c82d6814f0b6430882bf058a0204361861d0c4e3c0409680f51b02137429580a71c5103d628e85190a16184416c82c3057e0bf430e8ed70c4e3c04162835d0d8606c430888570a563444714840d003a0b5c4b5831f01f6016c8c4843f01ea031c034841b1e16336422d48578c3a189c78084ed1d8d10fe155818f087e1184242845b1e1504b630e86271e0227ac16c80810d86184415f82c509ca14ac7148315025a3b1a402c32305ad0c56308860f0a16144c78e801d062902c616c80b10c220b0c1a18efb0c4e3bbc20982fd1da21f1c77887cd8f82120a3e3c0690b7719ac55e40b185b2184410185bb0f0e20ac0584787a16a078441490c10826227420345bb85b2166e10186110c4e0b0c15f82c5037643bc18883430a49164e4668ab716fd14963338f068257223444c8413080e10246008a9507be16ec251812b0b2614943e6453580ce12242d3446790f23af2096c4e5058e22b42219119119a07fc10084a9116a1fec8778821021e04343aa8b910b360d5c29a812d100a1f1c42b8787093a119a2dec29d06a642d489490b10b7a1d5244ec6910c89204e44c8850901f18943138f028fc70f4c5bc46df8a260ba445e919e89d7144c274880e8997144c460444f85fa3b5a0a7c6130c22183c30e8c231dcd029e408870a810713ac20883de8103029c56080811486019c001814f14361764041897c829f020452188ff08c6020452180a71582019c47f8489074e0aac001814f115626ec265844e829f019c30883a717720aaa053c081148623fc3098611014e25f45458a1b08c6018c00182ab14ae22ac26e84e7137613642a780db8cd2114a059c2d90163315c0dd40a79242020e47f84150102290c44c888d152a0d4a040c8ff010222744c4408194021b7c4c3889d111a226447f86130c2202045608a8b0036286c52b816706c60dbc40987e301061214205850b014e15242a7845d09b6118446c89ba814f18440534083a2b6116c2a78461029e020c0c180da81032804058808114ad029e19588068103227444c86df130e0dbc1b887e30fd242d4059840b0a1600742ec8a1b02ce020405390b1017e0b6489c40b3930e0dbc3f1836310261b7c242915b08b6153c23080b30bb2286a059c167029e02cc04140b192ea2982053c2750162092419580a68dbf227444688ff12fa1b7c4c289ba8dbf261c44e888d113223fc308841506660f7c23084dd08b61b7c26b498d906220f42eb497f86de0dc487790b512fd261e44e888d113223fc309898d140201940308ac114362a2c4c3897c931b227447f89898f7226ec5b08a56930f10541ee8caf10f5261620a8aad07bd25ee2a7854892f300345da42fb85f628aa44eca732252451444e8a6112f2175c4be497992f62b043098a8b1436000c0308978913b25ec44e8ac093034514894861112ff06ec62c81e292fb189430e8e9c92f7000c032897985fa28024bac02505ea25ca490d145225229cc44e85d714c10bf630887d905f90f6e8a587cf12420f6a4b9c6110c1e25264a482be92e30c7c3ce496d864204da06bc319063e0a42049c2450126035a4b5c61106360c8415f4969883e42e22d6c7290b5a1bea3bbc6bf05861ddc1608369062e0f324b1cb8d12c611724b3c49508352596146840692c711d420d429780d22552037c06f052e47e24b0cf3b00d23d724afc66b0755110e63088d3146d0c9619291a488331064221495d8972116a4adc79d048d2566334895791ee0d4a4aac2dd0871254e2af8aa092a30e1c068494f80d20b724a6c56908350e3e3938662809b1cd41408721071e01324a4c85b0585077e20e82091052077a4a3c5a51bcd251615082a510052506209868f17721022434c20d0375027604e833e84ab095414841698cd221a2083c06902d1040e081810685df019c17747a18f42230a49fc06915bd0c0e35d8302867b1afc19e41098c5e0422426c6130015204600e884c85031abc408402380460a0240ac01110291f9e31487e692770e845da49398c4e441201cc0170071090e19a82428613003c1844937801e2542493c61f15c91d5e2d1875684e318cc5f74109853e1204138895902121a023d0c0170c5e14bc3d0868484ab00740108d812312095248ec02505ea0492489c6bf067a2bca480c53d083523f65a08fbe88d711ac1d64875854a43a2436c4e70aa906662e4838702b60662358c385006d0cfe43688750d6218943c586e306460cfa3b9c2ad0d590cfe1b2825b079a0cfc3b98249072600da47ac6a90799239e24786670cb2102a471c2f904d6147c1bac07b06e9219637c82f70c6a2192434c487129227321bac2910d8208e46c088690e4a18c41ba47a3805e05342ee42fd8682038c3d1824685d70bf417583cc91ab0b3c16983cc91a311c4313860b0a820ffa465c6b909b51db63b68b5b19421d52463c413085e2d941744269882a121c2d34225879a09a411281d0917318a456648b388c6442a3a8c41d0ea122c635d88a58682201a450c88d2252221485a81e30376210616c88409067018c231837285c3226c4198c6083371e2c31583fb03360b8433e46ed8c561bb244bd027082640b244ac0250d82) (q (ReplayFast.packedGroup 6 0x403c285900913560404807850b20120b6414888510976404458087930e860a7414c840d11e207ec0ee87b10d3912ee3d5900886274024360863903130f4c527861a82034024359861f133a18c480781011ffa13e44ec81891fc6005c25e41899cba0804804850b0312078c41d891b0dfe1e04808418989f2032c2a782d9134504064ce863103123f8c285867b05aa00a4128829300260b6408d8e5d028a105479f81810db207ec13a807d01a2036425d81008313403c28589a7193640243598313098e404419e81890ef10c4e807850b134e13746888411081e326c80486c31b0e362c16c8291236a1b84195851d1226404458082e906ee0df414c8b3122961634189840b125212343eb49a7a012269c16c89ab898e1e8c80849a78196153c4d1d1b506560ddc4d0c02f2021267630f899d2011267e0fd8b56933b1acc40c46fd96aa1bf24cdc16f18a232524cac8831f1d264e36083d310ed2646355866291231b0444849898e322f8a3adc62b09f2218420186eb0b861d6c2d18584930f40241e991d483af0a440eb8216930b0f445bc468f887618947f48fed0cd61a3c7f2825d08791a3e335882505d21f3c14e90c10c222504220895e899f0ba43e7834f222213941bf84cf0d1e2094286808e93032a2c767497d8a161d0a4bbd0cf1e71216e42d82be9203170c48044c38b86130a4b3c4871065256e8cd81648ba31744250494d9e8e12248074117822e0482465c6b909b20104465494b883a44fc64a493392e632b2383c3410e0d1c9638d8a7f0e4924b668480cf02b924862cc83e48c0f1a1430386828fef1ae43fb857109b1221e25c8d088c0f18746b744af8c5613e420184af07ed029600a80a486db189c49c8bd106da1a0225bc4f7096e181c451809f0976116a303c4f309ee181c11c44b78af21ee411c88871545125e1fc83ff096e125a488c42307ed23fe24989668cfb1a0433e836d86da0392475cb351a1117ce28e8021032e0ef22a5c6c10be515062a0853b1b0111662b4854b08b11e8613087a087870f0c09343c980420f2206ac02101a9165e360859691b31b0440348cd8a821402451c4f30d15227626d84d50d661c623bcc3430ef103fe23980fe80b3007402c48598a722162435c0151769215e0098bb48b2f165c40345b1883618ec3fb459781ae0cd419d85970b611b8e2d186e290a718ac3598acb0b46218223fc4f708fd21461918932884b11e421280110e55203e2bc87228fdf005c3f347cb86fe24b43b747c7879e31d23d5c2d9005d1e1e13088c28f0313e419f456b8d7a13dc2b584d88ae7189c1d2836908f21c0a070c4ed01c20c421b4c6bd083615cc28e84da856b1e04017836905691d4e5e690dd13991c1e0c98c1302ba0aec1b391988d9f15e42fe46cd91d6133a364c4e71f311a36161835d057d1a2e2b8894c8d1311d4236841a8c870fac1ee45bd89da1002281c2090c890b8e17183cc872b11c44688bd107fe1d4c27d850282eb0e5452a8174842b45f410a83fa855f0aa415745a986760f3227fc5131145125e308859b092e13fc3d584d88b37184470644ff8c76150420d428784fe0a1c01b895a89df019475644e380d2019c754446784060a6213ec27d066a0f3221fc4e509fe23320a7c0350c4a184c308860f184604b47728467029e144c77582f904d6039c390835d1009053e01a8977087e184c3078611184604b477284e516ba053a233c03512ee10fc309860f0c22308c0968ee509ca053c2858b5c85db05ec38e412d806a184c3078611184618742338eeb0602346c28f812d00420bb2233c03512ee184c3078611184610fc27182d908ce13b475e4467806a184415f82c5087e25dc0a7891708ce2442271c035087e25dc0a784df0a1616a4309860f0c22308c01a8977029e104c21f84df0a16138c3e18ee289c710fc01a814f0e5225dc7058eed1d7a21e444288890f9e47b441b82e90d9a1bea26fc68d1249134e28581b288cf1f3c233444f841205bc3c38884887f00d431286130c22183c6118ee886a344a48a28350882f221444690b522520d46308820301660eda18ac68b0c890a66188835321de094e8a281bb03c60b1416c8290841f19ac1a9418d90d2062e0c58922825700445da40b187be142c2d4403592ea00d2053c20d041d01ee269807b031900d601a80a70162189c3128ef702563bcc77784131dee18443078ebf09da21e4163888511121ccc860883704962c643678ef90e4e24942858d810e361c6412287a30e0d04b617c87ca82573bbc27281c7111a222440091110256007475f82c7196228dc0868ef90a1604a43f7412b9dde104c27286390362388c11b8433041a45dc5c782f91df103ee19a8cb3079900d605880a7076e20f48a587cf006a214405880a7076e20d48778203101e31845594035814e02c407d8a070162029c43582c5006a2bc4289862701ce3c1201ac0b1014e0edc85a829d101e21ac41a87f5107a452c10186c90c8600d4344840a806b029c0588b99076e20d43fa820310d6203c364864305321ebc323841d082e137c27183510a1e166c12988530fae00d466140fb876e20d43fa90ef107a1f3c8a282030c4a104c0dd83df0c8a191c3d786c91a1e04ac1a940b1814e02044a5861d0c4e3c040588f0b01f627ac27287c5089d03ee30e80b11e16187422787a30f8e) (ReplayFast.packedGroup 6 0x402c43c81b3111a142c00e88bb024905d60ac822d0d6206344cc81dd131d03d60118ffd1fc608bc80684e51f1e0b1c29b900b0c6205d428586bb05f2093c34680f50e4105d601184e5058e14dc8058175044108be17c80231f1e139c35786c3049e0b0c1628537201628e431887350e421c74285838911aa08bc5b8866082eb10341cc408fa01e078c7fe802306ea403404781750b72402a0bac023201a139480782931f1e0b142898cb109d6155445688b50ff620840878b9100ea199c0ba408f86ea40348078fe3011e008c7fe8fe320163fc42728994811f3ff41ba900d201e3e3c01181c50822144c31c84e51b0e362c456855518a6293c230876d0cce023a1ccc63900460b1c221843f03f6293c5aa4387801e00a21bad00f1ffa008c7c784e702f215520f1c1e31ffa3fc41ba900d05f2397401184e5070e113c80543879cba0e1c7f1802309ca1aec31884151216142c0c6800910890e1e17c82010046093c16285e886eb078c7fe837505aa039a1bac2f91fe239747f18023049e0b147c784e70a55078e72e8ff103c6403a1a6c513082a242c189c4e71f1d078e7fe802303c60c4c7f1802304a20b647c784e71752402c17282d5011609441c1834d00fa0d7c12b83cc869b089c0f483cc8627008c01781e3a01a070e20a81c4805f00bc0bcc6b500461324580809d86860272017c201053a0c4485a90ef03c6210438a4023804600bc80483d318e100be804802f03e605e20c6c623164905e601790091b02008c80781c320160c4c806818d1fe205e45fa891c831b397420e818d0b5d0c4e36081cf85aa05da0e1d0090d82008c2fa8ff1201200bc6c0802309ba39747c7818d039e40340e18ffd002e08e42cf857317c617241d083bc8387105444d82b107de221434b81c285630fac44d41cf8046402416a867b005e08e46c083bd0e2e17745f1418b8b920ef203dc01d0249008e0118fe3005e40246c0823900f63fc4158900d056a0b640e7900b04060edc41a90ef0315073e80480230d72073c5018ffc839f008c3189009005e0ac46c0823907aa1c640e78be2856b08e41ba91b485634024011802f1b0208e403d8ff109ba3f8c2018ffd0fc60c4a0f9c8e3047101ee17b807b2369008e0f9900f1fc640241e982b51cba008c5d68ffc8047403c011900d201200bc6c084dd0d820ac4805841307be222441b8917058a1bc2158c2b120110ad6011900d201200bc6c084dd056a3ff47c782c7069a402c2b28868869b152c80442b580464034804802f1b0213743a7900b056318cc44a4023a01200bc6c084f505620bd400f9009005e100c7fe8d8109ba1c4414891b520160b141678413193e0f7c0fd888503e243043ce919700463cfa158d009005e1b0448e896d0de107ce7f18ff103e60ac47fe8011056a07ca158cff105620f5401790090472360438c87a317c50ac6804802f1b0213742018ffd05620c4e8058203082622841ef42b183e60ac4804802f1b0208e42cf86c1003a0ad43d190110dde161438685c91e7e048401f80d2856b40241e99114856340240178d8109ea08e42cf82d9052246d436e82b1070e1c5c46a841b045e10ac4c841f39cba08040c681e3107a20d43e790ef005e40246c084dd0cda3ff427c82b4831b00bc80482d904aa36041488c190249040600886ec805f00bc17a8100831318e4527418197262cf40dd4101805e142c80486c1052246d4162810102f209448068f8f0302402c0c48ffd0c5e005c25e84dd031a3974491888f1042245c2c6418d8436007c1cd86b103e106262858413115e21e20c0c1f30d620e62080d00905220b14017850b07a63f8c0808ffd0302402c0c68bad1cb906068048633112200144c341019fc6402414882c5005e142c080900d0302402c0c68e5d003e2194807872906fa26820c0d0090d8200bc31c863303124022080d00905220b148da802f0a160404805818d1cba007c4b988652016104c80486c1069a060426e8c9b0dc20f7c3b887cf16020ba20c0c6c101962b2c2e185a322e504060178633133900be080802f20163fc428590090302163215ad00d031731847c74181a0121b040c58fe3030200a480684df16fe3ff448a862f104212f40eb84dd1231060600780171cba3ff420f82090301062e80486c104062d641db81811ffa20ec20e891b1cba2dfc008900d0c561b9a080d0090b1a00bc80590091fe20b640c58251201a1b04285829102023ff43178017097a13741628917121a14740ef8859084a39720c5c50b1fe200bc80582d920120a440808ffd07a63f8c101818b201a3e3c630882b218242d44918c371cba308479f418ba0120a4416286c10c5613e425e80110376062c72e4101858a249444790ef21b624147f18251201a21e47c7402f9fe20c4c7fe802f0c42040428590090d821b6431882b5002e12f4804851d0ef10ad68079009098e404415a85dc805f0b6480486c10d1a1884080851d005e005c25e877990b2108c23c823a805f40241488fe305ae035c190802f1cba10a40088058805f402414882c5040206ec8778311005e2c0236cd00909771b0449843139fe212ec189458d8a3e403a25dc50b201212ec2c686311356403a25dd0090202403428583d31f1e13b468884bb082a404472e88e7001e433c79f458da0121b04311881886273fc47f183130c62)))) (q (q (ReplayFast.packedGroup 6 0xe06360810a86f313e4201886110a6209a043c48108fe099c1f680870d090dd61a9912918c23e5a196ce6106270d4c89482010166008a17fc0070d7e042a155c6bd021508b63108bc2800f007c2a28007200a401c33582ab000e3fbc2a29007003e19ac7f08fff045a4004101820f18e644a416c88c5052108b60e18ffe800f007c003822d02950aae2898b0f05d108b62a28007003e088e02782188443137424e421b8a26307210ccf9903c7139c08e41c98de61bdc5dd860117610606264801f04ba3fb4335834f22222a447c440078a8a001c7f58181202d071e2098749085d06de1e9818915163b6a0c0c01f204a19ac7fc81c308ce4072003c545003e001c7ef8ffb1fe619ac1e981811fea083c14e83110fc24304209842f065e118c79d8ed1151639647c5820d1855060600381c31fe501661e98a8b03123b42003c545003e001c16c8059203219ac1079145038d01662a2801f00b2070c16c801f030219ac80f81b7107a104c2c84181803e0b6414e90b507a61b040c4861b025a2ac4616405983863f9c20987c2800f151400f800700b23f948099019041e44a448282c5146240541638f9080b3016400f81c90cd6407c209820307a60a4436082c510ee060481141c986a644a41e982910d820b1430d8189120a1c5401a85d91cc107161db8e6080b3007c7f383d30d821a3c30d40078a8a007c0e281c3203219ac1079129228a001c02c41c7a16209d42438c2d0391016617490e3053a43047a08489076a20cc43d84611daa397c13386871859001e01085d71cbe071c0038619058603d4098823100b204942e79192838f2f8454590151f22071c76a41c990663b520d6c1ad1ccd071e2318848838b3f940e1c3d3039106de1db901e835b121c0f641a58a9e06920c4c46306f22efc5984179858a19d20bac4e5023905361a1814d058105be26e854f019505b619f9020829704742738f96823b11141d982ab08963632053c513014d03a6289853e814f21fc14e409b9e863b5c5458e60807b080c639402f920a3e4a011c20118e5007e011802f01d2007c01e860f0c6618d4805900f0a262c041d4826118c6359c72e878b083a248c8068175111e07ec86d8205038e3ff201ec03d05ea00ba01ec01f005e052c01e809b1ffa0f3c31791608137007c01780e9007a052c35b85f52016008c20980a7201a139404d81fb043639740b783ef110a20a43f240a7803e00f44dc80090296007c017833902d900f60a5801f007a3ff41e7862f224900f6011900f007a0864805403d803e00bc0128b52803f00bc17a811d079e00bc0a581b70296007c30a803c803f05e480681ad2016403c3948fe3005e008c28980a71cba007c0c441ad823a00bc319893d029506260fb81fb03c5052e58080e8823b062408e814b005d062608e802f05ee04740178635031200245d04189823a00bc31a81ad126504760118ffd005e403c08e82d906ea40342728513038a070c5a78593081a397445b900b044606248f686330df904767fe802f004604740bc900d038a070c2098e5d0446402a10cc513043105e60bc80e8843b047c87b8124823b00bc011811d201a07140e184131cba1c44805411d8046144c08e900b043321bc7c7411d805e18cc0fb800917c103a6017832d05fe0e04017822d04420cb431a88151cba0c4c0fd821d0432402c20e831105d21fd48a586470c8a248c39386a30a1603a438f811d072618bc1368d7d11850c4e017831306590e06017822d07020cb6196900e869b10743b7432d8046088411680170a2618bc3e5422d9ffa00bc11686350442008c196900d09ca0c4486d809b0436087472e816f20150cb6110822d065a402c01786350c5a24dc72e841507b20d4c28587e10136009417f812503f617aa196c02f0c6a087404d422d8046403c1108513045a0f64805422d805e008c196834d1cb90886017822d0442052e35d863502950886017822d070208821ccc3cf17410b860088398845b0b848068023045a403a170c023201e0884315851305c2402c174914b1246397400887ca8733144c3e542e1844200bc31982e0871318ac1e791ca85c30f3c5f042219fc63ff4110802f00460e240fd8399201a13942ad900b044639741708f8e87371aec17b894887331894357838903f60e64805841306a60c4462a91290fea137448381ba87330e240fd802f0446397420a835318aa44a426e81bb058a249a1c4c02f062718d404d422f881a1d0a110cfe30046403c110900d045b0d3c8888cb11f1d08861109011045a3974011822f20160c4c2ad422f805e008c38882d90a26131a116c2212022008c289848322962382110c023067e13742aa408f8f0e01ac13086571af900be04787ef011e1f1c01741ab8266085205ac6210c6206aa017cfe31cba3fc4100802f011e0f3c35d80e7058a280c8058869083a20ac86087dd216a351c86a8407016a3cfa0f1c4431f1d05d67078b7a805f00bc3e3808e805f05d4017418d8a261074707892282eb1fbc047402f9fe2397480780231fc608047c78143201a00bc7f8414389d20b1c6308443128620bc37a870481f70a1c12440f582860cec07d40a78a26029a047cff103c6023c7fe80231f1e139c07a800f099200a42828175003a0be44d2800a82eb008c0078029201a1aec27382d9049e0b0c16282cd02ea) (ReplayFast.packedGroup 6 0xc8c19d827d0baa067a028c1f51fd500be7a4804f1e81001e0f9802f000e01641a3802512ea0bd40fc81f7033a0a0c10e832504fa08f41e68b23002201440d541f59fda013c7f241f3800e009411a82f503f207dc0e1c28304fa1e920d4c60516120c8c15f417ba296438c255416d8a260e9a0a1c50b0a9e05a2082c02507350156163875e805f015401780070d760bdc082824f0d1a00d43128804820b0e6c00481a880ab00bc02a8006805f00bc264801f0286041480285130a8a01e480384d10cd644441a74105803e001c0b68223204a19ac2ae8347003e3d1c4a6810482db001c00f817b0cd2007c0b6901d0756019c0fa8f4682db36846ce874b0ab6133c26e816c82f719a428982e9229622f41a384ff099a14cc26e833f1e89050e0178007003e3f847f58143009e3fb20a1c1f30a26178c2668fe7116e07d486084ff1e7100be003801f005e050c7ff8fe502f6404c2098535107e3d020bdc17b003e406441f8f4100ce16ea0bdc6b722c6002419c8211073e0f34175875c8287070c017814302f509c61f7840709ba224c26c88a7136505ee1e9800705ee1be415a803517fa05ea117d0c110f5070e0038055005d06260c78a9d072d050e170802e80ab0bdc02a402f800e007c01780590286404c80c866b05d2452c7ff8413065e0d1c7a041438d7e009417a885b077d016644a8006805f001c00f85450386405c7ff90190cd60ba48a5848703da20cc43d827504e230b470f4007803e001c017822f00b206247fd83991fee1574335814283130164017800703123fca02cc01f005e08bc7fd8fdf000e0a0402c8fef0cd60cc42ad40599fde007c7fd866b1fe61ae41ba8ff708260a74860832f00b23cea1bac3d317410a060178fef003e08bc7fd866b000e0a042ae8375087a3fda1bac3751fe90d4624386da8663139c7c54281805e3fd400382e11fe508be117800680b3104c14e83110ab6016441490ef0b1e3962056c4c9003e3fb412e8487093a02b43e184dd08c2292a10cc5c70e4907261de801e805f001c01786bb0215062635c810a83033d240c48e66806b1aec42e82c2805f08642a28007003e00bc7f09007200219ac101831121de2314073402f800e1aec10c80350a8a007c01783310cd6157413581c906561e443b4402f843200d40038545003e0604140866b0aba0c441a790ef22222a4407382c5005d0a0680f82030826228436483de8433151401a84c9000e007c10c8079200e19ac140835120050a06140900686a303ac7c642198a8a00d4003801f04320cc400f855d0cd60ba445e8a9106a1086610c82818cd60ba418788bd22a2127460e84dd0a162d14140877b0f221d821bac73505db1aec1764351887a3e52198c17520450bfe2ef90e6838f019c4214035806a001c2a28fe1038e4004101801f200e19ac1a98c7322520b64462824e838f0b847ff41a5890e20920c6cba5147506265458edc810b069422a40358a8a001c00f8085006a4064809866b038d00d62a28007003e0f4c35c861b05fe007c0c4866b0069062680f8351031900d635c83d306260a641748189040600d4730830395160ed217fc68f1fcd0216170808485db09ac17c885c85c30f4c19842ab80460a72117c6b7101508b616280e680af0f1402b41f389ba139419f8fe88393039c17c82ed0605063620b881282e3147c0f940858c3a19a4243829d1066008c2ca8ed4804723c45894007803e001c01180851fe60bfc7fd83050cd60e247fb814381d63e2a042c023010a3f7c00382ab0286396400881711fee3fd47fc801f1ff619ac3608f8b058e1ef426e86270979050e0a18ff702e318ac0b84143803e3fd47fd820f225208346308f8a810b008c7fc8007003e02147f9893d009e3fea042c023000e02140a14171803e3fec33580df081a1d0c285840282873fec00f866b05d2083c001863d00c625840608ed0810b08b40034023803e0bfc0a190250cd63fac00383892042008c80e820306e9008e00f866b02e2405c0c6855d0cd608041a9834f004644a449a82d903760b1415d832b010a1d920b8cf97058e0714732842913b213741a987bf22521c9c0b881ba838b1b04189418d9cca276426e855882870bfc11784c901da0e4c00383cf003e0b841c4818d028619ac107855d053a45148f68c75046e398c0e28e610a26080c0e48c4e8287407c1018142831b009c1008237031a19ac107855d004644a416c81bb058a07243b4832b05750636811818d203d0b86117839305fe001c00f83b307020b84335855d08220edc731441184422762170c621003e399c81189d90a2613747cc82e109d611246294381809e0e021dbc0eb1c850e061008143a046050c7cc42e185c2399a117c393000e0bfc11783b3003e0e0480c9013202a083c10183b6877b004417483cf219e0ed631e8f4287670e2400340338fbe00ca06fc4f907e2100c1fb85c301bd08be00f83b30cd608bc25d820f2252405417490e3053a430431083cf076a397c0088410876b08041da422f8766007c3358621079e1ad411783bd1cbe004414e82e92182438c208c4ab219e3d021dec66b062508be35a801f0cd6188427c88610806170c285858519b208bc1fb43b7a2520ed66308f90876712ec80c439385fe001c00f8fed0726157433583891fd203ac7c443a98a2619021c9c0071fca)) (q (ReplayFast.packedGroup 6 0x18c4026414d802a053206fc62b01bd021e3088086896f005425b436d88e20db219ec33d0eed12f61dd8944872b18445b641578bda055a141c627072909f6141827c81ff15e407f439b8c6a0e6a237c4710ca5116623784588977018c27144ab8cd624fa082c635020912a61518970893313a43b644838d8222920abc5a302ae032a233c1931bfe46720fac1f51d8102560c98dff02ba02548ce445580c62552227cf0b15163a32225cd4706e106360348ba511f622643348487031a27341cb85a7095216cc2ab85270a2a1ebc3d4869a8893121c89b4445890e10e62af842980d20e5a155c669090e0aaa212c66912cd0b8631882e088470f3c610441780c23bf2208c661081a1cca1fdc0f104ce200a1f7c2dd13190efe14f8481077d0f1613a8bce877f108c6674389881a0e221dec2a105120e444ad43b7890e17c21dac0690767000c45584870d310e7e245866923510e6620a80030b9a22342858bb70cd909c6243866904e10da600886bd0c4e10942b584bd09e60da21c9c50b05b2462a1c7c7e917b505ee0bd82e8871318c45cb43818b3a02821bac25907990dce31383f6868718841fb43398abe10d207bc0f710050cc624782790045058e1638162813b1afc04e432f8686350a196c06900ca2aea181d15506dd0bde7a88279091e252c0a58e6e85df44cc54842eb995e169a165c20912d10ad603080651d550a0617488bd2296144c2f3424f882a1f0211ec09b1cdd08d61048e6e8157104c055421f9d2e2de474c420f8d4e127a0faca8b1c9107ce4118aa083bb452c45e813e8393000c45f8899027f189c2388bd11a12153c242813e838b2f44684854f090a44da0dbc32b0a9106b61f484ca833701840328eb4830300542398c7d08ba188424c83fa829700443c740ad840219e461b409b803a25e2028c065012d00be0a58051000e183c00f8669005e121c04d80ad0aba013c0cd84392296438c45e8407089a439c412840d08c213741fb8180815b3fec31a80e92049026e017801f0cd2052c02880070c2e02b44ab901f0cd20a741888351216a43bc03380630bae026a0d5c063072d02b60288007003e121c01786690296183c7f38825015a3f820d2c27905dd00be00f86690296029c02880070c1e3f948099019090e06947f98635202e0ba43c9875103da0c3c8a590e31cbe09d446e91510d361a8c6168ed500c620cc1b98fff08c2004401d84ab0ef600bc5af8762834b2564809419b9fea18d480e41819fde18d4802414d8902066a0a5c14d000d029e05387a3003e001c5e58635036e185c0c082e908ce052c0ce81ab1fdd06063d1801f000e2f2c0db8617034a3f84174819d0c7a395c6108f38814f007c00387a3179606dc053861705d206040a59005033a07ca0c0c1c5036e029c3d18051000e007c188830f053a43bc41088a72182052c0e48379035a067430a860f053a430418788a70622208487786170302390c6308e62835b1e8c0288379014e06dc003801f041a07ec30a860f0c2e18dc0d68181802212f426e84ab219e06020d6c1ad04ea0d2a0e4c615200e3fbc24381ed04ea1bc43c4834a838b1e8c0db80a70406007c5e58298814f1e8c7f68feb003e19ac0db8051000e18540538fdf0596121c0d28fe106f23fa42d6819d03da0b6472b827505221a3410f82d6814f1e8c7f68feb003e19ac0db80070c2e185430780a71fc20c3c174829d114e452c0ef8e57002212ac4bb40a78cd62094174829d0912452c3e781df1e72029c4c08e56836f014400381c50c6a3fd40db9001003e1e8c80f866b1fce18540e4832c838b01440e28ff5003e121c80e81b720023e4c3d1901f1fce0de480d820f03da44a413a8c6103f60d2a0e2c05103b618dc00341b780a21e8c0038617003e121c80f866b053a20cc8608ed7080e1f6c18182e8835718f472c8c211e75067620e87c2828719a40a141819e4e2b1c7a2414b88261854174855b2296137426b850b137d029e231894080a3001c00f86330c6206040288ff901d23fca028c0070c62060400f861500a205345e580a7204a405c0a5900508220c4c73240a78c6206ac0ce8bcb014e2f2c30a80510c2e40640db8f4106220a7487790b50bae308472f41b7890e183c13c804911ba23e4449883921c630dc25582010022397a01bc1b71b760b9407a82c1048e00dc12441b780420b0c09282bf064203d20d5cbcb05d2452c30b848701d220cc43d8ed50796397a0ced007009e3ffa0a6c3430c2a05344544051901601420c0c0070c6218cc00f87a3179607d40c08ff91ff6121c107848303da44a48a5827503563fbc0ce8f8b1fee325c3aa41ab8c2e20cc43d8ed1079639620c0c1f5000e1e8c0db801f179618c430b8181038a111c7328067035506de00f8bcb0c6218540c090050626399430a82e9036e18f47a34181803e121c5e5844700ce018c30b8615069e0ba418783130532246c8a588dd030207ec20380490f2610340ee869b0df61a8c1c7422384f2012207dc0f501f6085a0fac7a3000e18c43198615003e3f7c7f68feb090e120c0f6914b04ea09e44e68f390a16008437784d709b603640cb8be283e7399431e81ab8022433c7a3419f80c63b4a0cec6150c1e13e406f88610806108c32686e30985062632c887a8287121c0c440599b02050c065403585ee1aec12782c3006a) (q (ReplayFast.packedGroup 6 0x4ac7f6412f88e22f441f185830bee17e431d8276825b1514257844b092e04b425888b10cce414481f812f0826139473a83db0412266c47683148963199c828903f0b724172257c66720ad0b26391857111b20cd419d86c107a221dc31286370bd20f34659825b054e1a04344854109ea05fc39b85170a9904b60b8854508961c8c2b484af0a9e2364195880f0d820f4431b861b0cce40fc7f6905d1f5215142a484ed025a0b2404d8e74895f11c422d84af092f0db44438cb48897199c82d4437896210020b7c16f0a9110ce5f88477185a2ddc13383c58eae181a1b4c56101d50bde76788b11dd509ce17385ae83bf0cac4bd41b7895e34220d0c5e30156049c0d084c9036e40d42a2825d0b9e0e720dbc1a1003e410c1e781b71cda00440ef90cf1e9d077e0d0892b003d06de20e82090bea3d3c1e780c121aa3b8c030844a8343410c0d0903508261dbc45890468343410c0d087c71cd9068610483c501c5049e05581a1024e151482b8fe70ac206dc81c843d20a61ad4403832b04e6026c77385491f4506de82b83d118ea3f9c2b081b701823b9c7d180610a920ea4195826b20a906de7f385611ea6123c022913520aa142c13582f906760f8c21b88ce824f178c0d080ab024e077c0db83d105d224247f084b315163b820dbc12f118e3f847a68561008a40f404d826b1dc206dc7ce412f8a8a0f4481f8fed025e2a2c095c12b1dd904be7f68f59091e019409741df85d2452c0ef848508b62fc4230842f1fc239ac2818ee083bf2094203841d1cd5049e26481df0a8a049c17b8d09090a1d4217bce571cea0a342b08b9b1ce603041358e21065615247224127824e17d479c86271a121fe424282b50acd049e2a2864d1cae38cc2b0848f226e44d4739850b086e2f4413582f90332049a0d0c1a10155077e00882830f1d06862a281df20ae068481c88b120aa038c2898275162e121440f8fa284e740e473884150a6a139c7d141df8a8a068445888a50d6a236c0be903f207a077c81d423789ce14d20efc5130ad506862a28aef01c6229415086b511d60db2055c5e30156120c820904b03423d4424782f7104a40da0d0d04b0342231c81b41a1837e39bc20e82091162413c45287f30d6a4132055c5e30156410c820801f03423d3c03281df0b4240d20efcf4f091e09e44a58e6d0602411c0f683692091068600f904303be40d42098273046e10cc73682090a8a41240b890470342191a139c41307a62a2c3058ee283bf007c82181df1cda140c0608ee283bf0f4c610412588e6005425b849718f902ae2f1812520963f940ef903704e602ac7a845a18b42465a139d04b08263f941398e6f02563b943e0883d0b2a3252139d04b1fca0f440958a8b1dc9077e82582f71fca412c0ef8e6f00360044426827308e6446c69b85ab157109ce7f285731dc9077e2818ee5002a0a0a092c1250bc504ae030890e824b09cc2a286010c0a0494435812b0c0a0f440ef800a84e7181409287b304e63f9c77381511f4509ce1e88605001604940df87b303bf077c72b841d041209ca0efc1710ae638840ef8eea8a070184281415180c2059c46c872306d60cac2a78150824b181409285450bd6180682b8f53091e09e418081ed20a917ae2a285eb207e3d643168fec8bd717ac4bc83010c8a3ce43008fea8bd708dc21985ea8c9b3d642fa8e748bd7151418081a10bd638cc24788251cd509ce6a3829c824b181439185690ae2031c092881105ca03ea0bec4130a6904961e8800b01460062063c8ff0d12116a051c7230ad21b045f8847711fe14640bf89db024a048417280c704e6028c0be894706ce0b02322c8c70c89191e3c98ba68c8b15cc770460b80c202c2302c0050c0a1e3c302801b086f001468488d1086e182a302c0210c0918b62098065016118163028545003a38cc73a8301091e09e40f68e728c0b1514013823708660c040d085eb20ae3d4c82a8601891e13fa2f5c41d041217ac5d341df83be0a722f5c5eb0beb123c13c894a8bd73d643c98f568bcf10542f345e985ce0b3c1484503841210745d28c9d0d4a23bc34885028bc740a481683d10bc6203c81585e9001617ac0088e69083a22c43b790308bd7225c813853509ce3e6a2f4c3d1205a00142f490270f1e001414145e9800a209424790d51e95178e2f185eb205a006c734841d0bd20a7486089648bd340b4734841d0bd117ae7ef85eb075601843d98ede8be310742e645eb912e17a681385e78f820ba2058c36f0b9a436c05845e39e96123c2f380050f1e178c81645e79e96123c7ef8065205a179c2b3812b1cd1179e44b85a68bc7209481345df80c62af22eec4e71f4d1766273849c8bab199c84445cf89ce3e7a2e3c6671d2516ee334819f075516ce351869c833f01a40cf45af859e0afa070c2c701c116b6030801e8b3b19a458645938cd2199c83845918cce419a2c7cd750cfd163679b85491d7115ce03083aa8ad71ca41be456591b2156439144a1865623620d0cb29034212822acc32b0a9e0dda019c2010065155e11c89891b01152e130807c8a6f003c3f3453587d60f7a245c06709162b1228ac43b0a2914ae0318eaa8a4f2bd417445158cd62d3227fc27903d913ae1a08c8103d2466a266c43b0999138e13a81ec89bf00545d744cf84ea43aa266c06712c1130e359875a809b) (ReplayFast.packedGroup 6 0x19e201fc1b717a20f8c23884970ad2031c279842706e500b62bc8ad718fe2e3424f815f0b9603fc44e402b805a00ac8208db50a8a00fc82786bb020a0be481591b1011900fe8208669090e10a4243834520a2138c071402b805a00ac01f80951fca1514828866705d2452c259887b047a3b9205ec3c105ca17a201fc485091e00fc7a840958a8a4144458803501c6413c7a88275091e07b2016c02d005615142ce80950d760be48d8802f0922065a04ac545012a191c0c682e911ce18f40c740958a8a069404a802f04ba11245cd80bc812b15141a08193182605742a785a5087a15fc2e28095208a4164027905a834b151424284872092411c2898533208a1ad404a802f04ba467c40b88b7065647b42e782c2812b1ad48d88507079231ac17882a511a900b6015802d012a151421d8197820a052409540958a8a0254333905d008a153c5bb8eed00be069204ac0a9012a02a41d58651025d025657788a501c61ad4150865d075e0a241d882d70fd900b6015802d0a8a3d64333843b07a202547ab86bb1162201c79c833b066a158421e8f5504e62de41e68211025502562a28f590cce144c2998f550d6a201c452832b1e7215845a4402d887600b4095857b005600fc2428545005a00d40cb866720ba40cc7f68513226e02542a7806116ee3bb20cbc0350a8a0f441d5828120ba3fac2b080610bd60bba01fd15b0a8a00d401f819702a506962fd80030a2617745a5418f8a26411a0c6d04901d241720a3c2e909ca14c421e412f856a1dac76741278bde172c2e983c282332ddc1338477185a21d46f4408d831a00ba01fc3d121aa008422d87d301a61304090808d007e0eb2076c46308a102f624890468177054c8ad40ab8006132a04acba5118100ae0159037012a40d433484870a8a40fc027903d0d760be48d88438812b00ac2a2903f0cce10ec05d8f4d091e0254813812704f218e405585ae812b151481f8025073616bc13a80e3012902ee0158545207e199c21d8021005a049c31c8035012a02ae32a8b40812b40fc81b8fe10ac20f4481e8b9b041212142888658806b0f4486a8341012a2bba016c1e702320a1417a8615048a0d2c23282be8057151401a802b2082121c828802d03ca3d44055902b04f202ec82786bb05f2039c13591b104ba03b45f684a914061f1c5d58235209502ee11181a511f2153c12e87a71902060c24540ab804a410424383cf0f8e002c737801501763b92016d041090e0304772863320824144333825d035500ae21d803520a2199c3e38e6f025e02ac81586211682413c0158f510302123c13c82231dca23e402f80dd0f4e02f2015c03520a2199c21d812f015618845a0904f0f261f1c737846b01820a342e884931dca3e841d686331fca262c259806102ce23e4504804904ea09142d3802d00562b6c53682a9046504be3e38e6f004a21ac1468ee502763d4405dc05f031e168405d4035828e04bc01a86bb05f246c4017859d029211140954147806a04bc3e3850303d6195c1c08147208e41748188f571dd6018c2ae827901ba32343a641478cae144c2b5840b028e224c82490331dda1fac03188d683d70304319802f04ba112425b806107520eca0a3c513009e12c201ac12f0b3a00d41e780250016005409d86570c76144c823905d0cf63baa09dc72d050a0d1c07a834b063e07aa097c43b079e04bc0a3812b0c4204ea0a3c035025f10ec3138bd107c611c40a38d090a9e1214097812b08be0bdc09c91370b060a2c22591350bee0014195850b17be0f0a17bc147087604bc0958627038a41747f5903105ee199c45283410c2a194c3438f568c670d04329412f9a120f8c5e886270d2204e409785830c6617e408c849e8d2307147f5865d83ce0bd445280e315de00948d686150cb91a3e35a88a4885300bc12e842888934174224904887030054240829f04ce0e04616468780be0cc41b8467b8aba06aa1e3c3c70bee17bc2bf446b804203043e3846b0cb119e668483e30ceb0db4443849e875f0ebc1dd82891c1119668ad87d302a617bc2e483c288d7116c23583c88caf121c54f46538182119a1d9c3b3208d0ce633483388c77193431d852b1e9d19362fd818f090e3d3a323c56b1ead19160308ee2896312c4814456b8ad63d3a31dc3a700be3b8a31ac4130c09101644c88ab111a1012316c4630c17000c51d4607882a181614e90c108122ee429a46018a8213d409985190a9b1cec2a64271882a09c22fac4150161010602084da8bd73bac5458f568bd3235451845e3890e217c43d45039cde140c73a45cf85b20bb22dcc415046d0bbe7398fa705de21ea2d7c5af162e40f22d7d0370a2640f22d0c1830a16193a2b5c04f1eb1084e17a819317ee03bc1094439887200ba281ce6d009e39ca25bcee3009e3baa176c5130dfd052631882ed01ce09ac39c8735029112c62478279162d088e2478222895f3ea47f685491dd900d631a803488973e9c7f585491dd50ab647582ad07760394237413fa182444409f41b788e211640db443386820fb20d0c6c1086504ae09581a10a8a1672095c12b034110ce31284f5059e1cfc374431588660fb2104cee1041240f2164c8d5079a0b94518420980c20ea2096cbf1185a11dc1338606825704ac3338545206504ae2a284af025a1ad431282c9114a1fe40978667207e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a427682cb0162048c12041438f46050c31186c3088a3edc7e088d90e462d0433381e90656153c07284391f7d1116009844500c2188c3d687fd02ce142c0a885fb1ed2035e07d826101ae0b340e944458c461b0c77e88d90e4615dc5a0832b0eae153c7838f050cce10e63c98665125e098487588f10cfe10de13a85b28287004c0cf81430026067c2a282cb1f81050e0a187ad174a1ff444c8429966e059a0a1c013174a22ac0a1830b82d63c1a165c66b088d097e36083ad1f8907561d68fd682f301843d685cd0ffa142c0b3c1671b0208e426e854f021e05e42a441d186e61f8416540138d82074400982fd068207a485d91b1061607541c583cc83a3004c0ed81d111b2097c1228783059a0cec2ed84bd0511105e79b8f310f763cb2202c15708d104be406812f0a110b7e75c82df1e210f2623885868787005c37643bfa11a2d3c84b43978a3e0136359804d09b5090620a8e2c844b1ff487941d584ae0754151824083a3468412f88090c22188c0e88ce5048a0afc18c8225231d0af619684bb003d04566be86ad097e17e408a90f8843317bc2e1821884fb09f464a40c3857a215c5f880c3180d0d2e13e8aae85c70d2c1cb8eae857b2fc4603914916ed09b613682e2811f18bc047428185020af21d9c061088d0ca6330832900b5090e13a8242834b189c0d2404d8d5e0132043c6b3010d014e00d805284e71abc13941578bf2055a0d1d02b027704ec0e1406f834601ba1d6c4f106e50e6e5d288bf154102761a2809c86c310dc1ce4325803a2ed2052c627002a12041f6826707fe029434285ab06c2126a17ac3e906e509f68a28372843b19ac0af42098146042a0fcc067041107de1a0802e8387197401282f5038507c633386de83cf0b148d641c383ce070c30a8807057e09f4122846503e1070e17a802503f207dc10e832503850e5e0308f3c84fb0bd4012827d064208721c0c275049630ea11ac939110e08d21b9c88d11321f220bdc17b0c22057a199c51506650d2e032805f1da50d1e1338cb50d010cce3338f7c82bf12240af41858a7e06141db4303883a420a17bc05f0bf502be01880af080d083e30e820f0d010bce0b98f8085e33a4c20a908885df104c74e42eb8912329215ecf4100c23aca0f9c7ff117a07ca020c5790d66010461342b588e631fa06ec05f01b90a963fc862506290a3633386691d250a2e00a86270e890a1600a829f09020efc21382bd0a5d037606e83028503017c5194049890e012213dc19302b909be351865e84bb153c24c423d88c60cca11ac46f0ee624e2119c061042310541758332827f0d3c09f829c83cb01a420b41a18cd2199c84d405990e601620ccc47d06e504ae243887a80a703c40068052820b104c20a8e8c81ff17b42fb8523078502561a086bb22f646c455282f30129028e30a88a4812b0b4c46a85db04b230ea02cc5c50afd00de2a28095087600dc0158483014e01a40824037812a10ec01b802b00b2028c0b980a68147120c0154059890e10ec81f8483014e01a41f3805909ba028a044c3d321aa1b041a0850703262a94609815d0ada09bc1b385db0111028e1e984050e1239d42318a8b1dd9025604a80a301fe412432b8f4f205209e40158171042103fe01588d906561c8c2a785790146025401b83d302e203fc09583771eae3fac24780650896000c1e5889910f639ca095d03d1e9a409c111827b0cc903fe01587230af2028c01b903f1fda3d6403287230af22364195854f07a612bc1e580fe814700dc05190350b3a00ac36083d30256181c1a98e6d151608cc00140bd876202f2095c3d30d820d042838193182605742b6884b03c9028e04a812b00560b84051412f8a861c6a051c02b006e028c09740ef8e4615c42b480c7034203ea051c8d906561c8c2a7857901521b041e980ef00c2028c81e905d0bd6199c3038e728147236419587230a9e0ddc01087230af2028c776412f8056236419587230a9e15e401b812f207a0f4c2258a8b0bea39ca097c02b11b20cac391854f006e0ddc01588d906561c8c2a78579207e0f4c2578a8b01ff17d473a4095806e04ec0158095206a167432b86c107a620943069042812b00ac391859711b2066404a40ef9fd60ddc7f64095869603bc13e40378a8a00ac3608037012a04bc033806901fe08d479c412f80561b040978f4f00ca017c0178ee3046b05bc0c8412f80560494407812e83230d042838aa50f09025601b8095005604163608104812b00ac0b88037012a064482490290cae3d3c27f9046832300ac0b88723024a2364407854f065612bc1bb844a812b1b0437882f5236a46c434691830c9e03bc0c8851905ae040409b403780561b0401b843b012a01a40d3c8a5005d05be00a86ec812b00ac211803700b2121c21d86330be62f8c0d34037805605c40608235006e04e411e8061046615947764037805605c40608235047a00dc16c8291236a0b14195836300561ff404a8f9f1dc605bc879423d805600fc8234235805600fc319802e806f00ac360837123da00fc01b8ad520910266231809884671914017421183da411a104c563076d07ae20a87cc83cb181c73641a588fe12040cbc26707da1d64052418f87a643520c6c47b0e050416334848708760414326415f80ce0e9c082c185072d03fe033852a812b00fc015408d836e) (ReplayFast.packedGroup 6 0xe408bd0c505a207ec136833b027a1b42076c0791f1a0e6c801408f8026098457788b9057a059c04780791ed60e8c840408f80260984577862911720e8400b8787218a023c076821522fa17bc29c811682cf076c01c908112be423201cc62904c21e1c1028d7d00722da20a1c26115de18a445c801313821f9c122832b01ea005c13a82cd03a607ec0a18167033e078441e88bd09660b744b7806922fe3c420cfc01f17962f3a0b3c1a1179d050e03c814302ce0794082866902f33edc1cd908482cf16ec00f41439dfe3ffc2a48fb8820f2b34083412b83d213ac57780e304ae0e441e6881b05ca46b2091c353075613c4031801e820f0c241a084eb03d2038c1238391103642fc1e6409981323922082c2e905ba0e740f28a4681db306409b83fd07fd035e0348ed481333a146588e8680d7158400f40138d82229400940298432146a009c7a30026005c31781d700521b041e9826118461e840358d7d0072192c25f4085844a1eb2025c257044e01f2009c7a30096004c1e98085001e433c1c38105013224ec06b80ed0826406a06bc01f0d82035c209901f043a3d0a04cc6c1200e3cf410e893b003d02160428099020e048c31488d9067607a42cb801300961b040ed81cd0c6e06d41e6825700fa09140e982871cc63b6480d81d11e89048e314810701321b0c46c833b03d2165c36081db039a18dc0da83cd04ae09140e982a71af9041e042804b01321f6c00986c101ae073c076c01f1db2018c05840d7803e1b0c2ab850b0812223c86d8dcb21f63aea04cc04b0c46035c04c801f11b21c8c2cb8b410656152c2a7902306ee408204cc0d7010a004c0258bcb0132048c41e914b21c604ac70f848701d902667318ed9090e1054031809881af1b04311808500961b0c06b801f11b21c8c5a0854f020e3e6473384ed082a181c1278d1110e21a5c41e850b091e42c43858f4905b205fc05c4107865607ac1bb8e6481af1b0c21d85570a1614fa042c04b0d82396c0429001083a035c0e7900281af012c04290070d86035c00f84390e45035e21d866b12fa155a042c04b200e004c311866701ae400c16a8123042e20f441c832b2296438c8a88085003e1c8c5a0854f0cca4012042c19f090e02144e640d7a00e188c33386c301ae007c46c8723168207a4195854f01ca059c80240d78d82067c0c2404d854e1e72025c7a30096004c36083d3009a035c00790cf070e041c0a18f3305ea3f4a0a1c1070d82050c0bc815109e2104c2ab8899213a21f47c141439e360bd475b41079ede42547818fbd02a207e484240d7809a012c36080d7020e073c00986c11d920eb47e941078d82073c0838179082a0bba083c0130d8238ac78d827d06e60d2c13a83e905b23adc148818f0396091206bc6c101ae073c7de40d781ae018418187ad06e21ff4860842881af004c36081cf1e05013608286230096035c0a1804d020e236439185971682152c2a7832b1fb61d5c7ec866702cf1e4c332892f04c243ac47884371b35041e03081071ca208f47e3404d80263b2470e8ecd024620f4871816b049e01320a1c0131f7a3b04083c20b0245035e00986230096035c46c87230b2e2d040a8832b0a9e152c79083771e45035e02580d7020e01340bc84b3082a20f40918e8e809b004c7868f111c4e0b540918217107a20e4195914b22a223842858239009a153c3328f0e820f012c06b801300d22e9416e8899115620f40918557020e142c23188e109563a8a091c25105b2133c858410784d238aa06bc01301ae23642cb815103d20cec781807d04ae0b2206bc01303ca2e941b188991156247c3fe80d7210a422477e825102ce0b6428586ff072e421a06bc3630ffa10a4185404b8f46035c007893b0026035c007814307a6433c08281070096097c761404b81ae003c49d814300260f4c06b800f219e1b0c2ab82bd0096118420290f8820f1b0c21d85570a16048c224841708c612240838beb1fad048e03484ed0596048c0d98f1e8287035c1e9800f219e1b040a18fc11e56087449d8fb682870f4c06b800f219e004c1718105028611140a885d50755050e17186c30876155c28583a705963dca082c6c10c460a4c18482d1059a1f541e640d78f46004c06b814303aa04141aa80610bea1b047278e550826199c30241058026035c0a181d5048205e40a881048483050c276801301ae075436182410e4607a407283071136221486088e10a1636043898261196a366a183c1e909da0c1c71642418aae134c78541d58a8a10ec36186c10482155c285844908c6041c0ea44499d8e1eec766414381ae004c3618143088a0c0c7db87230aee10e60f480e504c218a421c44459dfa16dc222430382f205441818e7e888b1b0c77e872303d203940a78261087343e4138c67f08da32d20a1c545033e10ec36185570a160b2c74485f12121035e00986c30c461e8c0a1827101ae11147e588d90e46165c0f4833b01ca10e2222c6c10cce304430391511c9623643918b410656153c3328e52887309840e9867f059a23d21aace1d1d8607ac76640d78f46004c06b806102f2054420a85c70755035e27687a30c460d5403281e9060e035c75c43078d861b0433384010c0e118471383070e450d56058841506aa38b2138c6c30d8210ec03485570a16090413884630ea509c61388e1c8483)) (q (ReplayFast.packedGroup 6 0x25c09d8091020e02dc064848f1e0e05161b8838f0409041e2a280b71d1102463338545099204ec04b8091020e3952048c133012e00dc0a28a0d0266199c016813900ba04ec04b83af0a8a026c0488f1e828b017409986670a8a00b409c813b012e0ebc01b88d90e460cac2a78549012228347eb4133805a025c02e813b0a8a03240ea86671cfa052c833814520ea04cc57d41458cce14a47da41338a8a03240a881d8805b199c02e813b0a8a00b404581e8805b00b402e813b0a8a04cc0a2805f01163b720a2c54500ba04ec0458b028267025c09d80c8805b025c02e813b0a8a032401680b70296390471682151d3500b609d809700ba0ebc01b8545037e00b48038b031cce283480f8091803a23644319189067604cc048812105b2142c0a24133826204cc1e6868904b6083c22d42058bca0e4c17b41bf80ba025c09d854501163e6480385292031025e2a2813b0b260174199822b04f2022c580806506e217943f482d9003a123c2fd80bf0a1644e2045c0e306822bbc19b83ed077901762a286690cce017404581a1051a16741e986c108462a2c11e88a51f96422411c8f1081170174333813b0a8a0f4404b8037020e06fc545808b211a151407a8f19040a00d480c42058aa202f4582408b90c6022c07a41078a8a3a6c06488d90e46203c716832b0481025e07a805d0cce151472a8fd110c6022e09e82e5102101763338545012e022c083813b012e022c102805d114a199c2a280c901ea3b347cc80610a8a2e9438080bd1fb508162a28afa8117017445280970cce04ec2a280370116139c5a58801019203d412981d903d243cc162820484a7139c5a5854504a613c42c48b3b203e15ec812425389ce15142c48b3b1e3e15ec792408b900e0cac45286670a8a032404581bf17a238b4120c97b15fd022e45280c901ea15143338f07200e022c102c2e5057d022e16789af04a5017604b84c90cce151430886bb0d6a022c02e8037058a0adc123824b037a20c43e788bd15d6094c2748257077d022e04b86670a8a022c083ce55037e041a045c5450cce025c35a8fdb0d76199c2a2808b1fb9017604b86150d6a1aec30886670276151401b824120fe39f483e81bf0a260814163906700ba110c21f899f20f1090607a83b105361ad435d86110992199c2a2824104a60b1c2748257212e14142898c0f0d26314a12bcbd108e20972129cea3037e4252120c6b50d761324054854507aa094c273881f0a0a092c5a58245048e200489480cf057209041638c61181e043c0868b3f180a07f43d483570b82129a129c4e7169644a43aa8241967642b204bc4c90cce19a409d8545051a164c2ce842321123f2c27380970d761ad485190a10a0a220c163909f0482094c07ac0f5048e092413285da84a70ec414d8c0f0d261a546068bd5019e0b94098809084831ad430886150f060adc16b824704620c8c1258410812f15143348667051a108c84480971f96003478888a5047a08e658083b107820b942f485512141025e2a2828d0036002c30c88a5047a0ee41fd8545051a006c0058619114a2c0433386690846422405482df00c2025c4bf909f03f608e47e5423d81ea092414382c0847313c445f806109ce15445a785bf21420e24851422f8296425a115c5450519052e0df814a82270f4c318811283671b040d9422798f23072112c2090b590866835906d040b13a4102421580be0722105c8a5003d047685590a511be047459d909c840b0b1c8618cb083f311748a1845a83e71e6c22e41eb87760aa440140a18c4e099c240829f068e1314050412da0fa2de483c4119a2962cdc20140b79a120f8c05b81b7007e19d2064cc2d025a11dc5bb8bf10b4637a408c80f1019107a63338ffa83b3199c77d41d783aa3cec02f8ed083ab018427741d18a8a4244171809680af1514495835322520ba445e81d1163a100429a917f08c2103417880571ef907462648fb700f203ac84241cf8fee13d42d841cba1de02ca0dac201082a22841ef84dd1b02142c5e988e105b2223c59782908367080c1b9912904a502ce10180b30079067e23c891082f325ac1e641778292420a035c55d00d5059e5e8836d0af60ab20a1c31f0cc504f6063856912c5045e009803681b3176c06c4115882a157487386cd0bc222dc220822e801f003c49d41078cce3f02082c4e903e502be20e914b0fbe02ba079c09b1d11027e88d84f3056a116423988ff1546228c079809e81db0084703401396c6004a045c5130959012e6dd835a8027004c16a80ed0096098403e8c5f011608ac2d440ed80261ad40e740d780c6035a047c2fd020d004e0ed82610c52004c1228247067600e402681d305460a22026c629059a01346be403983d20984122862904fe176c16681d3045605dc1ca8cb5097e213a009c08f04c22bbc45c801302860af401c80ed020a045458e836f06c6436c888917f21423f2c44d8e92822b157c1b587c5114e1394273896f1fb619ac2294105803e078c7cc8f951d76157445940ed857a06841d5408f8c520984007830902b204540ec40398026098457788b902860af404780ed007204141308aef1172050c15e8629002e1e1c08b8204807322e415e81db0072041603c8363222204140bc866b212a254c7e040ed8286023c1308aef11720af4314801303b603b400b8787040a) (q (ReplayFast.packedGroup 6 0x29a016c08d005a0f4c1e5402d800a00f436083d3005a3ac48b180a3024500b601e802d011a00ee30e86c107a6186c403872300ba1d5c353846d007503de12c80f682670f3437285e8805b00f430f86c10386023401688070b2e0ebc064805d08561a9c23686630d021cf411f8038805b264c05181c3011a00cc15e800d185a0fb425e802c811b070c0468086823306dc06f408d800a023400980370d820c4c1878e3f114e046471c85451c821b040b58191014d04662a285651c8102360028013006e00f436085450c3e0c4c18782e91c8238fc45388dd0f26046471b82990c0a07ec206808d000a00f42a28e411c7205ac24380a70d36028c1374119836e046471c41258d82100c0db850b024a0b144a181bb05b220ac8d890c111ca037a092c6c10a0e130c10b403d8d82070c043803d020f0014009803706260c440e58e3a807b001408381c3010e004c01b803d0d820404037831121de31840598f30820f00140e18087002600dc01e86c104061fc4080819105d23d0c25983ab1d6a01a40928f76807b00f40e18086807b001401e8f6d0026041a01ec6c1114a004c01b803d036a06cc71d800506a6052c001403d82a20b640198145007a0c54099414580261b040c8403d800a004c01b8033007a05120a8c033000a004c01b86c1062243bc05991b11e8604cc152819a82970014009803707a60f2c14c8203028b066c7a141338026029c0348013006e3ddc0d98f6881ff1acc104406f80de03fc084802481ff001407f88811d6d03fe07f8f78820f255c01b40ff80de0f24012406f800a009409d80371ec61b5c3e38e3c806312e40fc4025804a070c7b14025800a00947bf8f6f1a82004c01b82e906a6452c3ef87cf225203fc71e8415040223843368a2b10f60f74018850d0a1e1384251806f075503fe2a280fe804b0f4c7b7810700263d8c0128c4b000a38f420a81890c860eac22085e71ef1041e7b7800503863d8c01b81070dae38f2083c005020e3de401b83d30796177c75b4107800a0ba42f38e3d01363adc259880f1e8903fe0028f871efe0c4417490db117a03fc7a2817309663de404d8eb681ff0d041358f85009e3de45758f3281fb00143af408d8e46156440340878d8200cc002808707a603f40468f5b118e3d8430e861b0d9e0c540eb40fd810e264c36780c903ad02362a2808d010f03f407f8f5b010e02962a280a481ff1b0400283d30c0e38d41e58f5d1d5a2b9c31640fd81fa3cec7ae80ff08662b9a07fc6b3030a3d7207ec2971eb9021e7ae8ae712a900fe0028634806700141d5402d870a0a22013c28115d60b8a002c0050066009a002c669000a00b4009803301fa007c01b85450402199c7e590890e8e20d41b781e10b2a00fa002c545000a00cc07e8b00800b03fc0098005090200cc04340ff827600cc2c940058c4e00141ff8015119200cc07e813b0a8a2c042c980878296167201fc06900c204ca002c033000a009e2a2813b0b2500162a2801309ba00cc07e80050342167458087c5004e13f4083803301fa2c0403081970265009e0a28106800b00fc0ed862709f2305400281710c6d001627984f7007e185401680270d4e192420d872b0a3a00140c584da807f004c07f8627079e186c35e803f006603f40038087029719a40998061020d03fe2a28013006603f400384dd01fe05140a581071615052e00985e1020e07ba0a2c0130c4e02940308069006603f47888f090f3e3b8c786806b093103fe31383cf002600cc07e8007005a1b4c342824b007e0bec03480610066099c099403f8b3a00ce2a2803301fe1e3c01f828281ff00cc49d854501fa051201cc249196616a2019c54501fa052c07a80bd0072051405b80fd0a8a00b4013814b01ea02f401c814517a2153c0b383e308e200dc17283b1000a04ec06481f3052a17dc07f81990a462f7c20680c5065604a40a88033037d05460f481d90a922bea0a2c13b01920514016414b827603240a581ad0392004c0a841c9805a075c1088590837f06fc01641ad827600b40f481ad037f004c4c68036828b051401b898d02a206b6333802d049e401a0a8c13b019200b401b898d020e093c0308524828b0514016414b88e207e405b85f903e505160f481d904661642083c3ef005903f607e802d004e04e404540fd806a2bbc12d8145005a03f4100824b145620ac85a81e104ea009c13381070a8a30dc19940fd81fa00da0a2c02d004e04e41a285928273084c0e141338cce3c42055c0ab20c9041e6358983120503f61308aee812f1d544698cb0805b04ec0168545012e164a03ec203213100b6016813b012e15143338e7c805b003c016404d83a601f40264097802600b202ec72301fa01743454091878a091a02ec6c10b2e15040bf805a805b04cc0168097027615143338091020e019413c80c900ba3c6474d848f0289017601b8097005a04cc333810700ca0f442a280510006017474f81ad03923a947448b790e023a8a02ec0970266199c016810700ca0174294803700a215147eb81ad0af63f7202ec09700ba00dc01681330cce041c0a5813b019204e42a281d1035a15ec11741078122199c016809700ba04ec2a28e411f0203240a58eb91ee601842948f368123199c016809700ba04ec2a2809101922364391832b0a9e1632048c13304f200b403286670a8a) (ReplayFast.packedGroup 6 0xfc42a7810102de06ac71640038c06101c44c84df0005046608b8201024903fe2a088a50231000e0018013036e03fc01740038006018403481b71e2108be24385a706d610344538ab5047508ae01f846311723bca113c2c501f9051e0a3809e844b30ec17e86090cbd06563d98ebe82cb01a456c40b38aea06540b24005800a02ca110c00512ad0866002886c828f00140a340e1800a038210ac0050bbd084e00285bc82f700140bd4211800a0d32107c0050bcd057e002815e8417001430241ef800a0cc20f5c0050a6906ae00281aa8047001401141e9800a1efa0f0c0050625077e002829883b300143a841d7800a1fca0eac0050ed1074e0028400837f001429941b3800a2d420d6c00508790696002892a8343001451f40eb800a03aa0c4c0051661061e002839c83030014608417d800a0d3a0b0c005061d0566002869e825300142264123800a1d92086c0050ec503de002876681bb001435040b18c220872050c1c7010d002600483ca813f02847fb834520fa027c01f80b120e6013c458907a816302842418ff681430284839809f076a00fa050c09f007e1e8c0b9907c813f027c8398545014234245e88167090a153c89b907a8143418c264854520fa02841478aef04c2051481740a1862a3bdc7fb8061013e41cc3a585610752178483d8167051d027e18a8ef7101e1c8c46c8fb103be3fda047c005031101560c08015013d00fe02a90690d82028482f80dd20520564835808f037e41b4590803f0065023e02a906901ba40a40ac80a120be41ac209808f003e058405840dd81ba028482f88a5035a007a06ec0a101ee417a050c8a500aa41a408581a5000a3bc40518573003d01ee002812280ab001402a905f00f640a40ac906b05d2042401f82dc80f7015482f8187000a01ec8358fad20da13a4163855520de18c435d87bf06fe1c9c28582f90e4101ee0028fad0c720284836821909d20b1c837835306fe2004894850b021a21a40948e7705f201ea050c05520be02843e386b51de239dc106841d01ba021c05e823c80ab00141d5817d02b240a402a80f7034205040d98ef082fb3eb4273800502fa41aa0e8c005046d05663f7905f04c2056407b4187800a028477886b5044a0eaa050c16f20d20a2c26e829f081a061c050906e835b06b40e8906882c30184032816083a303dc1e983cb000a01541a98ef109e21a3c00f4055800a41b47d6805520da3eb427681cb07c20014125846109da156c83580e10ef6187434241cb800a0faa07bc1cb01ee41a20e5c0051cee06fc83686b30c0d072627385be81ef03dc73b41c3800a0d4a0dfc0051cee0ac47d641ad837e05040d641bf800a15cc778416182c23bc2050c015016a02820dac00506d106ce35a806104150686002808700ca007c5c281a0835b021c0198065003e2e1400281a18aaa22c4837418b80c200ca0b0c0870283002454540f7800a16e47d6403f807e41a407b85371ced00fe0028ef100be021c3f7905f07a6344c73b803f0a4e0f6421786b309ba142c23084d513821d5c87c40f781ee1fbc82f40f7800a107c5c285348017003400580098c262b340044057800a111a029c0050e850026004805700a60b640b082491c1209141c1837480a7015c0c5861905861a34006833b00a5015e004818b03420504167803707a2185c003805701ed06860048619057e0b64133819d848a058613a8111800a324207bc3d307a22c1c0194057800a0f3c1e8849100ad03c60028abc80a703dc1e6400987a2185c0c58007001200dc09d8087000a2afa004c1110012062c1dd825901e2003440140098c32002415f816106360c6402941618706003466383cd06be23a2004c0f100120d740a0879d12a20f320a0c321063e014a088c3d10c2e062c00383d30276186400682c305820c5c0a081a3033a021c078816102220f341b2836711d1044609d819d010e03c430c82c30012003425e81eb022203420cec3d302760f448348005091201a430c82c1058a0f4c09d83d1001a0fa421a83f51156153c182824b23520cf4230834882c300240ce414187a2185c0c5800702c2157c09d81410746021a0a0c0050c320b0c2af806905820c5c143814121d90446088805282c30f4409d83cf04d605820cec38b071a03420c8c2e70799062e30c88a482c300147d6905f10da41ba0a6cf731ed2013c7b8414b800a190a09fc0050539021e794814b1eb604fc7ae80871ebe139c0c5813f1eba021c7af814b1eb6139c1a287c51e75052e0a68f67029618ac09f8f5d010e3d7c0b08015090208841ff41619d5a001409f88811eb905360c88f61029604fc7ae8161029a2b9c2b387c71c6906460a583cf027e021c7af81911ece1b5419f8f6509ba05842be419182960f3c09f8f5d010e3d7c0c88b791ec906462ae8513044e1904206829f15cd052e03787c7032204fe0a58005010e04fc7af419b83ae00ca0a5c14b1eb506668778197800a0c420c8ce351eba021c7af86c3032e3ca40c884e9010e3d7c1e786d5050a3d9c57382fe832f3d740ce8f60832300140438f5f1e5213a42aa8f64831712747b34151800a0ba20a5c0871ebe3ca42738005010e0d847af4145800a12d2046c0050dad00f600283b2805b00f4170802c80bb1b040c2402d800a00b421d803d0386021c00983530d820f4c8b180a307ce)))) (q (q (ReplayFast.packedGroup 6 0x121c01f406d89ca0452029c00f007e007404f80a1001e00fc2ae81ad01d6014c7d540658d6a08f41d883c107722a9416785e902660cac18e877b0dd213740d0404d809a021a02ac1990ea90136007806480830b542834029801e00fc0148483014e05cc2a2801c80531b04007803f0052018c0078185007d00a6007803f090e00a40a8914b21c614fc203850b081a136c2a7812908c208ec45c8eee80530f4c007803f02a201b4014863d010d00a6007803f090e344c04780ed1c45003e007813b00520324779804103163fca020c1c32252003c0268029034604ec03a8fae805304ec01480c9008203bc0cd4029810a00a4026803701fa0b1402a81130d72073403f825b04ca026e46c833b03220a4202ac085027616dc00e809f00aa013401b80fd02fa24d404d845b22b611842a781d30d961284091409b8b6e021409d801d013e070c894804d006e1d5404d845d0a9e236419580ae8137115c39140978cfa1172048c46d0d4e19f45c640858276027c02a85b7003a05f449a824b048e0cac03b846108da074c10984dd0fee1b0426b84d90a16153c04b407780ee117203fc2470bfa01dc3ab827080ef116c0488244805304ec05b804d0b6e007402a86110136135c26e81d308c218740f5889700fe01dc04285ff0052070c8948cb511b2153c04f832b0eae1a0c1258755015f0ddc7d9409b827602dc308807f00ee02142a78029013e01542db801d02fa24d4026850b006e026c46c846106560624109809782461b1404b409b827601fc03b850b016e1844042854f0bfe00a430e809f0b6e00740be8935038644a40268037196a2364195875702461a0c12580fd0eaa1b1c04bc37d1f6502162fb87b480ff15c42cd915a80ef1ee409d8315027a066a014c7b90c3a1844307813b016e0c542db88cb005215a488f8071018e066a038c5690c22183c2ff80ca80ab04ec05b83151dde203c0c58fee809b151402a8261048e0914314859700990156007813b04c2091c0618ef30682070c007813b09e23fca007c13b032e436c02a8151117a2bac0388341001e00dc0a284e5013e3e2c05e86b503860fa411e808680e3015440386b5028d0156007803700e2015457788b10d1e092c832809f012e3eaa03acaef0d1e092c3aa809e80e307740a8405f8d1e1ad42a2847117a207cc2fc859f0f1a07e4553823c80ab046c7f7400f91720f24007812b010a3fba007c545003a22e40078623168205443e788bd15d63ecc0f8812b1f15003e02a820f001e39ea02ac41303a2083c0a883db09ca027c1c38e46803b01d4833807100aa00fc00e805f084a3bea02fc07100be0f4c288407580e2017c1e98055007e042400890cf010d01c602a803f00be39f42f190670212021c06080b480bf017c03887ef206501c602f8055007e1064043842320ea017c02a803f0832021c0608efb1cfa01b441880b3042221a4116907e80bf41d47da906700aa078c01f405580aa3bec1e8809b20ce03fc230845d00fe40cc019806100be01dc03a80711ff6021c19b8d1304c244848cc830d13f901fe02a8efb0136419c07f8fb5015e027c27682c702a21ffc087807f01f902be02a8efb0136419c7da815b20fe086483a86b302d1026e23880551df63ed41e88627016e34245e883c920ea12142a79033093202bc3e38e7d0ace04b202ac05502ae419a02ac09b1cfa058c7da80550182021a0b1c15720ce1dd48194157841e026c73e40ff87aa072c1f080331f6a03fc3608162815f0184031805f1ff600fc01a80868127024c22d40a9802600ba02ac05500cb106401f4055815e41d4054907900aa419c20a8219039241fc0328156815f02a483c86c1101e3fec032839902dd02a60579075041a1074054907f03ae027c0018178815302a418040af841a084483f80e7058a10840dd80af106105e6107906682df0154833410980aa41e4244817b03b2004473e40b3a0f201560598ffb020202cc310816f20ea070c02a8ffb09e23bea059c109016600fa084c10920ea05be31083cf0c721fbc8198fb504ae04b609681c520fd0426059880f007d02ce05980b588aa3bea059c0150c42063405a82b5074a11fc01f841b02f6021c1a080b2816b41d408490331f6a028c1e780b517c22bbc83f809f0496025a0b4c0f102c701844528ffa82b700cc030815791623fea039c07311e504e60848ef300c608ba09bc0cf04c6456a097ce4d04263a5a092c221200102ae1108116810b021483285130156207401f40ab9dde018405580858236132417c80e704a20b147d5828f024a021477741259172046e08080c91dde409c08d854501ea419c05e8561013e058c7d5411b8232021a080c297007d03fe83a84e720cd037e0d7872e81b31f640bc40cb825e1fda029c4231c8d000e001874b0d6603fc09282cf09f2032c6c0850b0202000c3a58603026e06dc06c91b5023e056c06f840d00a50366092860309f2360406585c3059e000c3a581b702de0b4c8cc83c30566046c0ae80a70b0a21cc06c832d0065049627c80cb1b021acc31586eb0dd20a440ab853d12020c74387819f0c7d000e001878109f2346c3e381390f3206dc1bc4003800604940db803e824b000c3c086b309f21bb400a886109ae3bec2a7850b00c605a208cc0650065000e2a28003036e04640808e92800704642438003081a) (q (ReplayFast.packedGroup 6 0xf3430482a10b1e025a042c00f03b603242a280130d82165c39180b702e2073400c8637176a024434585410a32360412a854305ca198c304803880eb003c0ed83af00ea003c0ed861d0fb2184402c83af0016004c15f82d707820a2464b806c80eb003c16c82e5022209d401c406d832e43bc3aa81b900de080c0d2901a80bb08c41944059801e076c1d780c915de0d041de80e2809b2bbc071824b04ea065c08890ef05b2079c0de404182fa44440cb90db00822bac097404181323a0201ec7410cc500d6360817f05ca146405c40218bde039c17c81490a421f442c089970e3d005e092800e802b151424f80ba80230474847400d801e004c86a8021023e04c400c400b801e0054006800b002600dc2a28fcb002e3f140148e4b002205247e44011801e05f448d818111ba004c11181f105da3cb401782d900121c1a006c00f002600dc2a2800b007a00440c0819702fa04fc0a8915121de246c86090b50bae00d4020800d00a60cac02680591c8501362b086650099014e007801303b6091c12482a1051205543f6404d87e63cd2006c00f0a8a04fc85a819721de175c02090c102fa246c8888a2900a6003402c8b39009901667cb851305da102c16c848522b61f4c0a985c92315014e7298b391c8501062a28f99001e151409f90b5032e43bc2eb8e550012010201ac00f03b600d4045403d8d7622c400b800f002600dc0278f9303c2393c0078009007a3b1a027c00f002615140a4400b802a004400b8fcd1f8615ec0088fcf0022003c00980370a8a3f4400a8fc30302237400582231e5d002e0148e4d02a200d47c88021001612cc76240158022003c2a2843b00a600547e88fcf090e06040f688a704ea09e40b58f2f1f2231ac0c9805919010056007801700a6004c01b805d00da013c00a8fbe80db1514036405d8a8a0174036c0e91fb90176007813f216a065c8778181114e15743a680db009e3cd476581410bae394a029c053002e01b402e80158aba121c1a88161027e018c45390c1093a04a420384dd08c210341fc8343002a3b1a02ec05300da1574243800f002600dc03a8161027e229c860849d0252101c1eb805d1c9101d6029806d0aba121c1a881c702c204fc03188a721821274094840707ae3cac0a08ec080db00440078013006e005c7e68631001e065c09f90ef216a01b47dc862103de3cbc21185d71c9901b609f90c1090e21ec2128e4d1d8a050420c8f2e80bb1aec0f04053801e004c2a280171fae18c421d80531f8218841558419052e09d479b802f120631ac0108423024e28ba029c4870a8a255403380631e6e3b340a0808f1ca9004600b8545004600440298fd71fb61f8c7ee40538022014c00b805d1f8a0b847e4405d80a60172008c053004600440b088dd001e088c016805d1f8e02f407d405d801e1b040b088a7002605ac0d3401180a6008c01f80110a8a3f047ed8fcb0d6610940364053804600fc00b85450e46014c2b28fd71caa3f6c30f88d906760cd405e8601079a1a2c355846d04b61a02029c02300a6003c00985450e4600fc02e81491fb101761e98b791ca602f446c8335067615e41e98b791f2e15a400783cd00121804765868b00c203e402e802d2312081202ec27f11fe0352029c01702e23f52026c03d1d95008e007803f00220f4c00b8545009a3eec7e080531f6e008c79581f500c60172029c0110a8a3f0400b8fbb02c2454439188d90a9e0cac53e866511f9008e243813f04f208740588615004501360078013006e1b04105840f03be07fc0fe819721b6020c026805280db39547e58ecd02be050479b40538d82151402988a51f323f2c034805c80a71b040078013027e43040b091510d86004400b8545114a155c017850b02e6239c2058fc51ac23574016848d05c208f47e48aa50f26131c195810d05b6306a026c00f002600dc360820b081e077c0ff81fd032e436c041816122a2005c39188d90a9e0cac0268665024607540d9877d0efe1e5c3ca83e51ad215ec6b8404d901e003c2a281db1f320324020c03d1d9900460078013006e013400880410a8a058445388dd0052395403680891c8605ac05b8e4a8083010400b86b9016e0b847e28ec700c60612026c041001e0f4c0268075219e117c23080b705c215140b088a711ba021475380531e5902161cf8fcb04463f2203ac041009a003c0098037001e18842a2816111ba063c089801d00db394c72a82231c5d01360078017002600dc0cb813f21de42d402684230bae393a026c01702a23b1c0008f308083000c052403f801e004c01b8029811a003a00ec6c103c1005e055800f827600a400b800f007e1ad4026804116420b540b2832f06a20072026c0170d1e003c080802e8053005c014800f013a007401480170d6a01344528ff2809b003c0b9803e802f003c01f8029002e013414b8ff2809b027c00b8029009a068c0e191291f5e2f743aa404d802e00a4007803f009a04e4830405380c6182a026c029002e003c01f84870456222c29b8e78802f01b401b809f00a6013403a800f007e22e40428ed1002e18b47f74017879e005c86a4085801e00fc2af800f076e00fa03ac00f007e01a40b284cd02ea03047f7406d8362003c01f8053052e00ba029c345013e003c01f801d0aba014c03680eb0746021c03a81ab004206547d54075801e) (ReplayFast.packedGroup 6 0x54015c04d001d008e007801b803600440018023002600ac2a2801302c22374078821500d200bc29f850b00060d0401683c7182500b6001834102823c5c78c804904f6090c8ce402380063a2c00181411e1201ec1a084668037004c0088023005a00cc01a90351bc2377c00d40358026108c66f8cdb1cda006e0a88221003500ce0748022805b008c10c800a8047004401181410846151401690871e0a425c018c06306a100b6016803103c63f72018c297105a17647ec868f1f2d00b67878fc909ce01ec0c383411351008e0088e910a8a3a942ae8e530bb203ac7438ea10c56019200dc513229622f45bd840b169e134429684a50b6a162c44f40038d82003c00a8003003646c416282d90043070c89491450041000e0a88003001e004c21d894f005d00860de8381216100768d882c505b206f41c0811080371b0428340038022003c0098003006d006600781c322520012001c0030032003c2a2801300363a4c73f8171027e054474888f1044600b406080890062389a00dc003001e1b0400988a5005e003c00481a500ae00b421181e48007006c00184ed001e1b04009815103be082c02a80e103a607f420783590b32070425981a68037008c0014019803a003a001c6c1114a003c009802f00061b0400c81e11d1d0066001815107e612cc01681411e19000e00785450d82004c00181c302a20784894800500324224749909f03be082c00481fb081a3c4400d80308033003c36081c3225200140f0815100260064010802d034a069a010c00f00260f4c2278021096607da00cc13f11e21b0400781e102a2000c00981710032421c73f8223005a00240448efd006312cc01740198d82187c007801303be082c0fd840d003600bc0d2802d00420cd419d801907821cf409985e90cc60b64338819c8033003c360801303be07ec105840d003600bc0d2801880431b0410b8aa5058a0b4c2ed8ac901f9006e05183410a0e46c455282c505a603f41258224803303ec016401789ce01ac0c34015822e003a008c00f002600dc00a80f5001a218c01a813c801b009c00a80f507720f041d8800f004215141e881db001a189435a868f17fa0b3c2f48133002218dc18e878d10aa07cc28088cd0cde00f2006c027002a03d41dc83c1001e002c0ed80c9001a184430e82fd029e03640f081c32252004400b824b00aa06e41018080802f003c2a2800b002a00840e181db0192091403b813708c2010400d8019221a016c206814b09e2005a00cc5450fa60482008c3b90782012c18f82be801b009c00a80f50772003c005802103b603242a2800d08ba456c23084751aea431c47f8019026a0044125824521b24434216823100b5004602a81350a0a070c89481bd03720b140fd8203020619cc008842d00790066007808d0081003600a854507a20034071801902a6219c2e490cf012500660078545001a038c5a38027002a03d41dc83b10042076c06483d10026125429190d5003204c404380b8801b002c00781db019200540108027006203d42a28013001a201c019861508b6213c04b80cd221a32d45da805d00310036013801501ea0ee41d8800f03b603242a283d1068204dc043800c8067003c1238807049619cc30a80550066070c89481b904060042019c3b90762197c157865a806303d41dc9199001e004c0188033003228a2019c24704960154124840d00660574067845b08c205440a5914b21262dec845403387a2433c021801b001e1514123824b049209d4206813701a612145c582d9044e0aea018c0f507720ec42a283d1068200c45a384310036433c0218047006617b423a919100ee08fc0688087018900ce5a3858311fe211a013c01501ea0ee4007800b0042076c0648545016e2f4468483e308e2189c02f854f23320394242836d00ee08d4351824b00aa009c1fb840d084e192420380c70216224c2b788dd00660cac01c9015226e408201cc549229a44dc78a4033849209d40ac402797a2151414a8341125a038a010c0150a8a009c1f1911f0042059a013c015004e09cc07a4027802a15ec01381c32252151407a86bb1162201c1738031057e32d41628323037a2174125860f1af9009e2a283d111961ae42b8911f027a17fc28b80710fee186c2a1807f0e3e096c13280df0135008668484930c4e11c41e88ba1130a13ec88783f704ee1a0429d854704b6215406f871e802b0054312802100be009a018c5f908da07ca010c6b5100e0f445fe86250042003c0ed83af10c600c431b80bd007208fc340868902fe150428c84f50a9900c635a88070c4a09cc0e7803908da081a00ac00f03b6032402c898b0a8a002c33c8015006200cc39188d9005a462401d854f065608a40078197038605840d290ef21b6451447b91512036400476b901f1b2a440c07b8c610eaa372c070808304260dec3ca81fd03fe093420789208067151433c8027801e076c02c800b0192065c0a8803321b622f40134031864a0052010c02108da2572010c00f03b607e465a86730d5243a4122401580ea014c19d808b048a0054339803108b5005603a80530676022c122824b001e076c1d78039010e016404285450016004c1b6809708da00542f78021086201b404786150cb60c9c32f408f857e06a40a1408b801e076c1d78545047e0a2403b82a70b1d021e2a282e50072))) (q (ReplayFast.packedGroup 5 0x2c19c8209005d002e08c8009801a007a002c011000e1514002800b00123dcc7b488b102e60052004c005001200440078545002600dc000800b002e005435a8339003205da00bc6b50019002e008800900021ad40078013000e00dc2a28005029a002c006c507003646c2005c003000a005403c80450672421a004c003000a002400690808013000c00380051ed610ec2a2802d00f20e8a000c003000e15140028017000210ec0a887a721c6002484687b71ed60bac03383a3002a153c640818317e602fa004c545000a005c0a888bd0002001c0048f730016086c7b8400b800210ec458829700290026001843b0a8a00141d181c702da01e4458909680030004001800f0a8a001c00b800b003a0014009803721163ffc5ee80548003003c2a28007002e002c00e8013006e00140a88221005200840008009004642240798f068013001474280091e05008e02b81c32252054445e87ff058e015463080eb09d232c451b81ff0aa607a4087850d0e6246f40394021800e001400b80111ed10076001800f000a06947b58f73036a01ba00bc007007e005c0058003001e004c01b801d058e00840a881c300aa092c577801f034a2e940828f748043003c0098027006d00760078013006e009c3e38e8e802f001c005843b001e004c01b841900de070c02a824b15de19dc00a4007807e008c00386bb114a005a00dc2c505b200840074017801e00440a08423000a00540f28056802b02a400740078006008c0038545000a004400a8e811d1239fc0188e24802b004401180030d76003c0098209140600dc01780191d1a0ed474a40078182000c008800f0a8a00140098e811cd63a247248e7f0aba08840758e831d0a18c404a8173000d001601f80150022001400d81410046005c00188b1003a003c009802f0d7615140b98f0900c2052403e897e803b000c2a2909b1e32035c31640179162003c2a280a9002e0a5c03d8f10802f05cc00b807b1d85006e015815105ba002415e40058006001400780131cde00ac00180050386397c00883e71d1500360078013001a00da002c00f0026006c01b816111ba054445e81c30a8a0014019801d005639947338223001d007600785450036004c01b81c302a222f40028033032e43bc1ea8e311c7e007428986b5037e0092019c3e91c822ce471f401d801e007428340058d76003c00d80131162001431880330af6001a019c00f00361aec458800503860fa414b857b1c7100160cb90ef002600dc0028151020e0fcc730401b8022003c0098037001e006c0078545002600cc7498297116200ba019c6bb001e00642a28013001617640a48e8c805b) (q (ReplayFast.packedGroup 2 0xdc00086c30d6a00141e7801100121a3c0178b07174a23ec006800b00a242640b990a6801b000c1798f748017000c16e883d06d61fac2478279220617ec05f80dd05b2142c0c180ad0dee462c10f4009801e004c01b800b001a00647bb80090a8a3df402781f11ef500361da800f0026069a005c00f0026) (ReplayFast.packedGroup 0 0x6003c2a28013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37708 : (runProg 6 (evenMask 217) (s37708,get4 s37708 0) p37708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6327 := (m.poolC false [12, 51] [63] 0 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h35 h50 h51 h55 h57 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s37708 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3420,Z7447,(R u1 Z13 1)⟩,⟨Z992,Z4757,Z992,Z992⟩,⟨(R u35 Z1770 35),Z5585,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2482 112),Z6630,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z268 u2 2),Z3620,Z7741,(R Z268 u2 2)⟩,⟨Z1180,Z4933,Z1180,Z1180⟩,⟨(R u118 Z1969 118),Z5828,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6841,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z405,Z3828,Z405,Z405⟩,⟨Z1413,Z5143,Z1413,Z1413⟩,⟨(R Z2184 u74 74),Z6052,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3026,Z6995,Z3026,Z3026⟩⟩,⟨⟨(R Z723 u74 74),Z4212,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1582 32),Z5334,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,Z6300,Z2343,Z2343⟩,⟨(R Z3179 u54 54),Z7157,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3460,Z7486,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1024,Z4794,Z1024,Z1024⟩,⟨Z1844,Z5692,Z1844,Z1844⟩,⟨(R u113 Z2551 113),Z6717,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3658,Z7816,(R Z296 u69 69)⟩,⟨(R u96 Z1229 96),Z5007,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2029 u99 99) u119 119),Z5861,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6881,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3859,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1451 96),Z5185,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2234 75),Z6110,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3049,Z7034,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4441,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5375,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z6343,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,(R Z7208 u74 74),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z179,Z3508,Z7539,Z179⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4867,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1875,Z5741,Z1875,Z1875⟩,⟨Z2648,Z6747,Z2648,Z2648⟩⟩,⟨⟨Z332,Z3708,Z332,Z332⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5064,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z5951,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6907 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z627,Z3877,Z627,Z627⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5242,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2279 112),Z6159,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3098,Z7075,Z3098,Z3098⟩⟩,⟨⟨Z921,Z4633,Z921,Z921⟩,⟨(R u96 Z1652 96),Z5413,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),Z6394,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3321,(R Z7256 u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3564,Z7590,(R u1 Z199 1)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4910,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1924,Z5778,Z1924,Z1924⟩,⟨Z2678,Z6787,Z2678,Z2678⟩⟩,⟨⟨Z357,Z3769,Z357,Z357⟩,⟨(R (R Z1386 u11 11) u25 25),Z5095,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2141,Z6002,Z2141,Z2141⟩,⟨Z2991,Z6949,Z2991,Z2991⟩⟩,⟨⟨(R Z668 u69 69),Z4049,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1548 96),Z5280,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R Z6203 u74 74),Z2314,Z2314⟩,⟨(R Z3126 u57 57),Z7101,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4735,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5537,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6539,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3359,Z7401,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3436,Z7461,(R u65 Z27 65)⟩,⟨Z999,Z4767,Z999,Z999⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5603,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2487 112),Z6648,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z284,Z3637,Z7747,Z284⟩,⟨(R Z1199 u119 119),Z4941,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u35 Z1990 35),Z5832,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u55 Z2790 55),Z6847,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z478,Z3832,Z478,Z478⟩,⟨(R u32 Z1420 32),Z5147,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2188 u74 74),Z6076,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,Z7009,Z3031,Z3031⟩⟩,⟨⟨Z740,Z4233,Z740,Z740⟩,⟨(R u96 Z1602 96),Z5338,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6318,Z2347,Z2347⟩,⟨(R Z3184 u54 54),(R Z7188 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z158,Z3488,Z7493,Z158⟩,⟨Z1029,Z4828,Z1029,Z1029⟩,⟨Z1860,Z5707,Z1860,Z1860⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6725,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z300,Z3668,Z7831,Z300⟩,⟨(R u96 Z1238 96),Z5019,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),Z5865,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2879 118),Z6886,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5197,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6116,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R Z7040 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4509,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5391,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z6349,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7214 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3515,Z7545,Z183⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4878,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1887,Z5745,Z1887,Z1887⟩,⟨Z2660,(R Z6754 u74 74),Z2660,Z2660⟩⟩,⟨⟨Z336,Z3733,Z336,Z336⟩,⟨(R Z1328 u25 25),Z5068,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2083,Z5958,Z2083,Z2083⟩,⟨Z2962,(R Z6914 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z634,Z3881,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5259,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),Z6166,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z7081,Z3104,Z3104⟩⟩,⟨⟨Z925,Z4669,Z925,Z925⟩,⟨(R u96 Z1656 96),Z5436,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6410,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3325,(R Z7270 u74 74),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3577,Z7605,(R u1 Z212 1)⟩,⟨Z1133,Z4916,Z1133,Z1133⟩,⟨(R Z1950 u54 54),Z5787,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6793,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z374,Z3793,Z374,Z374⟩,⟨(R u75 Z1394 75),Z5105,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2146,Z6020,Z2146,Z2146⟩,⟨Z2996,Z6956,Z2996,Z2996⟩⟩,⟨⟨Z677,Z4101,Z677,Z677⟩,⟨(R u96 Z1558 96),Z5289,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,(R Z6209 u74 74),Z2326,Z2326⟩,⟨Z3132,Z7129,Z3132,Z3132⟩⟩,⟨⟨Z968,Z4741,Z968,Z968⟩,⟨Z1752,Z5559,Z1752,Z1752⟩,⟨(R u48 Z2469 48),Z6548,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3384,Z7408,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3445,Z7467,(R u65 Z65 65)⟩,⟨Z1011,Z4775,Z1011,Z1011⟩,⟨(R u35 Z1820 35),Z5649,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2508 113),Z6672,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z288,Z3644,Z7758,Z288⟩,⟨(R u32 Z1209 32),Z4956,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1997 55),Z5849,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2797 55),Z6861,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 Z544 75),Z3848,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1430 32),Z5158,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2201,Z6090,Z2201,Z2201⟩,⟨Z3037,Z7015,Z3037,Z3037⟩⟩,⟨⟨(R Z749 u11 11),Z4293,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1606 96),Z5359,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),Z6324,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3211,(R Z7195 u74 74),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3495,Z7499,(R (R Z164 u2 2) u3 3)⟩,⟨Z1035,Z4849,Z1035,Z1035⟩,⟨(R Z1866 u99 99),Z5720,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2603 113),Z6733,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z308,Z3677,Z308,Z308⟩,⟨(R u96 Z1247 96),Z5056,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z5870,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z6893,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z599 75),Z3868,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R Z1489 u25 25),Z5217,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2255 48),Z6130,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3077,(R Z7047 u74 74),Z3077,Z3077⟩⟩,⟨⟨Z883,Z4549,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5403,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6362,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7224 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3531,Z7551,Z187⟩,⟨(R (R Z1117 u21 21) u54 54),Z4882,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1894 u33 33),Z5760,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2670,(R Z6761 u74 74),Z2670,Z2670⟩⟩,⟨⟨(R Z347 u69 69),Z3759,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u89 Z1338 89),Z5072,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5970,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6933,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z643 u9 9),Z3977,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1530 32),Z5263,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2300,(R Z6180 u74 74),Z2300,Z2300⟩,⟨Z3109,Z7088,Z3109,Z3109⟩⟩,⟨⟨(R Z930 u81 81),Z4697,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5511,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2435 112),Z6424,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3331,(R Z7277 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z251,Z3595,Z7611,Z251⟩,⟨(R u118 Z1140 118),Z4922,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1956 118),Z5813,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2775 118),Z6800,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z380,Z3820,Z380,Z380⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5122,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2162,Z6028,Z2162,Z2162⟩,⟨Z3005,Z6963,Z3005,Z3005⟩⟩,⟨⟨Z692,Z4149,Z692,Z692⟩,⟨(R u32 Z1574 32),Z5303,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,(R Z6225 u74 74),Z2332,Z2332⟩,⟨(R Z3152 u117 117),Z7135,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z983 u81 81),Z4747,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1756,Z5563,Z1756,Z1756⟩,⟨(R u112 Z2474 112),Z6566,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3393,Z7415,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3452,Z7473,(R Z87 u74 74)⟩,⟨Z1017,Z4779,Z1017,Z1017⟩,⟨(R u35 Z1825 35),Z5669,(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u113 Z2518 113),Z6710,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3651,Z7797,Z292⟩,⟨(R u32 Z1216 32),Z4981,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2025 u99 99),Z5856,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u55 Z2807 55),Z6867,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 Z555 75),Z3854,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1444 96),Z5173,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2219 75),Z6098,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3045,Z7021,Z3045,Z3045⟩⟩,⟨⟨Z774,Z4396,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5368,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),Z6338,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u55 Z3228 55),(R Z7201 u74 74),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩⟩,⟨⟨⟨Z174,Z3501,Z7525,Z174⟩,⟨Z1039,Z4861,Z1039,Z1039⟩,⟨Z1870,Z5731,Z1870,Z1870⟩,⟨Z2628,Z6740,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u3 3),Z3701,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1293 89),Z5060,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2064 112),Z5879,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2933 113),Z6900,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u85 Z1501 85),Z5230,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2269 112),Z6142,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3087,Z7068,Z3087,Z3087⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4617,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5408,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6378,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,(R Z7250 u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z191,Z3538,Z7564,Z191⟩,⟨(R u85 Z1124 85),Z4904,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1919 u69 69),Z5774,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2674,Z6780,Z2674,Z2674⟩⟩,⟨⟨(R Z352 u69 69),Z3763,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1360,Z5083,Z1360,Z1360⟩,⟨(R Z2134 u73 73),Z5992,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2985,Z6943,Z2985,Z2985⟩⟩,⟨⟨Z654,Z4017,Z654,Z654⟩,⟨(R u32 Z1534 32),Z5267,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6194 u74 74),Z2305,Z2305⟩,⟨Z3119,Z7094,Z3119,Z3119⟩⟩,⟨⟨(R Z934 u81 81),Z4720,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5526,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6444,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3339,(R Z7290 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3616,Z7622,Z261⟩,⟨(R u55 Z1167 55),Z4927,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u118 Z1962 118),Z5824,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2779 118),Z6811,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z398,Z3824,Z398,Z398⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5138,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2170,Z6042,Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),Z6969,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z718 u74 74),Z4173,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1578 32),Z5309,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6294,Z2339,Z2339⟩,⟨(R Z3157 u117 117),Z7149,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z988 u81 81),Z4751,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z5574,Z1760,Z1760⟩,⟨(R u112 Z2478 112),Z6608,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3399,Z7421,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3432,Z7450,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z993,Z4758,Z993,Z993⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5586,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u112 Z2483 112),Z6632,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z269 u2 2),Z3632,Z7742,(R Z269 u2 2)⟩,⟨(R u85 Z1185 85),Z4934,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1972,Z5829,Z1972,Z1972⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6842,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,⟨(R u32 Z1414 32),Z5144,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2185 u74 74),Z6062,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3028,Z6998,Z3028,Z3028⟩⟩,⟨⟨Z724,Z4221,Z724,Z724⟩,⟨(R u96 Z1599 96),Z5335,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,Z6310,Z2344,Z2344⟩,⟨(R Z3180 u54 54),Z7160,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z7487,(R u65 Z126 65)⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨Z1856,Z5702,Z1856,Z1856⟩,⟨(R u113 Z2552 113),Z6718,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3660,Z7817,(R Z297 u69 69)⟩,⟨(R u96 Z1232 96),Z5013,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2032 48),Z5862,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,Z6882,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3860,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5186,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2236 u99 99),Z6112,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3050,Z7035,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4449,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1634 32),Z5376,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z6344,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3261 u119 119),(R Z7209 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩⟩,⟨⟨⟨Z180,Z3510,Z7540,Z180⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4869,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1879,Z5742,Z1879,Z1879⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6749 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3710,Z333,Z333⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5065,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2073 112),Z5953,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,(R Z6909 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z628,Z3878,Z628,Z628⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5247,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2280 112),Z6160,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7076,Z3099,Z3099⟩⟩,⟨⟨Z922,Z4645,Z922,Z922⟩,⟨(R u96 Z1653 96),Z5414,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z6396,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,(R Z7265 u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3572,Z7594,(R u1 Z201 1)⟩,⟨(R u85 Z1129 85),Z4911,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1931,Z5779,Z1931,Z1931⟩,⟨Z2679,Z6790,Z2679,Z2679⟩⟩,⟨⟨Z359,Z3771,Z359,Z359⟩,⟨(R u89 Z1388 89),Z5097,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2142,Z6006,Z2142,Z2142⟩,⟨Z2993,Z6951,Z2993,Z2993⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4052,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5286,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,(R Z6205 u74 74),Z2315,Z2315⟩,⟨(R Z3127 u57 57),Z7104,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4736,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1749,Z5543,Z1749,Z1749⟩,⟨(R u48 Z2466 48),Z6541,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3372,Z7403,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3437,Z7462,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨Z1001,Z4768,Z1001,Z1001⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5624,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u49 Z2501 49),Z6652,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z285,Z3639,Z7751,Z285⟩,⟨Z1201,Z4942,Z1201,Z1201⟩,⟨(R u55 Z1993 55),Z5834,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2791 55),Z6856,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3842,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1424 32),Z5148,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2189,Z6078,Z2189,Z2189⟩,⟨Z3032,Z7010,Z3032,Z3032⟩⟩,⟨⟨(R Z745 u11 11),Z4236,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1603 96),Z5339,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),Z6319,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3189 118),(R Z7189 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z159,Z3489,Z7494,Z159⟩,⟨Z1030,Z4830,Z1030,Z1030⟩,⟨Z1863,Z5712,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6728,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z302,Z3670,Z7840,Z302⟩,⟨(R u96 Z1241 96),Z5020,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),Z5867,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2885,Z6887,Z2885,Z2885⟩⟩,⟨⟨(R Z588 u11 11),Z3864,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1466,Z5198,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6118,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3073,(R Z7043 u74 74),Z3073,Z3073⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4512,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z5392,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),Z6350,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7217 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3527,Z7546,Z184⟩,⟨Z1095,Z4879,Z1095,Z1095⟩,⟨Z1891,Z5746,Z1891,Z1891⟩,⟨Z2661,(R Z6756 u74 74),Z2661,Z2661⟩⟩,⟨⟨Z343,Z3735,Z343,Z343⟩,⟨(R Z1329 u25 25),Z5069,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2084,Z5960,Z2084,Z2084⟩,⟨Z2965,(R Z6915 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z638,Z3886,Z638,Z638⟩,⟨(R u32 Z1521 32),Z5260,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),Z6168,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7082,Z3105,Z3105⟩⟩,⟨⟨Z926,Z4673,Z926,Z926⟩,⟨(R u96 Z1657 96),Z5459,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z6412,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3326,(R Z7271 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z247,Z3589,Z7606,Z247⟩,⟨(R u118 Z1134 118),Z4918,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1951,Z5788,Z1951,Z1951⟩,⟨(R u49 Z2698 49),Z6796,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z377,Z3794,Z377,Z377⟩,⟨Z1395,Z5110,Z1395,Z1395⟩,⟨Z2150,Z6022,Z2150,Z2150⟩,⟨Z2997,Z6957,Z2997,Z2997⟩⟩,⟨⟨Z678,Z4124,Z678,Z678⟩,⟨(R u96 Z1559 96),Z5291,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,(R Z6212 u74 74),Z2327,Z2327⟩,⟨Z3138,Z7130,Z3138,Z3138⟩⟩,⟨⟨Z971,Z4743,Z971,Z971⟩,⟨Z1753,Z5560,Z1753,Z1753⟩,⟨(R u48 Z2471 48),Z6557,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3385,Z7409,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3446,Z7468,(R u65 Z67 65)⟩,⟨Z1014,Z4776,Z1014,Z1014⟩,⟨(R u35 Z1821 35),Z5652,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z289,Z3645,Z7766,Z289⟩,⟨(R u32 Z1210 32),Z4959,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2007,Z5852,Z2007,Z2007⟩,⟨(R u55 Z2801 55),Z6862,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨(R u75 Z545 75),Z3849,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1431 32),Z5160,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2203 35),Z6092,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3042,Z7016,Z3042,Z3042⟩⟩,⟨⟨(R u75 Z761 75),Z4341,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),Z6326,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u55 Z3222 55),(R Z7196 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3496,Z7500,(R (R Z165 u2 2) u3 3)⟩,⟨Z1036,Z4854,Z1036,Z1036⟩,⟨(R Z1867 u99 99),Z5726,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u113 Z2605 113),Z6734,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3679,Z309,Z309⟩,⟨(R u89 Z1281 89),Z5057,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2050 48),Z5871,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z6894,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z600 75),Z3869,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R Z1490 u21 21),Z5224,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),Z6132,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3078,(R Z7050 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z894,Z4572,Z894,Z894⟩,⟨(R u96 Z1645 96),Z5404,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6364,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7225 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z188,Z3533,Z7554,Z188⟩,⟨(R (R Z1119 u21 21) u54 54),Z4889,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z1896 u33 33),Z5764,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2671,(R Z6762 u74 74),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u69 69),Z3760,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1340 89),Z5075,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2110,Z5974,Z2110,Z2110⟩,⟨Z2978,Z6936,Z2978,Z2978⟩⟩,⟨⟨(R Z644 u9 9),Z3981,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1531 32),Z5264,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,(R Z6182 u74 74),Z2301,Z2301⟩,⟨Z3113,Z7089,Z3113,Z3113⟩⟩,⟨⟨(R Z931 u81 81),Z4701,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5513,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2436 112),Z6428,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3333,(R Z7280 u74 74),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z255,Z3613,Z7615,Z255⟩,⟨(R u118 Z1141 118),Z4923,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1957,Z5815,Z1957,Z1957⟩,⟨(R u118 Z2776 118),Z6804,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z383,Z3821,Z383,Z383⟩,⟨(R u89 Z1399 89),Z5127,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨Z3006,Z6964,Z3006,Z3006⟩⟩,⟨⟨Z693,Z4161,Z693,Z693⟩,⟨(R u32 Z1575 32),Z5304,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,(R Z6226 u74 74),Z2333,Z2333⟩,⟨(R Z3153 u117 117),Z7136,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z984 u81 81),Z4748,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1757,Z5564,Z1757,Z1757⟩,⟨(R u112 Z2475 112),Z6568,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3394,Z7416,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3454,Z7476,(R u65 Z115 65)⟩,⟨Z1018,Z4786,Z1018,Z1018⟩,⟨(R u35 Z1827 35),Z5671,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6712,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩⟩,⟨⟨Z293,Z3652,Z7802,Z293⟩,⟨(R u32 Z1218 32),Z4992,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z5857,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6868,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u75 Z557 75),Z3855,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1445 96),Z5182,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z6100,Z2227,Z2227⟩,⟨Z3046,Z7024,Z3046,Z3046⟩⟩,⟨⟨Z777,Z4401,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5369,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),Z6340,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3234,(R Z7202 u74 74),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z176,Z3503,Z7528,Z176⟩,⟨Z1040,Z4863,Z1040,Z1040⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨Z2645,Z6742,Z2645,Z2645⟩⟩,⟨⟨(R Z322 u3 3),Z3703,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5061,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2065 112),(R Z5887 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z6902 u74 74),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z620,Z3874,Z620,Z620⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5236,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2273 112),Z6144,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3092,Z7069,Z3092,Z3092⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4628,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),Z6380,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3318,(R Z7251 u74 74),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z192,Z3539,Z7565,Z192⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4905,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5775,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2675,Z6783,Z2675,Z2675⟩⟩,⟨⟨Z353,Z3764,Z353,Z353⟩,⟨Z1378,Z5087,Z1378,Z1378⟩,⟨(R Z2135 u73 73),Z5997,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2986,Z6944,Z2986,Z2986⟩⟩,⟨⟨Z660,Z4021,Z660,Z660⟩,⟨(R u32 Z1535 32),Z5269,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2311,(R Z6196 u74 74),Z2311,Z2311⟩,⟨Z3120,Z7097,Z3120,Z3120⟩⟩,⟨⟨Z936,Z4732,Z936,Z936⟩,⟨(R (R Z1734 u2 2) u33 33),Z5529,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2461 48),Z6446,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3351,(R Z7291 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z262,Z3617,Z7630,Z262⟩,⟨(R Z1169 u21 21),Z4928,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1963,Z5825,Z1963,Z1963⟩,⟨(R u118 Z2780 118),Z6812,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z400,Z3825,Z400,Z400⟩,⟨(R u75 Z1403 75),Z5139,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2176,Z6046,Z2176,Z2176⟩,⟨(R (R Z3021 u51 51) u57 57),Z6970,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4177,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1579 32),Z5312,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,Z6295,Z2340,Z2340⟩,⟨Z3158,Z7150,Z3158,Z3158⟩⟩,⟨⟨Z989,Z4752,Z989,Z989⟩,⟨Z1761,Z5576,Z1761,Z1761⟩,⟨(R u112 Z2479 112),Z6624,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3412,Z7422,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3433,Z7451,(R u65 Z19 65)⟩,⟨Z995,Z4760,Z995,Z995⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5591,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u112 Z2484 112),Z6641,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z270 u2 2),Z3633,Z7745,(R Z270 u2 2)⟩,⟨(R u85 Z1186 85),Z4935,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1977,Z5830,Z1977,Z1977⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6845,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,⟨(R u32 Z1418 32),Z5145,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2186 u74 74),Z6064,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3029,Z6999,Z3029,Z3029⟩⟩,⟨⟨Z738,Z4225,Z738,Z738⟩,⟨(R u96 Z1600 96),Z5336,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,Z6312,Z2345,Z2345⟩,⟨Z3181,Z7170,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3463,Z7488,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1027,Z4816,Z1027,Z1027⟩,⟨Z1857,Z5704,Z1857,Z1857⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6721,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z298 u69 69),Z3663,Z7820,(R Z298 u69 69)⟩,⟨(R u96 Z1235 96),Z5014,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2035 48),Z5863,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2866 u54 54),Z6883,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3861,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5189,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6113,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3051,Z7036,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4488,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z5378,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z6346,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3262 u119 119),(R Z7212 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨Z181,Z3512,Z7543,Z181⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4876,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1880,Z5743,Z1880,Z1880⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6750 u74 74),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,⟨Z1307,Z5066,Z1307,Z1307⟩,⟨(R u112 Z2074 112),Z5954,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R Z6910 u74 74),Z2958,Z2958⟩⟩,⟨⟨Z632,Z3879,Z632,Z632⟩,⟨(R u89 Z1511 89),Z5253,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z6162,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7079,Z3101,Z3101⟩⟩,⟨⟨Z923,Z4661,Z923,Z923⟩,⟨(R u96 Z1654 96),Z5416,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6398,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,(R Z7266 u74 74),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3574,Z7595,(R u1 Z205 1)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4913,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1946,Z5784,Z1946,Z1946⟩,⟨Z2680,Z6791,Z2680,Z2680⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5100,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2144,Z6008,Z2144,Z2144⟩,⟨Z2994,Z6952,Z2994,Z2994⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4056,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1556 96),Z5287,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2316,(R Z6206 u74 74),Z2316,Z2316⟩,⟨(R Z3130 u57 57),Z7105,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4738,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1750,Z5547,Z1750,Z1750⟩,⟨(R u48 Z2467 48),Z6542,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3373,Z7404,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3439,Z7465,(R u65 Z62 65)⟩,⟨Z1005,Z4773,Z1005,Z1005⟩,⟨Z1818,Z5625,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6664,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z286,Z3641,Z7753,Z286⟩,⟨(R u32 Z1203 32),Z4947,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 (R u35 Z1994 35) 55),Z5836,(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,⟨(R u55 Z2795 55),Z6857,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3843,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5152,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u35 Z2191 35),Z6080,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3034,Z7013,Z3034,Z3034⟩⟩,⟨⟨(R Z747 u11 11),Z4249,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1604 96),Z5342,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),Z6320,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3201 118),(R Z7192 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z160,Z3491,Z7495,Z160⟩,⟨Z1031,Z4839,Z1031,Z1031⟩,⟨Z1864,Z5713,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6730,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z303,Z3672,Z7852,Z303⟩,⟨(R u96 Z1242 96),Z5022,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),Z5868,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2891 u119 119),Z6888,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R Z590 u11 11),Z3866,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1482,Z5203,Z1482,Z1482⟩,⟨(R u48 Z2253 48),Z6119,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3074,(R Z7045 u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4533,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1642 32),Z5393,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6351,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7219 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3528,Z7549,Z185⟩,⟨Z1112,Z4880,Z1112,Z1112⟩,⟨(R Z1892 u33 33),Z5747,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2662,(R Z6757 u74 74),Z2662,Z2662⟩⟩,⟨⟨Z345,Z3756,Z345,Z345⟩,⟨(R u89 Z1335 89),Z5070,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z5962 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6916 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z3902,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z5261,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z6174 u74 74),Z2292,Z2292⟩,⟨Z3107,Z7085,Z3107,Z3107⟩⟩,⟨⟨Z927,Z4676,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5505,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6420,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3327,(R Z7272 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z249,Z3591,Z7609,Z249⟩,⟨Z1138,Z4920,Z1138,Z1138⟩,⟨(R u118 Z1953 118),Z5797,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2771 118),Z6798,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z378,Z3799,Z378,Z378⟩,⟨(R u75 Z1396 75),Z5116,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨Z2998,Z6958,Z2998,Z2998⟩⟩,⟨⟨Z679,Z4133,Z679,Z679⟩,⟨(R u96 Z1560 96),Z5293,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2328,(R Z6221 u74 74),Z2328,Z2328⟩,⟨Z3141,Z7131,Z3141,Z3141⟩⟩,⟨⟨Z972,Z4744,Z972,Z972⟩,⟨Z1754,Z5561,Z1754,Z1754⟩,⟨(R u112 Z2472 112),Z6560,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3388,Z7410,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3447,Z7471,(R u65 Z68 65)⟩,⟨Z1015,Z4777,Z1015,Z1015⟩,⟨(R u35 Z1822 35),Z5658,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2512 113),Z6705,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3647,Z7767,Z290⟩,⟨(R u32 Z1212 32),Z4969,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2018,Z5854,Z2018,Z2018⟩,⟨(R u55 Z2802 55),Z6863,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R u75 Z547 75),Z3850,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1432 32),Z5167,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u11 11),Z6094,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3043,Z7019,Z3043,Z3043⟩⟩,⟨⟨Z765,Z4349,Z765,Z765⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),Z6327,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u55 Z3225 55),(R Z7199 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩⟩,⟨⟨⟨Z172,Z3498,Z7523,Z172⟩,⟨Z1037,Z4859,Z1037,Z1037⟩,⟨(R Z1868 u99 99),Z5727,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2616 113),Z6735,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z310,Z3697,Z310,Z310⟩,⟨(R u89 Z1284 89),Z5058,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2058 112),Z5872,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6895,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z611,Z3870,Z611,Z611⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5225,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2260 48),Z6138,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3080,(R Z7051 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R Z904 u2 2),Z4596,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1646 96),Z5405,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),Z6373,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7226 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z189,Z3534,Z7555,Z189⟩,⟨(R Z1121 u54 54),Z4900,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1897 u33 33),Z5765,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2672,(R Z6763 u74 74),Z2672,Z2672⟩⟩,⟨⟨(R Z349 u69 69),Z3761,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 Z1342 89),Z5077,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2131 u73 73),Z5978,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2979,Z6939,Z2979,Z2979⟩⟩,⟨⟨Z647,Z3984,Z647,Z647⟩,⟨(R u32 Z1532 32),Z5265,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R Z6184 u74 74),Z2302,Z2302⟩,⟨Z3114,Z7092,Z3114,Z3114⟩⟩,⟨⟨(R Z932 u81 81),Z4705,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1712,Z5514,Z1712,Z1712⟩,⟨(R u112 Z2437 112),Z6440,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3335,(R Z7281 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z256,Z3614,Z7617,Z256⟩,⟨Z1148,Z4924,Z1148,Z1148⟩,⟨(R u118 Z1958 118),Z5816,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2777 118),Z6805,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z386,Z3822,Z386,Z386⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5133,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2165,(R Z6034 u74 74),Z2165,Z2165⟩,⟨Z3009,Z6965,Z3009,Z3009⟩⟩,⟨⟨Z695,Z4169,Z695,Z695⟩,⟨(R u32 Z1576 32),Z5305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,(R Z6228 u74 74),Z2334,Z2334⟩,⟨(R Z3155 u117 117),Z7145,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z985 u81 81),Z4749,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z5565,Z1758,Z1758⟩,⟨(R u112 Z2476 112),Z6602,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3395,Z7417,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3455,Z7477,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1019,Z4788,Z1019,Z1019⟩,⟨(R u35 Z1828 35),Z5681,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6714 u74 74),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z294 u69 69),Z3654,Z7805,(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z5001,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2027 u119 119),Z5859,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6871,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u75 Z558 75),Z3856,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1446 96),Z5183,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),(R Z6102 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3047,Z7025,Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4405,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1630 32),Z5370,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),Z6341,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3258 u119 119),(R Z7205 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨Z177,Z3505,Z7529,Z177⟩,⟨Z1041,Z4865,Z1041,Z1041⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨Z2646,Z6745,Z2646,Z2646⟩⟩,⟨⟨(R Z323 u3 3),Z3704,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5062,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2067 112),Z5895,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),(R Z6903 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z621,Z3875,Z621,Z621⟩,⟨(R u89 Z1505 89),Z5237,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2274 112),Z6146,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3093,Z7072,Z3093,Z3093⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4629,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5411,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),Z6390,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3319,(R Z7254 u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z193,Z3540,Z7566,Z193⟩,⟨(R u85 Z1126 85),Z4906,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5776,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2676,Z6785,Z2676,Z2676⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨(R (R Z1381 u11 11) u25 25),Z5089,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨Z2988,Z6945,Z2988,Z2988⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4029,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5272,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,(R Z6201 u74 74),Z2312,Z2312⟩,⟨Z3121,Z7099,Z3121,Z3121⟩⟩,⟨⟨Z941,Z4733,Z941,Z941⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5531,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6448,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3352,(R Z7292 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z263,Z3618,Z7631,Z263⟩,⟨(R u85 Z1175 85),Z4929,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u118 Z1967 118),Z5826,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6817,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z403,Z3826,Z403,Z403⟩,⟨Z1404,Z5140,Z1404,Z1404⟩,⟨Z2179,Z6048,Z2179,Z2179⟩,⟨(R (R Z3023 u51 51) u57 57),Z6993,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4185,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1580 32),Z5330,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,Z6296,Z2341,Z2341⟩,⟨Z3164,Z7151,Z3164,Z3164⟩⟩,⟨⟨Z990,Z4753,Z990,Z990⟩,⟨Z1762,Z5581,Z1762,Z1762⟩,⟨(R u112 Z2480 112),Z6626,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3417,Z7445,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7452,(R u65 Z23 65)⟩,⟨Z997,Z4763,Z997,Z997⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5597,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u112 Z2485 112),Z6644,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3635,Z7746,(R Z272 u2 2)⟩,⟨(R u85 Z1188 85),Z4936,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 (R u35 Z1989 35) 55),Z5831,(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,⟨(R u55 Z2789 55),Z6846,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z475,Z3831,Z475,Z475⟩,⟨(R u32 Z1419 32),Z5146,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2187 u74 74),Z6074,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3030,Z7000,Z3030,Z3030⟩⟩,⟨⟨Z739,Z4228,Z739,Z739⟩,⟨(R u96 Z1601 96),Z5337,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,Z6317,Z2346,Z2346⟩,⟨(R Z3182 u54 54),Z7171,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z7491,Z141⟩,⟨Z1028,Z4818,Z1028,Z1028⟩,⟨Z1858,Z5706,Z1858,Z1858⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6723,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z299,Z3665,Z7822,Z299⟩,⟨(R u96 Z1236 96),Z5016,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),Z5864,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2878 118),(R Z6884 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3862,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5192,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),Z6114,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z7038 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4493,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1637 32),Z5381,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2385 112),Z6348,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,(R Z7213 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z182,Z3514,Z7544,Z182⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4877,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1881,Z5744,Z1881,Z1881⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6751 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z335,Z3719,Z335,Z335⟩,⟨Z1327,Z5067,Z1327,Z1327⟩,⟨(R u112 Z2076 112),Z5956,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,(R Z6911 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,⟨(R u85 Z1512 85),Z5258,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),Z6164,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z7080,Z3103,Z3103⟩⟩,⟨⟨Z924,Z4665,Z924,Z924⟩,⟨(R u96 Z1655 96),Z5417,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6400,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3324,(R Z7269 u74 74),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3575,Z7596,(R u1 Z207 1)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4915,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R Z1948 u54 54),Z5785,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6792,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z372,Z3774,Z372,Z372⟩,⟨(R u89 Z1390 89),Z5104,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨Z2995,Z6953,Z2995,Z2995⟩⟩,⟨⟨Z676,Z4093,Z676,Z676⟩,⟨(R u96 Z1557 96),Z5288,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,(R Z6208 u74 74),Z2319,Z2319⟩,⟨(R Z3131 u57 57),Z7106,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z967,Z4740,Z967,Z967⟩,⟨Z1751,Z5548,Z1751,Z1751⟩,⟨(R u48 Z2468 48),Z6544,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3441,Z7466,(R u65 Z64 65)⟩,⟨Z1010,Z4774,Z1010,Z1010⟩,⟨(R u35 Z1819 35),Z5637,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z287,Z3642,Z7756,Z287⟩,⟨(R u32 Z1206 32),Z4953,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 (R u35 Z1996 35) 55),Z5837,(R u55 (R u35 Z1996 35) 55),(R u55 (R u35 Z1996 35) 55)⟩,⟨(R u55 Z2796 55),Z6860,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3847,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5156,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2200 35),Z6089,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3035,Z7014,Z3035,Z3035⟩⟩,⟨⟨Z748,Z4288,Z748,Z748⟩,⟨(R u96 Z1605 96),Z5353,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),Z6322,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,(R Z7194 u74 74),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z161,Z3493,Z7498,Z161⟩,⟨Z1034,Z4848,Z1034,Z1034⟩,⟨(R Z1865 u99 99),Z5718,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u113 Z2558 113),(R Z6731 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z304,Z3675,Z304,Z304⟩,⟨(R u96 Z1245 96),Z5053,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z5869,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z6891,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z591,Z3867,Z591,Z591⟩,⟨(R (R Z1487 u21 21) u25 25),Z5211,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2254 48),Z6120,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3075,(R Z7046 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1643 96),Z5394,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6352,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7220 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3530,Z7550,Z186⟩,⟨(R Z1116 u21 21),Z4881,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1893 u33 33),Z5752,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2664,(R Z6758 u74 74),Z2664,Z2664⟩⟩,⟨⟨Z346,Z3758,Z346,Z346⟩,⟨(R u89 Z1337 89),Z5071,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z5964 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6932,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z640 u9 9),Z3954,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1523 32),Z5262,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6178 u74 74),Z2295,Z2295⟩,⟨Z3108,Z7087,Z3108,Z3108⟩⟩,⟨⟨Z928,Z4693,Z928,Z928⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5508,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2434 112),Z6422,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3328,(R Z7276 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z250,Z3594,Z7610,Z250⟩,⟨(R u118 Z1139 118),Z4921,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1955,Z5799,Z1955,Z1955⟩,⟨(R u118 Z2774 118),Z6799,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z379,Z3800,Z379,Z379⟩,⟨(R u89 Z1397 89),Z5117,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2159,Z6026,Z2159,Z2159⟩,⟨Z2999,Z6961,Z2999,Z2999⟩⟩,⟨⟨Z680,Z4148,Z680,Z680⟩,⟨(R u32 Z1573 32),Z5298,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,(R Z6224 u74 74),Z2330,Z2330⟩,⟨Z3147,Z7134,Z3147,Z3147⟩⟩,⟨⟨Z980,Z4746,Z980,Z980⟩,⟨Z1755,Z5562,Z1755,Z1755⟩,⟨(R u112 Z2473 112),Z6564,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3392,Z7413,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3451,Z7472,(R u65 Z71 65)⟩,⟨Z1016,Z4778,Z1016,Z1016⟩,⟨(R u35 Z1824 35),Z5668,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2513 113),Z6708,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3649,Z7768,Z291⟩,⟨(R u32 Z1215 32),Z4971,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z5855,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u55 Z2803 55),Z6866,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨(R u75 Z548 75),Z3852,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1440 96),Z5171,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2218,Z6096,Z2218,Z2218⟩,⟨Z3044,Z7020,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z768 75),Z4389,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1627 32),Z5363,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),Z6328,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u55 Z3226 55),(R Z7200 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩⟩,⟨⟨⟨Z173,Z3500,Z7524,Z173⟩,⟨Z1038,Z4860,Z1038,Z1038⟩,⟨(R Z1869 u99 99),Z5730,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2626 u99 99) u119 119),Z6738,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨Z320,Z3699,Z320,Z320⟩,⟨(R u89 Z1287 89),Z5059,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2061 112),Z5875,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2930 113),Z6898,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z617 u74 74),Z3871,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u85 Z1500 85),Z5227,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2261 48),Z6140,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3081,(R Z7052 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R Z905 u50 50),Z4601,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1647 96),Z5407,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),Z6376,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7249 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z190,Z3536,Z7556,Z190⟩,⟨(R u85 Z1122 85),Z4903,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1899,Z5767,Z1899,Z1899⟩,⟨Z2673,Z6779,Z2673,Z2673⟩⟩,⟨⟨(R Z350 u69 69),Z3762,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1359 u74 74),Z5078,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2133 u73 73),Z5990,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2984,Z6940,Z2984,Z2984⟩⟩,⟨⟨Z648,Z3993,Z648,Z648⟩,⟨(R u32 Z1533 32),Z5266,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6193 u74 74),Z2304,Z2304⟩,⟨Z3115,Z7093,Z3115,Z3115⟩⟩,⟨⟨(R Z933 u81 81),Z4717,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1723,Z5524,Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6442,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3337,(R Z7282 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z257,Z3615,Z7620,Z257⟩,⟨(R u55 Z1155 55),Z4926,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u118 Z1960 118),Z5823,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2778 118),Z6810,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨(R u89 Z1401 89),Z5137,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,(R Z6036 u74 74),Z2167,Z2167⟩,⟨Z3018,Z6968,Z3018,Z3018⟩⟩,⟨⟨Z697,Z4172,Z697,Z697⟩,⟨(R u32 Z1577 32),Z5306,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6230 u74 74),Z2338,Z2338⟩,⟨(R Z3156 u117 117),Z7146,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z986 u81 81),Z4750,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z5573,Z1759,Z1759⟩,⟨(R u112 Z2477 112),Z6604,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3397,Z7420,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3456,Z7478,(R u65 Z117 65)⟩,⟨Z1023,Z4792,Z1023,Z1023⟩,⟨Z1834,Z5684,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6716,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3656,Z7807,(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z5002,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z5860,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6873,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3857,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5184,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2231 75),(R Z6104 u74 74),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3048,Z7026,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4417,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5374,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z6342,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3259 u119 119),(R Z7207 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z178,Z3506,Z7530,Z178⟩,⟨(R u85 Z1070 85),Z4866,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1874,Z5740,Z1874,Z1874⟩,⟨Z2647,Z6746,Z2647,Z2647⟩⟩,⟨⟨(R Z326 u3 3),Z3706,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5063,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2070 112),Z5943,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6904 u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z622,Z3876,Z622,Z622⟩,⟨(R u85 Z1507 85),Z5240,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6148,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3094,Z7074,Z3094,Z3094⟩⟩,⟨⟨Z920,Z4632,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5412,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2408 48),Z6392,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3320,(R Z7255 u74 74),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3542,Z7589,(R u1 Z195 1)⟩,⟨(R u85 Z1127 85),Z4908,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5777,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2677,Z6786,Z2677,Z2677⟩⟩,⟨⟨Z356,Z3767,Z356,Z356⟩,⟨(R Z1382 u25 25),Z5091,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2139,Z5999,Z2139,Z2139⟩,⟨Z2989,Z6946,Z2989,Z2989⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4045,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5278,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,(R Z6202 u74 74),Z2313,Z2313⟩,⟨Z3125,Z7100,Z3125,Z3125⟩⟩,⟨⟨(R Z958 u51 51),Z4734,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5534,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2464 48),Z6537,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3357,Z7398,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z267,Z3619,Z7632,Z267⟩,⟨(R u85 Z1177 85),Z4932,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1968,Z5827,Z1968,Z1968⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6840,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z404,Z3827,Z404,Z404⟩,⟨(R u75 Z1406 75),Z5141,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2183,Z6050,Z2183,Z2183⟩,⟨(R (R Z3025 u51 51) u57 57),Z6994,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z721,Z4197,Z721,Z721⟩,⟨(R u32 Z1581 32),Z5332,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨Z3165,Z7155,Z3165,Z3165⟩⟩,⟨⟨Z991,Z4754,Z991,Z991⟩,⟨Z1763,Z5583,Z1763,Z1763⟩,⟨(R u112 Z2481 112),Z6628,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3418,Z7446,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37708 ok37708)
