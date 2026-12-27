import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s11587 : Store4 := (node (node (node (node (node (lf 90117) (lf 59929625469003) (lf 3359103) (lf 90117)) (node (lf 12819095703) (lf 14832853197) (lf 10805690382) (lf 12819095703)) (node (lf 1071961176731410574) (lf 139654084812974) (lf 90170020102166) (lf 1071961176731410574)) (node (lf 12685107379) (lf 68727732019261) (lf 135255903092846) (lf 12685107379))) (node (node (lf 1671312) (lf 14027399313) (lf 16912449564) (lf 1671312)) (node (lf 28589986979844) (lf 1827025) (lf 17248911468) (lf 28589986979844)) (node (lf 102266796671155) (lf 2007157) (lf 11006427172) (lf 102266796671155)) (node (lf 12685058221) (lf 140204578824383) (lf 12685058221) (lf 12685058221))) (node (node (lf 14026940553) (lf 65426781003799) (lf 9298239956233342550032) (lf 14026940553)) (node (lf 11342749833) (lf 65978214719528) (lf 1157560360137310318) (lf 11342749833)) (node (lf 134702859460773) (lf 139654621749462) (lf 129754318340146) (lf 134702859460773)) (node (lf 96718788214909369626001440) (lf 3482023) (lf 96718788214909369626001440) (lf 96718788214909369626001440))) (node (node (lf 10330573028833030774792) (lf 16711885001) (lf 9150503897146556252218) (lf 10330573028833030774792)) (node (lf 7315234853) (lf 61579966644268) (lf 90169483231246) (lf 7315234853)) (node (lf 16577454263) (lf 9445854496202495295672) (lf 671818) (lf 16577454263)) (node (lf 57729796874311) (lf 3457353) (lf 57729796874311) (lf 57729796874311)))) (node (node (node (lf 40134926016521) (lf 129757137731789) (lf 9663905808) (lf 40134926016521)) (node (lf 8191210140627843072142) (lf 6376054863) (lf 11007172644) (lf 8191210140627843072142)) (node (lf 11879702697) (lf 1974385) (lf 10066935830) (lf 11879702697)) (node (lf 138001528610995) (lf 114852675792886373586534460) (lf 137447141359686) (lf 138001528610995))) (node (node (lf 96217938927759) (lf 6040485971) (lf 11677581358) (lf 96217938927759)) (node (lf 11544101029) (lf 2105565) (lf 17247584326) (lf 11544101029)) (node (lf 1482805) (lf 138555110105300) (lf 129753378816036) (lf 1482805)) (node (lf 8523341883) (lf 9445881518900173848766) (lf 8523341883) (lf 8523341883))) (node (node (lf 14228553880) (lf 135254427492502) (lf 7527172396562072010796) (lf 14228553880)) (node (lf 12416524425) (lf 136905372803241) (lf 9127378952) (lf 12416524425)) (node (lf 1499191) (lf 2039929) (lf 97861501501490) (lf 1499191)) (node (lf 2105535) (lf 3490065) (lf 2105535) (lf 2105535))) (node (node (lf 14563877001) (lf 52232909905995) (lf 9298077857433082495048) (lf 14563877001)) (node (lf 12684992677) (lf 138554371571884) (lf 9530032142) (lf 12684992677)) (node (lf 12416639145) (lf 68727731871803) (lf 16375513162) (lf 12416639145)) (node (lf 128107132035209) (lf 3408225) (lf 128107132035209) (lf 128107132035209)))) (node (node (node (lf 109961364504713) (lf 61028197556239) (lf 10603446300) (lf 109961364504713)) (node (lf 270361) (lf 14967070879) (lf 573473) (lf 270361)) (node (lf 11879686289) (lf 111225898279995991998988336) (lf 135249997512726) (lf 11879686289)) (node (lf 1548349) (lf 139105067180253) (lf 8781713156148537688168) (lf 1548349))) (node (node (lf 95668115996815) (lf 1531287651155116117) (lf 16912449614) (lf 95668115996815)) (node (lf 1425576) (lf 1777825) (lf 137447141326881) (lf 1425576)) (node (lf 12685058227) (lf 2023543) (lf 90165456977956) (lf 12685058227)) (node (lf 12819325087) (lf 1056889) (lf 12819325087) (lf 12819325087))) (node (node (lf 100615985504407) (lf 5973385241) (lf 9150666019036560490540) (lf 100615985504407)) (node (lf 8560118009301034107016) (lf 136355079848104) (lf 130851011411976) (lf 8560118009301034107016)) (node (lf 12416639155) (lf 136905775554793) (lf 606278) (lf 12416639155)) (node (lf 1515697) (lf 3473693) (lf 1515697) (lf 1515697))) (node (node (lf 1786014) (lf 137453853442267) (lf 8855419052257054507084) (lf 1786014)) (node (lf 1433647) (lf 69826572574767) (lf 129751902421006) (lf 1433647)) (node (lf 12416622745) (lf 139654890217690) (lf 15838576722) (lf 12416622745)) (node (lf 1044953874766045320) (lf 3539297) (lf 1044953874766045320) (lf 1044953874766045320)))) (node (node (node (lf 5033287691) (lf 5436448841) (lf 14227767324) (lf 5033287691)) (node (lf 1319057) (lf 778273) (lf 1318986) (lf 1319057)) (node (lf 32439284441139) (lf 132507057856689) (lf 1098960780235718678) (lf 32439284441139)) (node (lf 8389107741) (lf 115457138711704186097745982) (lf 8389107741) (lf 8389107741))) (node (node (lf 9731956873) (lf 65426915254355) (lf 138554572243056) (lf 9731956873)) (node (lf 57727112224777) (lf 1908841) (lf 141303216980050) (lf 57727112224777)) (node (lf 12416622757) (lf 65978684325942) (lf 1107975676206137380) (lf 12416622757)) (node (lf 17114325175) (lf 2105593) (lf 17114325175) (lf 17114325175))) (node (node (lf 117658348617879) (lf 16711885015) (lf 1116988373153202222) (lf 117658348617879)) (node (lf 3892674570) (lf 62129722466349) (lf 1062924286098489352) (lf 3892674570)) (node (lf 12819292339) (lf 136905641238713) (lf 15972810822) (lf 12819292339)) (node (lf 47284235075655) (lf 3391803) (lf 47284235075655) (lf 47284235075655))) (node (node (lf 1279072875734892573) (lf 8389369941) (lf 9298276037806919712880) (lf 1279072875734892573)) (node (lf 16040468655) (lf 61580100878382) (lf 137448483930126) (lf 16040468655)) (node (lf 16711622809) (lf 139654822838458) (lf 129757942218856) (lf 16711622809)) (node (lf 49483124137994) (lf 3391869) (lf 49483124137994) (lf 49483124137994))))) (node (node (node (node (lf 81924) (lf 1495254456089575501) (lf 3383707) (lf 81924)) (node (lf 14966579351) (lf 14832804045) (lf 17248141326) (lf 14966579351)) (node (lf 3288702993) (lf 16108085422) (lf 738672807764066326) (lf 3288702993)) (node (lf 138001394393267) (lf 114852675792889672658419804) (lf 137454926381166) (lf 138001394393267))) (node (node (lf 13691617424) (lf 16174948497) (lf 17046683676) (lf 13691617424)) (node (lf 28590255415300) (lf 2105567) (lf 17248927854) (lf 28590255415300)) (node (lf 12215287987) (lf 68727597867061) (lf 11006459940) (lf 12215287987)) (node (lf 16980091053) (lf 140204578693311) (lf 16980091053) (lf 16980091053))) (node (node (lf 7674638256168252850312) (lf 65426780905495) (lf 1080983764853276700) (lf 7674638256168252850312)) (node (lf 15637749925) (lf 61579698176040) (lf 78074452492296) (lf 15637749925)) (node (lf 16443220149) (lf 139654621749430) (lf 130853829984306) (lf 16443220149)) (node (lf 1564861) (lf 3514795) (lf 1564861) (lf 1564861))) (node (node (lf 10268893321) (lf 16711884953) (lf 9150666026733141884986) (lf 10268893321)) (node (lf 7315365933) (lf 68177036410924) (lf 738668408912248846) (lf 7315365933)) (node (lf 16577388695) (lf 2056315) (lf 15570108490) (lf 16577388695)) (node (lf 57729259986953) (lf 3457357) (lf 57729259986953) (lf 57729259986953)))) (node (node (node (lf 324281164477046788) (lf 61028197556295) (lf 138548129792016) (lf 324281164477046788)) (node (lf 1318945) (lf 8523604047) (lf 141298250596388) (lf 1318945)) (node (lf 11879702673) (lf 62129856946281) (lf 10067001366) (lf 11879702673)) (node (lf 16845889723) (lf 139105067245805) (lf 1108013059601662026) (lf 16845889723))) (node (node (lf 95668115996815) (lf 6040502355) (lf 138551887888456) (lf 95668115996815)) (node (lf 12080971941) (lf 1810593) (lf 17247649862) (lf 12080971941)) (node (lf 64324987412517) (lf 138555110105268) (lf 130852890460196) (lf 64324987412517)) (node (lf 8523341879) (lf 2105473) (lf 8523341879) (lf 8523341879))) (node (node (lf 1736884) (lf 135254830145686) (lf 9150503889449974857772) (lf 1736884)) (node (lf 15637881001) (lf 136355549880520) (lf 9127411720) (lf 15637881001)) (node (lf 65424767508531) (lf 66528440393833) (lf 1044932977064722482) (lf 65424767508531)) (node (lf 1548473) (lf 3522833) (lf 1548473) (lf 1548473))) (node (node (lf 7969822190145161576584) (lf 67626072694859) (lf 1080973869248528456) (lf 7969822190145161576584)) (node (lf 15906218149) (lf 1135039063399170220) (lf 9530064910) (lf 15906218149)) (node (lf 12416639129) (lf 69827243499579) (lf 16509747274) (lf 12416639129)) (node (lf 128107668906121) (lf 3440993) (lf 128107668906121) (lf 128107668906121)))) (node (node (node (lf 109962438246537) (lf 61028197523471) (lf 11543085084) (lf 109962438246537)) (node (lf 270353) (lf 17114587351) (lf 1318982) (lf 270353)) (node (lf 11879653521) (lf 132507192107241) (lf 137449020801046) (lf 11879653521)) (node (lf 8389107771) (lf 139105067180221) (lf 9076870068527682142312) (lf 8389107771))) (node (node (lf 11678236815) (lf 16443449557) (lf 138552693194836) (lf 11678236815)) (node (lf 1491112) (lf 2105553) (lf 141303082745930) (lf 1491112)) (node (lf 134702859460787) (lf 69827109511255) (lf 1071946878650204196) (lf 134702859460787)) (node (lf 17114325179) (lf 1056881) (lf 17114325179) (lf 17114325179))) (node (node (lf 118209782161559) (lf 8120901705) (lf 900815588220796974) (lf 118209782161559)) (node (lf 3959808045) (lf 1941613) (lf 134149546344456) (lf 3959808045)) (node (lf 135802102669491) (lf 136905775554777) (lf 671814) (lf 135802102669491)) (node (lf 2105521) (lf 3490077) (lf 2105521) (lf 2105521))) (node (node (lf 1786042) (lf 1810525) (lf 1117024657037197390) (lf 1786042)) (node (lf 7449600047) (lf 62129856700463) (lf 130851414065166) (lf 7449600047)) (node (lf 16711622837) (lf 139654890217658) (lf 15972810834) (lf 16711622837)) (node (lf 50033081294923) (lf 3482023) (lf 50033081294923) (lf 50033081294923)))) (node (node (node (lf 614411) (lf 7583965201) (lf 14362001436) (lf 614411)) (node (lf 29140078338053) (lf 106390194915959185433296928) (lf 2105418) (lf 29140078338053)) (node (lf 3624304691) (lf 9445818464107209818288) (lf 97867541135396) (lf 3624304691)) (node (lf 12685107381) (lf 140204578889967) (lf 12685107381) (lf 12685107381))) (node (node (lf 11879456911) (lf 65427317907539) (lf 139654083887216) (lf 11879456911)) (node (lf 57728185999369) (lf 66528037642313) (lf 1157555961956515948) (lf 57728185999369)) (node (lf 134702591025317) (lf 69277219209270) (lf 11945951282) (lf 134702591025317)) (node (lf 12819226783) (lf 2105585) (lf 12819226783) (lf 12819226783))) (node (node (lf 117659959230615) (lf 14564384921) (lf 9150666020136072118318) (lf 117659959230615)) (node (lf 3892690954) (lf 68726792233005) (lf 1107960283043282952) (lf 3892690954)) (node (lf 12282388631) (lf 9445854497302812360888) (lf 16375513158) (lf 12282388631)) (node (lf 5235081287) (lf 3375425) (lf 5235081287) (lf 5235081287))) (node (node (lf 1279072875734892573) (lf 6241820701) (lf 2105377) (lf 1279072875734892573)) (node (lf 12819226767) (lf 69276682272814) (lf 78070292201486) (lf 12819226767)) (node (lf 1531963) (lf 2072701) (lf 130857453863016) (lf 1531963)) (node (lf 49483258355722) (lf 3416479) (lf 49483258355722) (lf 49483258355722))))) (node (node (node (node (lf 2483101701) (lf 15906513101) (lf 3408255) (lf 2483101701)) (node (lf 12819095695) (lf 16980353229) (lf 88520752939030) (lf 12819095695)) (node (lf 7583703057) (lf 139654084812974) (lf 97866601611286) (lf 7583703057)) (node (lf 16845873339) (lf 114852675792889672658288700) (lf 135256305746036) (lf 16845873339))) (node (node (lf 1671340) (lf 50033618231379) (lf 138549740404776) (lf 1671340)) (node (lf 99517413531813) (lf 1810649) (lf 17248977012) (lf 99517413531813)) (node (lf 12483723443) (lf 68177774944308) (lf 11006525476) (lf 12483723443)) (node (lf 4228341815) (lf 140204310388927) (lf 4228341815) (lf 4228341815))) (node (node (lf 1474712) (lf 135254830153943) (lf 1135039055815114780) (lf 1474712)) (node (lf 11879653513) (lf 65977744687144) (lf 82472499068936) (lf 11879653513)) (node (lf 16443154597) (lf 136356019486902) (lf 135251876560946) (lf 16443154597)) (node (lf 1564857) (lf 3547567) (lf 1564857) (lf 1564857))) (node (node (lf 12416393367) (lf 1794139) (lf 8855355999663247949896) (lf 12416393367)) (node (lf 11879686309) (lf 138554573168812) (lf 738668409717555214) (lf 11879686309)) (node (lf 9076653869361651925142) (lf 69827377979483) (lf 15838576714) (lf 9076653869361651925142)) (node (lf 57730333745161) (lf 3375445) (lf 57730333745161) (lf 57730333745161)))) (node (node (node (lf 110511187435657) (lf 43435743043599) (lf 10200776728) (lf 110511187435657)) (node (lf 270367) (lf 14967070935) (lf 11945787425) (lf 270367)) (node (lf 16174686383) (lf 62129722695761) (lf 127553416003606) (lf 16174686383)) (node (lf 16845856947) (lf 139105067245789) (lf 1108015258624950346) (lf 16845856947))) (node (node (lf 10604380303) (lf 1744981) (lf 139651667968076) (lf 10604380303)) (node (lf 12081004709) (lf 1777873) (lf 141303082745926) (lf 12081004709)) (node (lf 12416622771) (lf 136355885252788) (lf 135250937036836) (lf 12416622771)) (node (lf 12819325111) (lf 1056895) (lf 12819325111) (lf 12819325111))) (node (node (lf 1237015) (lf 1777753) (lf 1080958476085739564) (lf 1237015)) (node (lf 15637749897) (lf 136355549880488) (lf 9127477256) (lf 15637749897)) (node (lf 65425170161715) (lf 66528440295513) (lf 1107983372787433522) (lf 65425170161715)) (node (lf 1548465) (lf 3408153) (lf 1548465) (lf 1548465))) (node (node (lf 14698373279) (lf 16846135515) (lf 1144024264971239496) (lf 14698373279)) (node (lf 15906349229) (lf 1957999) (lf 9530130446) (lf 15906349229)) (node (lf 16711622839) (lf 69277487677498) (lf 16778215498) (lf 16711622839)) (node (lf 127557846040777) (lf 3473761) (lf 127557846040777) (lf 127557846040777)))) (node (node (node (lf 109962438312073) (lf 5436465225) (lf 13422362652) (lf 109962438312073)) (node (lf 1319071) (lf 14967038111) (lf 1056838) (lf 1319071)) (node (lf 16174686377) (lf 132507192107185) (lf 1044917583901933590) (lf 16174686377)) (node (lf 4094009373) (lf 2089087) (lf 4094009373) (lf 4094009373))) (node (node (lf 10035389090458612408334) (lf 134155184308437) (lf 136353804124246) (lf 10035389090458612408334)) (node (lf 1491118) (lf 1712289) (lf 141303216980042) (lf 1491118)) (node (lf 12148170917) (lf 69277286588502) (lf 1125990074983956516) (lf 12148170917)) (node (lf 12819292335) (lf 2105599) (lf 12819292335) (lf 12819292335))) (node (node (lf 118209782210711) (lf 14564384981) (lf 8855337970971087274030) (lf 118209782210711)) (node (lf 3892690988) (lf 68727060930637) (lf 135249057988616) (lf 3892690988)) (node (lf 12416639127) (lf 136905775456473) (lf 15570108486) (lf 12416639127)) (node (lf 9445588753034933305504) (lf 3522845) (lf 9445588753034933305504) (lf 9445588753034933305504))) (node (node (lf 14631256222) (lf 6241869901) (lf 1144050653250650190) (lf 14631256222)) (node (lf 7449468943) (lf 69826438094895) (lf 134149948997646) (lf 7449468943)) (node (lf 12416524441) (lf 1144052860663316666) (lf 16375513170) (lf 12416524441)) (node (lf 50033081278475) (lf 3506545) (lf 50033081278475) (lf 50033081278475)))) (node (node (node (lf 13758734481) (lf 16174948557) (lf 14630469660) (lf 13758734481)) (node (lf 28590255439909) (lf 1827037) (lf 1318994) (lf 28590255439909)) (node (lf 3892740147) (lf 9445818464106941382832) (lf 801730898323456036) (lf 3892740147)) (node (lf 12685107373) (lf 140204578889951) (lf 12685107373) (lf 12685107373))) (node (node (lf 14026940559) (lf 65426781003847) (lf 138555109113976) (lf 14026940559)) (node (lf 11879653541) (lf 66528037642281) (lf 1099009158747635745) (lf 11879653541)) (node (lf 16443187381) (lf 140204444672215) (lf 11945984050) (lf 16443187381)) (node (lf 17114325151) (lf 3416479) (lf 17114325151) (lf 17114325151))) (node (node (lf 117659959279767) (lf 14564368585) (lf 9372062977818008420398) (lf 117659959279767)) (node (lf 1417261) (lf 68177238007884) (lf 9076870015751124008968) (lf 1417261)) (node (lf 16577388723) (lf 9445854497302812229816) (lf 16509747270) (lf 16577388723)) (node (lf 5771952199) (lf 3522881) (lf 5771952199) (lf 5771952199))) (node (node (lf 1302559) (lf 8389369885) (lf 10805641224) (lf 1302559)) (node (lf 16040583343) (lf 140203907735727) (lf 1044913185855422478) (lf 16040583343)) (node (lf 8254873651) (lf 68727732084845) (lf 135255768875116) (lf 8254873651)) (node (lf 1679437) (lf 3441021) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1122313) (lf 15906611405) (lf 3539327) (lf 1122313)) (node (lf 14966579343) (lf 8523604059) (lf 11006148641) (lf 14966579343)) (node (lf 11879702701) (lf 17047609518) (lf 10066903062) (lf 11879702701)) (node (lf 12819325107) (lf 114852675792889672121417788) (lf 137455463252086) (lf 12819325107))) (node (node (lf 351306061715726346) (lf 5772050515) (lf 138550008840236) (lf 351306061715726346)) (node (lf 98967590600869) (lf 1810641) (lf 17249026170) (lf 98967590600869)) (node (lf 12483739827) (lf 65978550091828) (lf 127554355527716) (lf 12483739827)) (node (lf 4228341807) (lf 9445881521099197104318) (lf 4228341807) (lf 4228341807))) (node (node (lf 1736856) (lf 122060287959190) (lf 7527172394363048755240) (lf 1736856)) (node (lf 15637815465) (lf 136905372803273) (lf 675614715862499336) (lf 15637815465)) (node (lf 9002857885867424759972) (lf 139654554370230) (lf 137450899849266) (lf 9002857885867424759972)) (node (lf 1564849) (lf 3457297) (lf 1564849) (lf 1564849))) (node (node (lf 12416393353) (lf 51133398278219) (lf 9150503904843137646664) (lf 12416393353)) (node (lf 15906250925) (lf 131957301805228) (lf 97866064740366) (lf 15906250925)) (node (lf 12416639157) (lf 69827377979451) (lf 15972810826) (lf 12416639157)) (node (lf 12101460473106039095304) (lf 3424597) (lf 12101460473106039095304) (lf 12101460473106039095304)))) (node (node (node (lf 92369178460297) (lf 61029271330891) (lf 138548666662936) (lf 92369178460297)) (node (lf 270365) (lf 17114587355) (lf 11946434610) (lf 270365)) (node (lf 11879686313) (lf 62129722695729) (lf 130851950936086) (lf 11879686313)) (node (lf 1126004373065261234) (lf 139105067245757) (lf 1108016358136594506) (lf 1126004373065261234))) (node (node (lf 11678122127) (lf 12544308438262711230546) (lf 14362001486) (lf 11678122127)) (node (lf 12215238824) (lf 2105561) (lf 141303216980038) (lf 12215238824)) (node (lf 134702591025331) (lf 138554908508340) (lf 137449960325156) (lf 134702591025331)) (node (lf 12819325103) (lf 1056893) (lf 12819325103) (lf 12819325103))) (node (node (lf 47282624069655) (lf 5973385289) (lf 1144008871808450604) (lf 47282624069655)) (node (lf 128105521160329) (lf 131957033337000) (lf 129751499767816) (lf 128105521160329)) (node (lf 65424633258007) (lf 66528440295481) (lf 1125997771565350962) (lf 65424633258007)) (node (lf 2105533) (lf 3391773) (lf 2105533) (lf 2105533))) (node (node (lf 1523870) (lf 16846151899) (lf 9298239987019668127816) (lf 1523870)) (node (lf 1062952877965025444) (lf 69826572574799) (lf 127552879132686) (lf 1062952877965025444)) (node (lf 12416622761) (lf 140204578660539) (lf 15570108498) (lf 12416622761)) (node (lf 118761216090248) (lf 3514795) (lf 118761216090248) (lf 118761216090248)))) (node (node (node (lf 122891) (lf 5436465169) (lf 639004) (lf 122891)) (node (lf 1319065) (lf 17114587295) (lf 2105414) (lf 1319065)) (node (lf 16174686353) (lf 132507191877809) (lf 1044917583901966358) (lf 16174686353)) (node (lf 8389107757) (lf 69827243729007) (lf 8389107757) (lf 8389107757))) (node (node (lf 10035389090458612408328) (lf 1761367) (lf 138552827412566) (lf 10035389090458612408328)) (node (lf 1384489) (lf 9445732885817342951584) (lf 141303753916490) (lf 1384489)) (node (lf 134702322573477) (lf 69277286588470) (lf 90165457010724) (lf 134702322573477)) (node (lf 12819292319) (lf 2105597) (lf 12819292319) (lf 12819292319))) (node (node (lf 100066162573463) (lf 14564384969) (lf 9371846805035894243374) (lf 100066162573463)) (node (lf 3087368202) (lf 68727060930605) (lf 137448081276936) (lf 3087368202)) (node (lf 16577405111) (lf 136905641238745) (lf 15838576710) (lf 16577405111)) (node (lf 47834058006599) (lf 3359035) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 156136825421853) (lf 6241820749) (lf 9298239996915272777818) (lf 156136825421853)) (node (lf 11879702671) (lf 69276749652014) (lf 135249460641806) (lf 11879702671)) (node (lf 16711622825) (lf 138555311210682) (lf 16509747282) (lf 16711622825)) (node (lf 42886054371338) (lf 3449251) (lf 42886054371338) (lf 42886054371338)))) (node (node (node (lf 1409168) (lf 14027432081) (lf 16643981340) (lf 1409168)) (node (lf 24191940468740) (lf 1827033) (lf 17248878696) (lf 24191940468740)) (node (lf 3892756531) (lf 9445818463007429755056) (lf 8781451909986754379812) (lf 3892756531)) (node (lf 16980091067) (lf 140204578824415) (lf 16980091067) (lf 16980091067))) (node (node (lf 11879456905) (lf 47834326425623) (lf 139654889193596) (lf 11879456905)) (node (lf 12416524453) (lf 65978214719560) (lf 1157559260625666158) (lf 12416524453)) (node (lf 12685058213) (lf 140204444672183) (lf 11946049586) (lf 12685058213)) (node (lf 1056825) (lf 3449251) (lf 1056825) (lf 1056825))) (node (node (lf 1253401) (lf 14564368537) (lf 7527172400960118521908) (lf 1253401)) (node (lf 7315267629) (lf 68177238007852) (lf 82472901722126) (lf 7315267629)) (node (lf 12819292311) (lf 9445854497302006923448) (lf 16778215494) (lf 12819292311)) (node (lf 5772001351) (lf 3547567) (lf 5772001351) (lf 5772001351))) (node (node (lf 10671546511) (lf 14832853205) (lf 17248092168) (lf 10671546511)) (node (lf 16040452239) (lf 17047617775) (lf 1125977980356050958) (lf 16040452239)) (node (lf 11585104751533025091634) (lf 68727732019293) (lf 134156391448686) (lf 11585104751533025091634)) (node (lf 59928820162635) (lf 3506557) (lf 59928820162635) (lf 59928820162635))))))
set_option maxRecDepth 524288 in
private def p11587 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7fe0a7814a83cf09940bd80728383006c18582f703f2036c16e839504ca05ec1bd8374817709a410781fa80f308040ff81c107da0d3c03c82bf058202ec0f342e38416077a11dc4e906d6141a11cc265098106ae13283ea83270994115417f82f613020a5c12b023505061b181410afe0d2c187819301c60ce419a8149075a06ac1cc80b50166101420380f1016e0f6406d82c102fe0b5c0a581190b920c9425e419381ae0b840c980f105760fec05a414186c605020f9c559035308ac0f981de834f078c0ee4193861e168c06b80d905c20b8c07881a7061a064c05880b7058a0d2c1a6834f097a07020a0c3e5061e035c06c80f1016a052419c8349065a0b8c0c981a880ef10040d2801b00ee0a6407880d701b605ec11d834b053203fc07e80bd028208e211dc3390612052405b80b28473156c1ef84f48283037409d80ad0152050405b80c10b9603740fe82d90586008c1e3809903a901de00d823b048208e411e823707ce01dc0fc8225060603742ad834b064e04a40564077866208040ff855b092a124414d834b07aa01dc2d7835b083d0f9e05e801b02760f9c0fc82650b3a0fac04b809500b212121f5c3d707ed0f9e09d8321017a08040ff84970926125424883d707d60fdc1f38265095d1006200857a8a4f08340fb451f80fe00aa200c5d7080113be05a80b1010a121e0b4816488030a6407f840103be1552200c555041a13ba1ebc18507ad0fde1bc837707420e3c0ea413b827616b21f2c0dd0b410f6e10f804287af062c0ea43cf82f6036205ec0f9017a02c2053c129014d08c60db8088834b069411843b381c2149a118c57b046214cc11e8227045608b4132807302f60634025851f02520472196c227023608b4094832c8463006c1b180e101b2035c07881a7076202d40a4833b06720d2c1a68227046208aa1d8c23d0ab108c6134826704620e6420083e483c3174c04f41a587ee0f3c00d85db07ae0a6407880ff01b60ecc0a481a5016602dc184834f069a038c06f822b076209a41338521090e13840e0820d03c20762184c33506120b021d9c17b07650a6605a814905310f5e2ed801b0b890a6619d8395060d06a619d8339075a06a41a7817f07ae0f641ed840505320e622edc3cf0bb308f429045cb8b9607e21e7c01b079e167e07085c4879f038400d80d701e20f3a19bc33705820e542cf43cf848208f41e745278172001404f43cf816202dc04f809d000a04a428383cf09910fde1fb85268b8b036406b817b01e217142eac14901690fde070801b01ae03c406c817b0baa02d40588149016e027409485c507ee08f42a545d582f617542e285d7847a15522eac149023202bc05b809c8ba702dc05845d181fe02c21c6c38d06ed0c0e06b82e101e20c0a2e7c0ff06d516ee0b881d48b6b056c09345b382b616ea187c30f01be0b821fdc149067104de09b83f686130e5418482fe87ef063409243f3831a16ec0a483b287e3172c11543df841a077a1d9c33b04560e54132837884a3023c201406184a20182101c27704050e1e1d7838680ef023c03b4399875a0e6201bc093006d00d60498034870b0ebc1c24383875e0e0a188c3b306210f561ef83d487c70fcc1f143e787ee0f9a1ecc3fb07b10a6e1f8829a87db0fb414d43eb87d60a6a1f4c3e905350ff61da83fc87bb0ee42d940438132010a044c09501110c761dd831c86370eec18d436187720d821d4c3b507510d7e1dc835e86bb0ee41ae435b87720d6a1d3c3b5074d088e04c82228383070414d85b507b91736161830386120c0a2e5c26500e5171619d822b072a09942e243db87b607022e4c1c107be0f722e3c07f005901f603e80748b8b0dd41bd82df0b3f0c2418044c180fe01d2257c599045608a4100823904610f2e11e81de872f00642cf41ef879607ba1b6c39706d911d612181de88e71304257823d09710ffe1dd83b507fd116623a845905e211ca2e1c23f03bd0c160788304895b01fc02e43d3847a08aa17dc39705f50dae03f803286d30dac1b483d288db12ec10584ac88a716dc172443f803607da179c2f505e610ea1ffc45308da0bc423543fd851e0ea21fac29304890fbe03380488447088c08b8042870f06641c342038432080a03dc08f032a01ea030c27b00c10f261fa83ef07910f4e1da83b7087d0efe1ff83ef07a508be1fe83bf07ce08ba2e0c19904fa16fe047807a80c3024403045bd87760ed4182443b87760ed421d447f87760ed407f830080a7014c03543c788fe125c0f1849e87830f041e3442d80c6011a1f0c3b9076a0d0411b8226879f018c02243cd87720edc0a2832a8597018c02d41ef87760ee415982af03de0b2a1e5c3bb0772033416643c5878a0f2a1e1c3bb0772030c16643bd876a10b203cc3f307c1018603083cd077a0f3c03c4389811e09f40cc838907fe0f0c1e9807a87f30fec1fc45bb831a049a2dcc07f00e116de06e80d68807100c03d431f87760c7a2dac3c507e1100e14d83cf07f60fa2200c403080116ce130835e831306240acc159024d16c61d083008b5f04e42d6c0bf015516a602285a9009516ae0ba85a984be01ae04b806a8b4f0e6c1a343d788060f5a2d2c3fb079d168e1d783b305bd16860a280ac8b3f08340fd459d87760ed417f459b825604722ccc01b03f1165e1dc83b7026e0caa2cac039005d) (ReplayFast.packedGroup 6 0x8dc1f081dd095504de05d818d026e0ee41db814d0651065611e8226829b08b415c83bb05660abc2ce8195061605340f6846a832b12e42398226829b038410583cd091504de0c682ef031a006c05d84a305720acc15780d701e205340f88136829b03740e981cf01e2053405e80ee814b0294223418d8952063425b81950b3a12d20cac0dd096602ec185843b057e0ccc0ee418d895202ec1dc83b506120d0206fc17d023d02ee1dd83b505fe02ec25180df0936063407880dd07760ee41db819508da0c2c23c801b03820b6c06b4195831a03c400d83b7076a036c0f281fa81bf065425340bb832a129c1db80bb04ca0ed41b840bb85ea0aec21d825305720eec1db83ab05660abc15482a303920b7416f821908f6037c24d8201003607ec145829b078a0f1c24b8007072e00dc05d8039088107260e482db0936078600d80d703f60bbc17984a28393166424d419581ba0eec15982a905460d8c16a843b032a0d940e4820904e211c20e4c23b032a0df416a843b06ce0d8c1dd83b905b60784231845101ba074c0e781c9031e03bc2cb84a483c30b540ca843b04ea0a2c21d81e1093509d611d819508f6094c10c837f07560fa42d2836305aa08ec21d819506ca0dfc1c082e1077616fc221419584760b5421d836307760ee41db83ab05520a8c23c825304e211dc14382dd05be086413a8445011e0654201423b85aa0eec1db843901ba12cc16a843b00360d941b380dd07760ed411d80db060a12ea16ac49b05e2037416a84a085eb037425042d585760c2c16b837d05aa0be41b382f506c603741dc82b30552074c0e781c90606063c2cb80ef0412112a181c0dd07720acc154820908c10be606e82b3055208241de42f585de12fa178c3b9076e0aec21e42ef87760ed400d830501ad029605280ee85d7030405442e185520a8c13841a58036036a06ec49b01ba03c40d2423b8036036c17981fa83ef0fe41f4418d831a0eec1dc83b508b107ce135822a81bb07bc06e41e584ca05ec1ba41e186ca006c0fd41a580360eec1db8452831b0bcc1dd83b9076a116c177845c81bb126c0c682af056607b409b83c707760edc00d81a503fa0bac06e859501ae0abc15982a3031a0aa407a80ba834b063400d8303092d06362de84a2829b0bcc1dd83b5089a0bc4227413787760ed41ff82f308aa0bbc22b40f382da0d7a071c10d0635034e18582e0818703d405f40bb8902120c15b4079813a02ec03c40bf80360c9a05dc0c3066e03c40f9407980ee01e404e856f061602ec17c820b0aa502ee0788553041602f405f40a781e2175203cc0d300ee027400d823b00f2069410580a70382152c2eb83f280f308ec07180df00ee027400d80f101e601e40fb8599041609940c6853a814f14ec09b80a680f302ec05880b701820cec03c40d3803601dc05d8339013a08ec06e80df01c602a405680b7018204a408d811d029e05340bd80d3034a082c03c85990382099427e84c10a2901e616c84950aaa124426481e103ca01e211dc0770672006c06b82f501e208ea1a4c08501f600ca19dc23d05c50ce600d821101ea0c9e0d280d683570524059413b8292047a05ec0c1016101de05e80770ae502f604e82d3017a0bdc06183c302760cda05ec077013a02f4060856f0aa606ac05f820d01fe13b205ec0bd03e60272162c0fd0b6101de05e8077013a0b1400d80d701ba030c05442c58036035c06e85590802027405480ad016e0304193857f09a20d2c0f182c4864f051404e42c1847a0fc2053c0dd05b60b642aa855b06960b0419280b7014d0a6610e831e83e7006c2db80a880ef0274169807703e60bdc06183c3027703f405982990786030c05580a9027606840ea82ab85560ad404c820900410a6605580a902ce06840ea809705560ac4133c235008d07ce19b809c817b027407883370179050602b825b048902f60a080bd0ae506ae14c80b1016e030413380bf899a078c0ed40bd81e2027400d855303e602f414c80b1016e02fc276847f0ade06ac133c1d70b9906ae0fd849d03560c9a0f9c3970b7a099424e8327017a04ec1f5414180ee0ce404e801b080207cc2cc826904ce050219cc07707610cde06180b0864f15bc1938574866b03741e7402f822e00ba11cc22d04ca08a20d2c1f705b20be204ec09d034a149204ec01b013a038406b80f501b205ec0d284ed0aa6082c23a81fb0472142a198c37706e606e41fe432d82da0d7204ec1a50a4a15cc070801b013a035c078830d0162001406684cc813b038400d85530ade035c1d980f1099a0a640588243016e142c04e806302520112193c34b016202d405b8149066d0c2611b81dc835300ec00f409580e601c4023804b030a062c04a85ba834b06940d48309003607dc105852086130c240d481a5003614ac290852709c203fc14c430f8196055405941a9834a148418481a8861b006c0014309834a1762181c20b03ed06360c6807285eb006c06b80d901e205ec05a814906760e5417a82f1060607ea0d2c01b01c2069406b80d901e203d40bd8309047708f4120823a861303c405a8149067608ac1ca82f1060709941ba837b05bd078618582c2834b038400d81a503c2035c07880e10b3e02c405b80cd013e001426842f781f2083e06380b083c3038400d823d01ae03c40f080050992033405880f101ad)) (q (ReplayFast.packedGroup 6 0x5cc10d80c70132043401740c780b20e2c194837d05ca087416c829702ad01661c5832906fa0b9410e8167050e05cc02c8161018e0ddc1b9828f03720cfc1d48165062a04ba063c19b035a063403d80b080b3087402e805904c6031c0a9805e818f05cc0dc833f02f203cc06383130751059e12c816700be0cf41fa416785020a3404b416187160ca40b38160821700cc016810b035d059e124825905ae0cf402f416186fa0e2c172821d065205840b3837906260d5c1038281012d059e1be838b05ca08741438167022a0c7408180b505fa0dca0b3c38b06520df4172821d03da07440b341ed84c207b20e8c01504c605aa0b3c38b065201ac023416186fa0e2c172821d06520a1c0b98161063209bc0b34161853e05841a3835e82cf017c15f83a302cd058614f81d082af025c131804682a70a041378096818f09bc14f805f057e0e740a980f30632031c167413382c2055c049412f825e04cc04942bb87160b9213bc18506e507461ce839f06be074418e420384ee093c1f683e304050ace0958324833306642e040c1868a0d0c0d980c08207066c17a808b056501460988050806f040c01b42b382de024a0efc21303bd015e031805684eb0e940b0827485630dec0458092855f03ec15742ab835a06de0db806e837706bc0dd806e81fb03f418381b90169030e10680c28547058c2d342238446010c10f82e6853313c427b807909d5057604c806e825b00ec015408d825a0bcc0ae808d024e06bc05a41538336054a135c01703dd08861cd82bb05460c5c14c415f855e057c0dd805683b70054007822103d90226038808900e505a610581da80f704540b48092806f00dc03d425787360c020e1c1c3039a0402125c257012d08be178804a836305dc0494179858e0f72035c17904c601aa044c1b1011108161178384835f066c0d7809283f309ac0fc41d784de0dda0ccc3bf0331072603f8058838303140648092833f095412241678336024a008c01102cd0636008837e830700441c341538022054a0b5c0110409039e00880e6829b004415941258022092a084c0110391026600881c0812f00440c64093829a0046188801101d60aaa048c20d03b5004604c8097012211f4008800f019a0ac2048c489000a0c3424c408f84c20cb2046c15d011702cc08480b480ab031407b80b080a3060c092400d801a024c047803908110036006808f00a2015420d400d801a0146046808f08210036048816b011e022c04981b700a2022410d829100e6108c204841d082e003401f8415029a07040eb819f09620d942104091811e02442064167836a0b0a029c16b00a5054e0b38302825b054c0968122871303f4157405384b6014a1c3c27f051e06321c0c06300b10dfe0da810d02990dc60c781b100e107c6037829100e501f60a280aa809f00640f84027804e09940bd807c8093013c024811a80bf0e2c1b840498252017c024437d87160ba21bdc16101f602d21bcc351065102be05b80ae86eb03ac2d0436b8226010a197c313059d0bae0de83a8840f0e2c10382be850f0e2c19741ef81ea036a0d2c17d0349030614983a6817b07bc14380bd01820bac05980ab020e06d40b7814c840f0dc40d983a8840b081410340d781c2035a1b4c01900050d9e01c802086bb0efc2e0434f8482089a0fac23f0006170c0fa822a869b0e6c1bc433781e20b82199c0b502d202c2193c039001d0c8e05880b502d2034218fc16301650b0e085814c83bb08fc0ee4207840e063201ac03505850c6e00f83db004903be0d080ee8623026400f414782de051a185c16101fa02d2020c0cd0082004e0f48012861308240ea4305804a087c00f4303835a053217fc0b5090e02c217cc0cd01650bd60d682f484a7055412980b285eb06bc05a40e781da039c0a641ab814202dc0d5811a85e7057409142f1846a097c022424b835a092a082c01701b500d6082803484fb0ebc1c4419984fa066215bc27d070d086e0de82b683b305e40ec40dd86260b3201ac21b006a0f2406e42ef81f202d2170c16301690b7e07580a885bb0c4c18040dd820a0c4201bc0dd006d0b6e1a882cc85b30a041c641818302049216bc28d048d0b560b1828a857f0e2c1bb42bd825208b402542bb87360bfa15cc351065506660cc8384856b0d44168416f82de059c059424b829a06040b2424984960a7c12442b1856a0ac40f64285850a0e2c10442b7852e0222159c0e501d20532157c15f01690aa60b580b285470bfc183810d063d0a6e056816f01510a1e0608286851703fc05a428781520684055427586860d1c12c836084a705d402b423b84d607ea100c0cd016107c610881fa80ab06dc02a8295011107be04c80970182003a0f2c017000507861cd834083b3098c1b041d5804a0084088804283a7012c023817100d5073e06580a582ae02ca04ac0a50129072605283ea838302941eb418d814a0ada0a6c0a503a904de11e81d881bb0f041e840a583de029424f40bb81c2027a052c18d05ea04dc05d84a505660aa406e8209055e0ae40f680a5029a006c1db83b503c2099406c817b06d20dd4253414d87760edc0e040a581ba0eec1dc83b703a6073c232846908ce053419182bd0892029422f4137826e0bd20e0c2d905b611ba0a6c3bb076e119416b8468826f0ee41db80bb065208b41da81370682) (ReplayFast.packedGroup 6 0x31c078802b00fe06da01ac58f0b1a162c1b380e1006901d61e9819504ca08b404a400b80be00dc0078075003602bc00581d1035e09942be809f02fe021a057c079034e133a03ac56b015e0f4c0a7826500ea027c0d384d880eb05ec08c84c101e5002e05c800b09b9017e007805f040203ec06682f9037200e4020832703d600840998185041209b403a405f837200dc00780bb029202cc05b80cb0132017c03940bb823e046c0bd812903b102be1e981e7023d017e132805f00360f4c0e8858080bf0f4c2c684db000a02ea01bc00f028e00dc02f828b0ba203fc057837b01ab095c1cd807b01830e4c13b40af825e015407f8333013201bc03bc0ff015d017e0a380ff0666003c0dc82dd06260e84029c093072603b41724037828e003c01b805300aa003c07e80ff06660c1c1cd82ff0132055a029c0ff060e0e6c0974037828e0a2c07f800f0ba2080403b82d504ae0e6c164834100be014c01b824680ef003c0a382ed0a5a148c03b85288163094c04c40af80fe13ba04fc0e101b2035400080f1013d003e016800e810f1424262800b0a1900b6036810302b2054404980f7016206a2007c02d001e14fa016c00f005a021c1b381fd015e153c0c08548815f151c282853d047e07ca043c057033500b6016837b0182021c05740c1818216e2016c00f005a150c07f812f0372173c0db402d801e043403f85b900de09940bd802d0a9a0db42a7410d844a02ba016c545067614f2007c10d005a003c1bd810d00aa00e4039801f033a07aa02bc07f02c6015a007c10d033600b402a800f024a005407d803900e6065c049419b80fe07a2086c21703860dec04380c180fe094c170816305aa01bc068810d0182066c1a881da8387085c0e18239044b0d241188224847301fc256806f029205ec08f42178b7202be03982f50359027e08f8149015e027a0b3c229019208b40a4822b008e012c11b80690286059c1a241db809609fc11740c982360af41144087835a07c413882a504fe074a016c039042e00b40438270802b04cc0b780c9002a0fbc12e81da846306b403781f1005209c41408020835b063c0cd81ac836f02d419981b705fd088e09481aa83d707041114125816a0ccc0928074801f0be4066820101f601c40b280290266003a0f4c5b903860e02096c12d06450346170831f04a603dc06840f3898e03cc28b41e383c6132a0dbc125036d04be2e880ff064604bc089851e834f08f40d3857882bf080407d82f9019a07ac0af82d106aa0592071c0cd056a07a4071422589de00ca111c00f0266024a0e1c28d04e20a94122416d83e208c20afc2f902da033416840c580c6058c170831f018a057c02b807f0201051e2958523028e082c29285c30a01069613281fd004a0cd403941478a46088c27080f50416089428d80bf034a14a42978429082e070c0bc843107220e2c0a3822e844b02342d982250a5d088e03f82e3046e0174111414180fe0504256422585f614b2111c525047a14b210dc21f0b8d084610983ca80eb130403a404f8036009e027821101ea009c135421984da0d3210bc28106cd01d60b2808500e9085600d80a6841f05ec053c0a7023d037e00b80de840b037c2b641c582260c6a093c1270a01054e297800509ad043e261800509c102c608780b081f3024c07c81528093053c02440d7838a035a101c1c504e9033e150830880cf033c033800f005201ba0fcc26f010e01c20fbc23d047e14420f6c1e5061a13aa0ecc04b047201ca0e8c20b03f5072e1cd830682d308342e140b98b2202742c940918432080a01ac1fd01a5002e00280b903c60ecc0058169012200d20e4c17701a1071e12183de837f05f404d40df82fa037a0ddc24103e506e607b820e8137000c04d80d881bf037c053c0a701b504ee09d82f8836704ac0d540a182f602840948120817f082c05f41b181c203620d7c20b0b8503761168006811f0cbc04780dc835b072c2d440e38162038c16d419982c60be20cbc19d003d064614a8070831b0a341254181803607e20bcc35d056d05ce1c7832a823b043c0d8409b813604720b3c1d906c205dc0ed416182c60b2a0acc1310301048e10683ca8207040c091415780fe01ba0a9c1c1016104ce0ba82a8825f02d41998323038e0592093c0050989045e09580f28207040c093411584ba060a086c0f702660ac202ec16300b903ce05c80050141035e0e381ba818f006c06b406d830e0562030c0cb06b20b3202dc15b00b5017e149830680b3096c01bc255008d00be1c78276801b0e4c1b94009808a097c025400787160ca41438173000e002407381b3037a01ba004c38b06e6062c073400787160ca4143817305a60c841b1837d05ca08740b38059005e017c14b81bd00120ddc16c8097049a098c13083530392016c1fe801f062a088c0498007001a064401b8199085610cc2188437081e018413d8289042a06fc12840378832108420d8415082e0ebc13c8383051208540fb400980b20df402f81bd052e0e2c1728329043a059c143817305a60c841b1819b06de024c18c8315022a045c0f682eb06a6025c139806d0012107420c841308421054112824f032e0812004c27d085610c421384250816085c004803680db10dc13e841a80bf0e2c02f402f80b20e2c017805f86e601b402f402f80b20e2c1728329050e))) (q (q (ReplayFast.packedGroup 6 0x15842b5823d001e00d41c58049002a00bc003806f06e606f407340358ad615a401180350256158c00a817b006e0d2c1ad81f10a1210d40cf842c806b166c2b440198016003c00c8035007e013c2b9403f8016003c106804f018a170c2874035807e158200cc00b03da000401a8041003215ca020c00b0246013c2c0403580561582006c00b001e07b40208039006a00341068001024615f4019c03303f50106005800f03da00d40208571018615ca020c00f001607b40208035041a000402780c50a1e08fc0fd842f04ca01640c88246808300d400681230afa030c2c040358002158401a856b007e00e601c82f9039e0664017816d00dd00fe2b3821303be170c11b81610a1100d62b283d30067079c0d8402f831600ca015c567042215aa009c23702c1003e0f6810f03da0014005800f099600fc0098035041a048c26a839b0082058c18f802b05de07241a14013807e002c0f68005001e132c106812309aa00d41cd80410712058c18f82ef06860c6c0bb811d01de00bc009822e8083170c093403f83da0014265804f09a100660f781e703a1002e00580190a3a14d406f84e2803314ec005801909fe05f410a84fa806b00d403981f104e20a9c14081d4806b0bd40c7819d039a0c6a00cc0190016157a00cc00b006a00640df4035806a162201bc14f023500d600b81be8017002c29d402b86260b1418782f700a5001e0038233004a007c0b5803f04de0422005c00b0a41008e066808f05f1002e2748035006e00ac02080cd0aa204ec0bd800b000e0e2c15f8373022a060c1ab82d0801704ec0bd80cd0082008c0058351069a086415a818d03c1008e10082f9036a010408080e3007e041c19882850045012618982c500c2039c15d4037806a00ac17c81490296156a01ac553002e154401b8051009200a401a80150aaa00dc16983630ab601542ae835b0696107c0bc82b280ab0e6c101805480af0c2c02ac0c10382029407c40518aa2005c013c0270ab101261b48550806f00dc1b48029001600e61cd8221002a03f401280f9034609da01bc55706721562019c18501f100ae0f28029800a1322009c26d0091004602880f8800700b4001400f800a1332001c003001e03fc0e585d101fe00ac00740038006154c00185610ae6006c10581d1034a10fa006c57700f215c2001c00f00220034001853b0006004c00882d3001e00a4019807f00ae027c06840298a86006c10581d1087e09a4247848d0a8a00a404881368067150c10585c30a0900a60ca85448027000c29e40118006003c009853d0a8203fc0e580108027000c29d8003001e14f42a181af0026150405f83370a09004e2a0801180f21512006c08b01fe0ccc2e8828b06f6095c1cd800c8007004c001800f0aa20044290806700360dec2ad812b0052155408b80a7099205ec01b40298052132400281aa8023003c00180130a4200442ae855b0256166c08d817b0292053c28380b109810046003822d0aba0d3c11482270a0e099411b807f057e12b42e38033030a0554008403780aa01aa01ac007045a017a009c00f015e000c0078035006e148401c85210aae073c0dc809901c201bc03f80130ab6132409580050145012604c8072806f148401b80398ab215542ab80e101a60ecc0fe8367099100de1bd81b9039e0d44049814302e500d600780030aa2002e2ab809d0ab9000e007800b00720dec00180ff051603542e8400d862a01ec04c800c8007002c007803906f6012401b805d00ce000c02a8094800700d400181b3010e00140d784d080cf001c116801b00bf08a4132820f057d01761bd81b9039e0264049815707260ddc132805e8073003c0458038805701dc199802a807301240058037001e017401c80670036029c0bd8069072602e40a58149016a02cc07d81c08173161419d857e80cf0174007801b014e02e40bd807f055e01a4129812d072603dc0494039807202e417c8201027603ec0bd806702c902e600181b302960014093814f09a9000e00d8003000a134a034c33103ae0dcc05a80fb075100e60dc830f055e00e404c809307fa003202ec00f000e08b4114826503f2081a024c00b001e01241bd803701720154014805d045a005404c8093008e0e4c034837703ae012c13681a1012e0b9410e82e880bb089c11f805d0a1102e600780bb017201d41bd81b9039e0264049839306ee0994114822d0446012a05dc075071602ec01a8563010e078c0ee40bb84460ae2024c00b006e012400740b98ad2132c08b8562809302ec05c822d000e15ac1168055047a0f4c1328039009207fc28440498092146205dc0b901ba01d40d98568817306542b540b184de0502005c00f001602be07f81cb011701dc07f83330ba200ae015811302b901760b1807f00ba022c11b81930071027e0dc807f061e057201cc07f01621302005c037001e002c04f803880d700540354013819a004c100409f80aa0dec0148095802a0264035c09300e609940b3402980aa073c10080cd03320264009c15f03f201cc037826d0052004c04b4039807200d4035801b00be079c053406b80d604a40d58075800a132a035c045026616a202fc01b03a208ac11f850e807306e40e7809900e609940ab8229045a08ac02380c9046e01ac0a48344806b01fc068400b80be00dc007800b0072015403a80350afa) (ReplayFast.packedGroup 5 0x9c4008829b001d002e003801f002e0082003c005002a0a9c156803d0042086c0e98007046a01142d5807c800f007c0028139029a021406b8030800b0004002800b003e0084074801300320a040034019801600840008005003e03a40098017850203ac104400b8016001400080190502087c10482df002a0daa005c0050002009400b80e90026005402182a7000f0a841384005802a001415282ad03aa082407582df038a007a002c005004e002c003801f060a0dac054402783a6022413f8235028a01f402281750b51001614e829f04de01c404181d3046a0dd40024023854a0a0c0e9401b802e005403781570102075404982a7055a019409e8266802f008408880248003005c0168000803300440094017826a02ac02280ad02ea05340c382ab0241005605e800280270dc40394011827e03a4056400f81260264006c08500dd002e09c80650089001e072814d01320204037400380060002002c29d019d00060008007000a1392003c005000214c40008147000a001c00585030712056c17780b5002e03c406d817b024205bc09880928017000400580050a72090c1ef8536800b001c046800109c200042968001000a048c29140058a420006003800f000213b404680050a16056c08140058aee071c2b04001801e001c000802309d6001c19d84f3000a00440874005800e07d426f815b016a02cc00d800c8003001c046800f000e079400280010026048c00884d48027001c03a8011820605640368014800300440f28001001e00ac106823b0026054a008c1e5000a003c0038019004e048c00884d4804f004403a4019801e001c00c85b30a22048c2844019800e003c00c804d049205a42b38213085d008e04684f6803308f40fb858101ea16d40bd8104801f001c00780010052154c046855d0aa20064008855f037607cc283823700c6016a00cc02709d100560a880f88023062408181510021003e0f284e8801b02dc07880a101b5002e0468007800e146c005800709c1002e003800b01be14ba005c00b000e1494291820d028e170c09183df0a0208dc151852c800f003400384e6801b001c0f6800f0016000400681bf09f10036276800d003213dc14c8023002a00bc160400d89d60004279820b0069001e003800d0a7d006601f8038801b002c00381ed0a7a0834000800d0476151a006c00b001e07b400080070a7a006410681230066151401f8540800f07b40058007000200dc00640138b060cec0d782e30b0e004c289400d80020812003c00d001e0064003803f8736015a003c00b03da00040038037841a00d2011c049004500d604d81e703f5001e00680190016)) (q (ReplayFast.packedGroup 2 0x6b40c28025035216840118093027208ba003c005000e0a440378009015a0a6c0854009800e0a44037826f000a00040748349031d001e0028015001e00940748007054a09fc023804b03a605c400d807f0215001e0078025000a002c01d800704e2025c0048139013200340a6400f800a002c01d8281003a) (ReplayFast.packedGroup 1 0x600140038071010a00042d7814c8003001c039800500e2021400a800100fe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11587 : (runProg 5 (evenMask 217) (s11587,get4 s11587 0) p11587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  intro h3 h9 h21 h34 h50 h51 h53 h57 h66 h67 h70 h74 h77 h83 h85 h103 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u77 (R u70 (R u65 Z225 65) 70) 77)
  have u6 := (R u70 Z247 70)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u78 := (R u77 (R u74 (R u70 Z702 70) 74) 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1659 97)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have u121 := (R u113 (R u97 Z2518 97) 113)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u132 := (R Z3351 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s11587 := ⟨⟨⟨⟨⟨(R u1 Z4 1),Z1932,Z3880,(R u1 Z4 1)⟩,⟨(R u77 Z762 77),(R u112 Z2376 112),(R (R Z6130 u34 34) u98 98),(R u77 Z762 77)⟩,⟨(R Z1198 u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z7310 u34 34) u98 98),(R Z1198 u85 85)⟩,⟨(R u77 Z1498 77),Z3167,(R (R Z7764 u34 34) u98 98),(R u77 Z1498 77)⟩⟩,⟨⟨(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78),(R u112 Z2074 112),(R u97 (R Z4184 u78 78) 97),(R (R u70 (R (R Z295 u66 66) u69 69) 70) u78 78)⟩,⟨(R (R (R Z907 u17 17) u50 50) u146 146),(R u112 Z2474 112),(R (R Z6552 u34 34) u98 98),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R (R Z1301 u73 73) u81 81),Z2946,(R (R (R Z7522 u34 34) u98 98) u99 99),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u96 Z1556 96),Z3252,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩,⟨⟨(R u70 Z392 70),Z2205,Z4899,(R u70 Z392 70)⟩,⟨(R u83 Z1018 83),(R (R (R Z2650 u50 50) u51 51) u180 180),Z6696,(R u83 Z1018 83)⟩,⟨Z1351,(R (R Z3046 u115 115) u121 121),(R (R Z7692 u34 34) u98 98),Z1351⟩,⟨(R u32 Z1642 32),Z3335,(R u32 Z1642 32),(R u32 Z1642 32)⟩⟩,⟨⟨(R Z591 u10 10),(R u112 Z2285 112),Z5722,(R Z591 u10 10)⟩,⟨(R u21 Z1102 21),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7085 u34 34) u98 98),(R u21 Z1102 21)⟩,⟨(R u83 Z1404 83),Z3104,(R (R (R (R Z7741 u34 34) u98 98) u101 101) u105 105),(R u83 Z1404 83)⟩,⟨Z1824,Z3656,Z1824,Z1824⟩⟩⟩,⟨⟨⟨Z160,(R (R Z1971 u98 98) u101 101),(R u97 (R Z3980 u78 78) 97),Z160⟩,⟨Z775,(R u48 Z2406 48),(R (R Z6362 u34 34) u98 98),Z775⟩,⟨(R u96 Z1232 96),Z2840,(R (R (R Z7354 u34 34) u98 98) u101 101),(R u96 Z1232 96)⟩,⟨Z1505,Z3184,(R (R Z7775 u99 99) u101 101),Z1505⟩⟩,⟨⟨Z334,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R u97 Z4392 97) u103 103),Z334⟩,⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R u112 Z2479 112),(R (R Z6572 u99 99) u101 101),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1307,(R (R Z2993 u114 114) u121 121),(R (R Z7526 u34 34) u98 98),Z1307⟩,⟨(R u32 Z1576 32),Z3262,(R u32 Z1576 32),(R u32 Z1576 32)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R (R Z2239 u99 99) u105 105),Z5464,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u83 Z1023 83),Z2672,(R (R (R Z6839 u34 34) u98 98) u99 99),(R u83 Z1023 83)⟩,⟨Z1360,Z3052,(R (R Z7697 u99 99) u101 101),Z1360⟩,⟨(R u96 Z1647 96),Z3397,(R u96 Z1647 96),(R u96 Z1647 96)⟩⟩,⟨⟨(R u74 Z606 74),Z2306,Z5759,(R u74 Z606 74)⟩,⟨(R u70 Z1138 70),(R (R Z2785 u114 114) u117 117),(R (R (R Z7128 u34 34) u98 98) u99 99),(R u70 Z1138 70)⟩,⟨(R u96 Z1444 96),Z3115,(R (R (R Z7745 u34 34) u98 98) u101 101),(R u96 Z1444 96)⟩,⟨Z1863,Z3759,Z1863,Z1863⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z1993,(R u97 (R Z4124 u78 78) 97),(R (R Z189 u66 66) u67 67)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2431 112),(R (R (R Z6533 u34 34) u98 98) u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1241 96),Z2864,(R (R Z7360 u34 34) u98 98),(R u96 Z1241 96)⟩,⟨Z1519,Z3192,Z7833,Z1519⟩⟩,⟨⟨(R (R Z351 u67 67) u103 103),(R (R Z2162 u10 10) u34 34),(R (R u97 Z4644 97) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R u112 Z2483 112),(R Z6597 u99 99),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R u74 Z1339 74),Z2999,(R (R Z7532 u99 99) u105 105),(R u74 Z1339 74)⟩,⟨(R u96 Z1601 96),(R u48 (R u32 Z3283 32) 48),(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩,⟨⟨Z544,(R u48 Z2255 48),Z5503,Z544⟩,⟨Z1041,(R (R Z2678 u114 114) u115 115),(R (R Z6844 u34 34) u98 98),Z1041⟩,⟨(R u83 Z1388 83),Z3080,(R (R (R (R Z7733 u34 34) u98 98) u99 99) u101 101),(R u83 Z1388 83)⟩,⟨(R u96 Z1652 96),Z3455,(R u96 Z1652 96),(R u96 Z1652 96)⟩⟩,⟨⟨(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78),(R (R Z2342 u101 101) u105 105),Z5807,(R (R u77 (R (R Z666 u69 69) u73 73) 77) u78 78)⟩,⟨Z1148,Z2796,(R (R Z7132 u34 34) u98 98),Z1148⟩,⟨(R u96 Z1451 96),(R (R Z3152 u117 117) u121 121),(R (R (R Z7749 u34 34) u98 98) u105 105),(R u96 Z1451 96)⟩,⟨(R Z1869 u99 99),Z3764,(R Z1869 u99 99),(R Z1869 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u48 Z2041 48),(R u97 (R Z4164 u78 78) 97),(R u1 Z207 1)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u48 Z2460 48),(R (R (R Z6538 u34 34) u98 98) u101 101),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1255,Z2879,(R Z7374 u101 101),Z1255⟩,⟨(R u32 Z1535 32),Z3235,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩,⟨⟨(R u70 Z380 70),Z2192,(R u97 Z4716 97),(R u70 Z380 70)⟩,⟨Z1005,Z2628,(R Z6640 u105 105),Z1005⟩,⟨(R u74 Z1347 74),(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7550 u105 105),(R u74 Z1347 74)⟩,⟨(R u96 Z1605 96),(R u112 (R u96 Z3309 96) 112),(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u112 Z2274 112),(R Z5563 u103 103),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z2750,(R Z6858 u101 101),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1397 83),Z3093,(R (R (R Z7737 u34 34) u98 98) u99 99),(R u83 Z1397 83)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z3591,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R u48 Z2360 48),Z5869,(R (R Z694 u10 10) u13 13)⟩,⟨(R u83 Z1181 83),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7136 u34 34) u98 98),(R u83 Z1181 83)⟩,⟨(R u96 Z1458 96),(R (R Z3157 u117 117) u121 121),(R (R Z7754 u34 34) u98 98),(R u96 Z1458 96)⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z3874,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),(R (R Z1950 u6 6) u34 34),Z3881,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R u77 Z763 77),(R u112 Z2385 112),(R (R Z6132 u34 34) u98 98),(R u77 Z763 77)⟩,⟨(R u32 Z1215 32),(R (R (R Z2836 u103 103) u115 115) u117 117),(R Z7313 u105 105),(R u32 Z1215 32)⟩,⟨Z1499,Z3179,(R (R Z7765 u34 34) u98 98),Z1499⟩⟩,⟨⟨(R u70 (R (R Z296 u66 66) u69 69) 70),(R u112 Z2076 112),(R u97 (R Z4188 u78 78) 97),(R u70 (R (R Z296 u66 66) u69 69) 70)⟩,⟨(R (R (R Z908 u17 17) u50 50) u146 146),(R u112 Z2475 112),(R (R Z6556 u34 34) u98 98),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z2959,(R (R (R Z7523 u34 34) u98 98) u101 101),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u96 Z1560 96),Z3253,(R u96 Z1560 96),(R u96 Z1560 96)⟩⟩,⟨⟨Z404,Z2209,(R Z5183 u78 78),Z404⟩,⟨(R u83 Z1019 83),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6738 u34 34) u98 98),(R u83 Z1019 83)⟩,⟨(R u74 Z1352 74),(R (R Z3047 u115 115) u121 121),(R (R Z7693 u34 34) u98 98),(R u74 Z1352 74)⟩,⟨(R u96 Z1643 96),Z3337,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨(R u74 Z593 74),(R u112 Z2287 112),Z5747,(R u74 Z593 74)⟩,⟨(R u21 Z1104 21),(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7086 u99 99),(R u21 Z1104 21)⟩,⟨(R u83 Z1406 83),Z3105,(R (R (R Z7742 u34 34) u98 98) u101 101),(R u83 Z1406 83)⟩,⟨Z1828,Z3675,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u132 132),Z1989,(R u97 Z4044 97),(R (R Z164 u3 3) u132 132)⟩,⟨Z777,(R u48 Z2409 48),(R Z6368 u99 99),Z777⟩,⟨(R u96 Z1235 96),Z2841,(R (R (R Z7355 u34 34) u98 98) u105 105),(R u96 Z1235 96)⟩,⟨(R u77 Z1508 77),Z3189,(R Z7806 u101 101),(R u77 Z1508 77)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R u97 Z4584 97),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R u112 Z2480 112),(R (R Z6576 u99 99) u105 105),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1316,(R (R Z2994 u114 114) u121 121),(R (R Z7527 u34 34) u98 98),Z1316⟩,⟨(R u32 Z1579 32),Z3264,(R u32 Z1579 32),(R u32 Z1579 32)⟩⟩,⟨⟨(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78),(R (R Z2241 u99 99) u105 105),Z5478,(R (R u74 (R (R Z510 u66 66) u73 73) 74) u78 78)⟩,⟨(R u83 Z1024 83),(R (R Z2675 u114 114) u115 115),(R (R (R Z6840 u34 34) u98 98) u101 101),(R u83 Z1024 83)⟩,⟨Z1364,Z3054,(R Z7699 u99 99),Z1364⟩,⟨(R u96 Z1648 96),Z3399,(R u96 Z1648 96),(R u96 Z1648 96)⟩⟩,⟨⟨Z616,Z2312,(R Z5764 u103 103),Z616⟩,⟨(R u70 Z1140 70),(R Z2786 u114 114),(R (R (R Z7129 u34 34) u98 98) u101 101),(R u70 Z1140 70)⟩,⟨(R u96 Z1445 96),Z3121,(R (R (R Z7746 u34 34) u98 98) u101 101),(R u96 Z1445 96)⟩,⟨Z1864,Z3760,Z1864,Z1864⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1996,(R u97 (R Z4132 u78 78) 97),(R (R Z190 u66 66) u67 67)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2433 112),(R (R (R Z6534 u34 34) u98 98) u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1244 96),Z2867,(R (R Z7361 u34 34) u98 98),(R u96 Z1244 96)⟩,⟨(R u32 Z1523 32),Z3193,Z7838,(R u32 Z1523 32)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R u74 Z2178 74),(R u97 Z4668 97),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R u112 Z2484 112),(R Z6612 u101 101),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1340,Z3005,(R Z7535 u99 99),Z1340⟩,⟨(R u96 Z1602 96),(R u48 (R u32 Z3284 32) 48),(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩,⟨⟨Z548,(R u48 Z2259 48),(R Z5543 u103 103),Z548⟩,⟨(R u21 Z1044 21),Z2734,(R (R Z6845 u34 34) u98 98),(R u21 Z1044 21)⟩,⟨Z1390,Z3081,(R (R (R (R Z7734 u34 34) u98 98) u99 99) u105 105),Z1390⟩,⟨(R u96 Z1656 96),Z3456,(R u96 Z1656 96),(R u96 Z1656 96)⟩⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78),Z2348,(R Z5832 u103 103),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u78 78)⟩,⟨(R u21 Z1163 21),Z2797,(R (R Z7133 u34 34) u98 98),(R u21 Z1163 21)⟩,⟨(R u96 Z1452 96),(R (R Z3153 u117 117) u121 121),(R (R (R Z7750 u34 34) u98 98) u105 105),(R u96 Z1452 96)⟩,⟨Z1873,Z3830,Z1873,Z1873⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),(R u48 Z2050 48),(R u97 (R Z4168 u78 78) 97),(R u21 (R u1 Z213 1) 21)⟩,⟨Z900,(R u48 Z2471 48),(R (R (R Z6540 u34 34) u98 98) u101 101),Z900⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2890,(R (R Z7512 u34 34) u98 98),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u96 Z1546 96),Z3248,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩,⟨⟨(R u70 Z382 70),Z2201,(R u97 Z4720 97),(R u70 Z382 70)⟩,⟨Z1009,Z2645,Z6676,Z1009⟩,⟨Z1348,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z7688 u34 34) u98 98) u99 99),Z1348⟩,⟨(R u96 Z1606 96),(R u112 (R u96 Z3310 96) 112),(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u112 Z2275 112),Z5581,(R (R Z562 u67 67) u73 73)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z2754,(R Z6861 u101 101),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1400 83),Z3100,(R (R (R Z7738 u34 34) u98 98) u99 99),(R u83 Z1400 83)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z3614,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R u48 Z2361 48),(R (R Z5914 u34 34) u98 98),(R (R Z697 u6 6) u10 10)⟩,⟨(R u83 Z1191 83),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7137 u99 99) u101 101),(R u83 Z1191 83)⟩,⟨Z1466,Z3158,(R (R Z7755 u34 34) u98 98),Z1466⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z3875,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u70 Z1966 70),Z3882,(R u1 Z38 1)⟩,⟨(R u77 Z764 77),(R u112 Z2388 112),(R Z6258 u99 99),(R u77 Z764 77)⟩,⟨(R u32 Z1221 32),(R (R Z2838 u103 103) u115 115),(R (R Z7343 u34 34) u98 98),(R u32 Z1221 32)⟩,⟨(R u77 Z1502 77),Z3181,(R (R Z7766 u34 34) u98 98),(R u77 Z1502 77)⟩⟩,⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78),Z2084,(R u97 Z4308 97),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u78 78)⟩,⟨Z920,(R u112 Z2477 112),(R (R Z6560 u34 34) u98 98),Z920⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z7524 u34 34) u98 98) u105 105),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u32 Z1573 32),Z3255,(R u32 Z1573 32),(R u32 Z1573 32)⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78),(R (R Z2236 u99 99) u105 105),(R Z5188 u78 78),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u78 78)⟩,⟨(R u83 Z1021 83),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z6769 u34 34) u98 98),(R u83 Z1021 83)⟩,⟨(R u74 Z1353 74),(R (R Z3049 u115 115) u121 121),(R (R Z7695 u34 34) u98 98),(R u74 Z1353 74)⟩,⟨(R u96 Z1644 96),Z3339,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R u74 Z594 74),Z2295,Z5757,(R u74 Z594 74)⟩,⟨(R u70 Z1133 70),(R (R Z2782 u114 114) u117 117),(R Z7088 u105 105),(R u70 Z1133 70)⟩,⟨Z1409,Z3108,(R (R (R Z7743 u34 34) u98 98) u101 101),Z1409⟩,⟨Z1838,Z3707,Z1838,Z1838⟩⟩⟩,⟨⟨⟨Z185,Z1990,(R u97 (R Z4052 u78 78) 97),Z185⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2428 112),(R (R Z6493 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1236 96),Z2852,(R (R Z7356 u34 34) u98 98),(R u96 Z1236 96)⟩,⟨(R u77 Z1511 77),Z3190,(R Z7810 u101 101),(R u77 Z1511 77)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),Z2136,(R u97 Z4620 97),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R u112 Z2481 112),(R Z6584 u99 99),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u74 Z1336 74),(R (R Z2996 u114 114) u121 121),(R (R Z7529 u34 34) u98 98),(R u74 Z1336 74)⟩,⟨(R u96 Z1599 96),(R u48 (R u32 Z3274 32) 48),(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩,⟨⟨Z512,Z2242,(R Z5484 u103 103),Z512⟩,⟨(R u83 Z1025 83),(R (R Z2676 u114 114) u115 115),(R (R (R Z6841 u34 34) u98 98) u105 105),(R u83 Z1025 83)⟩,⟨Z1373,Z3060,(R Z7703 u99 99),Z1373⟩,⟨(R u96 Z1649 96),Z3433,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨(R u77 Z660 77),(R u77 Z2331 77),(R Z5767 u103 103),(R u77 Z660 77)⟩,⟨(R u70 Z1141 70),Z2787,(R (R (R Z7130 u34 34) u98 98) u105 105),(R u70 Z1141 70)⟩,⟨(R u96 Z1446 96),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7747 u34 34) u98 98) u101 101),(R u96 Z1446 96)⟩,⟨(R (R Z1865 u98 98) u99 99),Z3761,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u48 Z2035 48),(R u97 (R Z4152 u78 78) 97),(R (R Z191 u66 66) u67 67)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2434 112),(R (R (R Z6535 u34 34) u98 98) u99 99),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1245 96),Z2870,(R Z7364 u99 99),(R u96 Z1245 96)⟩,⟨(R u32 Z1533 32),Z3211,(R u32 Z1533 32),(R u32 Z1533 32)⟩⟩,⟨⟨(R Z377 u6 6),(R (R Z2183 u98 98) u105 105),(R u97 Z4684 97),(R Z377 u6 6)⟩,⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R u112 Z2485 112),(R Z6616 u101 101),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨(R u74 Z1341 74),(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7538 u99 99),(R u74 Z1341 74)⟩,⟨(R u96 Z1603 96),(R u112 (R u96 Z3300 96) 112),(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩,⟨⟨Z557,(R u112 Z2269 112),Z5547,Z557⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z2748,(R (R Z6846 u34 34) u98 98),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1394 83),Z3086,(R (R (R Z7735 u34 34) u98 98) u99 99),(R u83 Z1394 83)⟩,⟨(R u96 Z1658 96),Z3458,(R u96 Z1658 96),(R u96 Z1658 96)⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u48 Z2350 48),(R Z5836 u103 103),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u21 Z1164 21),Z2807,(R (R Z7134 u34 34) u98 98),(R u21 Z1164 21)⟩,⟨(R u96 Z1456 96),(R Z3155 u117 117),(R (R (R Z7751 u34 34) u98 98) u105 105),(R u96 Z1456 96)⟩,⟨Z1886,Z3831,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),(R u112 Z2070 112),(R u97 (R Z4172 u78 78) 97),(R u70 Z289 70)⟩,⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R u112 Z2472 112),(R (R (R Z6542 u34 34) u98 98) u105 105),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2891,(R Z7513 u99 99),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u96 Z1547 96),Z3249,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩,⟨⟨(R u70 Z383 70),Z2203,(R u97 Z4724 97),(R u70 Z383 70)⟩,⟨(R u83 Z1016 83),Z2646,Z6689,(R u83 Z1016 83)⟩,⟨(R u74 Z1349 74),Z3031,(R (R (R Z7689 u34 34) u98 98) u101 101),(R u74 Z1349 74)⟩,⟨(R u96 Z1608 96),Z3331,(R u96 Z1608 96),(R u96 Z1608 96)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u112 Z2279 112),Z5585,(R (R Z564 u67 67) u73 73)⟩,⟨Z1095,(R (R (R Z2755 u50 50) u53 53) u182 182),Z6879,Z1095⟩,⟨(R u83 Z1401 83),Z3101,(R (R (R Z7739 u34 34) u98 98) u99 99),(R u83 Z1401 83)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z3619,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨Z724,(R u48 Z2364 48),(R (R Z5990 u34 34) u98 98),Z724⟩,⟨(R u83 Z1192 83),Z2822,(R Z7139 u99 99),(R u83 Z1192 83)⟩,⟨(R u21 Z1484 21),Z3163,(R (R Z7761 u34 34) u98 98),(R u21 Z1484 21)⟩,⟨Z1924,Z3876,Z1924,Z1924⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u70 Z1970 70),Z3886,Z141⟩,⟨(R u77 Z765 77),(R u48 Z2404 48),(R (R Z6361 u34 34) u98 98),(R u77 Z765 77)⟩,⟨(R u96 Z1229 96),(R (R (R Z2839 u103 103) u115 115) u117 117),(R (R (R Z7353 u34 34) u98 98) u99 99),(R u96 Z1229 96)⟩,⟨(R u77 Z1504 77),Z3182,(R (R Z7768 u34 34) u98 98),(R u77 Z1504 77)⟩⟩,⟨⟨(R (R Z326 u3 3) u135 135),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R u97 Z4364 97),(R (R Z326 u3 3) u135 135)⟩,⟨(R (R Z930 u66 66) u81 81),(R u112 Z2478 112),(R (R Z6568 u34 34) u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R Z7525 u34 34) u98 98),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u32 Z1574 32),Z3261,(R u32 Z1574 32),(R u32 Z1574 32)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78),(R (R Z2237 u99 99) u105 105),Z5373,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u78 78)⟩,⟨(R u83 Z1022 83),Z2671,(R Z6771 u101 101),(R u83 Z1022 83)⟩,⟨Z1355,(R (R Z3051 u115 115) u121 121),(R (R Z7696 u34 34) u98 98),Z1355⟩,⟨(R u96 Z1645 96),Z3395,(R u96 Z1645 96),(R u96 Z1645 96)⟩⟩,⟨⟨(R u74 Z605 74),Z2300,Z5758,(R u74 Z605 74)⟩,⟨(R u70 Z1137 70),(R (R Z2783 u114 114) u117 117),(R (R Z7118 u34 34) u98 98),(R u70 Z1137 70)⟩,⟨(R u96 Z1440 96),Z3109,(R (R (R Z7744 u34 34) u98 98) u101 101),(R u96 Z1440 96)⟩,⟨(R Z1840 u34 34),Z3710,(R Z1840 u34 34),(R Z1840 u34 34)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1991,(R u97 Z4116 97),(R (R Z188 u66 66) u67 67)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2430 112),(R (R Z6495 u34 34) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1238 96),Z2853,(R (R Z7358 u34 34) u98 98),(R u96 Z1238 96)⟩,⟨(R Z1514 u85 85),Z3191,(R Z7813 u101 101),(R Z1514 u85 85)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z2159 u10 10),(R (R u97 Z4628 97) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,⟨(R (R u83 (R Z984 u81 81) 83) u115 115),(R u112 Z2482 112),(R Z6588 u99 99),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1337,(R (R Z2997 u114 114) u121 121),(R (R Z7530 u34 34) u98 98),Z1337⟩,⟨(R u96 Z1600 96),(R u48 (R u32 Z3280 32) 48),(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R u48 Z2253 48),(R Z5487 u103 103),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1035,(R (R Z2677 u114 114) u115 115),(R (R Z6843 u34 34) u98 98),Z1035⟩,⟨Z1376,Z3061,(R Z7704 u99 99),Z1376⟩,⟨(R u96 Z1651 96),Z3452,(R u96 Z1651 96),(R u96 Z1651 96)⟩⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78),(R u77 Z2337 77),Z5784,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u78 78)⟩,⟨(R Z1143 u85 85),Z2795,(R (R Z7131 u34 34) u98 98),(R Z1143 u85 85)⟩,⟨(R u96 Z1450 96),Z3147,(R (R (R Z7748 u34 34) u98 98) u105 105),(R u96 Z1450 96)⟩,⟨(R (R Z1866 u98 98) u99 99),Z3763,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R u48 Z2039 48),(R (R u97 (R Z4160 u78 78) 97) u103 103),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2437 112),(R (R (R Z6536 u34 34) u98 98) u99 99),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1247 96),Z2876,(R Z7371 u101 101),(R u96 Z1247 96)⟩,⟨(R u32 Z1534 32),Z3222,(R u32 Z1534 32),(R u32 Z1534 32)⟩⟩,⟨⟨(R Z379 u6 6),Z2189,(R u97 Z4688 97),(R Z379 u6 6)⟩,⟨Z989,(R u112 Z2487 112),(R Z6624 u101 101),Z989⟩,⟨Z1342,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7539 u101 101) u105 105),Z1342⟩,⟨(R u96 Z1604 96),(R u112 (R u96 Z3306 96) 112),(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u112 Z2273 112),Z5550,(R (R Z559 u67 67) u73 73)⟩,⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z2749,(R (R Z6847 u34 34) u98 98),(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R u83 Z1395 83),Z3092,(R (R (R Z7736 u34 34) u98 98) u99 99),(R u83 Z1395 83)⟩,⟨Z1770,Z3589,Z1770,Z1770⟩⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),(R u48 Z2359 48),Z5864,(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u83 Z1180 83),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7135 u34 34) u98 98),(R u83 Z1180 83)⟩,⟨(R u96 Z1457 96),(R (R Z3156 u117 117) u121 121),(R (R (R Z7752 u34 34) u98 98) u105 105),(R u96 Z1457 96)⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z3861,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78),(R u112 Z2071 112),(R u97 (R Z4180 u78 78) 97),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u78 78)⟩,⟨(R (R (R Z906 u17 17) u50 50) u146 146),(R u112 Z2473 112),(R (R Z6548 u34 34) u98 98),(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z2892,Z7518,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u96 Z1549 96),Z3251,(R u96 Z1549 96),(R u96 Z1549 96)⟩⟩,⟨⟨(R u70 Z391 70),Z2204,(R u97 Z4732 97),(R u70 Z391 70)⟩,⟨(R u83 Z1017 83),(R (R (R Z2649 u50 50) u51 51) u180 180),Z6692,(R u83 Z1017 83)⟩,⟨(R u74 Z1350 74),Z3032,(R (R (R Z7690 u34 34) u98 98) u105 105),(R u74 Z1350 74)⟩,⟨(R u32 Z1638 32),Z3333,(R u32 Z1638 32),(R u32 Z1638 32)⟩⟩,⟨⟨Z565,(R u112 Z2281 112),Z5608,Z565⟩,⟨(R u21 Z1099 21),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R Z7058 u34 34) u98 98),(R u21 Z1099 21)⟩,⟨(R u83 Z1403 83),Z3103,(R (R (R Z7740 u34 34) u98 98) u99 99),(R u83 Z1403 83)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z3620,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩⟩,⟨⟨(R u77 Z761 77),(R u112 Z2375 112),(R (R Z5992 u34 34) u98 98),(R u77 Z761 77)⟩,⟨(R u83 Z1193 83),(R (R (R Z2834 u103 103) u115 115) u117 117),(R Z7144 u99 99),(R u83 Z1193 83)⟩,⟨(R Z1489 u13 13),Z3166,(R (R Z7763 u34 34) u98 98),(R Z1489 u13 13)⟩,⟨Z1927,Z3878,Z1927,Z1927⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11587 ok11587)
