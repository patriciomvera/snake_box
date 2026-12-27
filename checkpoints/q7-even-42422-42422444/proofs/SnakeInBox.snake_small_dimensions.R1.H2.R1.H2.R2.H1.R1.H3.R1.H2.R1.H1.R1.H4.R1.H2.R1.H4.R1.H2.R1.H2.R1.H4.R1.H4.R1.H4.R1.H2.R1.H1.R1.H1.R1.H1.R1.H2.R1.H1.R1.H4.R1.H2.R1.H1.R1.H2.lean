import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s20879 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8855419025868775440412) (lf 286731) (lf 286731)) (node (lf 12685107381) (lf 141304023040122) (lf 12685107381) (lf 12685107381)) (node (lf 1990887) (lf 127556905664550) (lf 1990887) (lf 1990887)) (lf 3227987)) (node (node (lf 10330573028833030774804) (lf 8043618180232095678508) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 48933166964745) (lf 129749620408328) (lf 48933166964745) (lf 48933166964745)) (lf 2056435) (lf 3359103)) (node (node (lf 1384489) (lf 9298276037806919712880) (lf 1384489) (lf 1384489)) (node (lf 120410953392339) (lf 1126010966913269772) (lf 120410953392339) (lf 120410953392339)) (lf 2072701) (lf 1135001672419401772)) (node (node (lf 16308986037) (lf 115459526115348) (lf 16308986037) (lf 16308986037)) (node (lf 8191345281055680184474) (lf 137447141326868) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3424537) (lf 9150485859658302554128))) (node (node (node (lf 9887652997286160605194) (lf 8043600158137004769310) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8523341871) (lf 693631310173929480) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 1126034055449444390) (lf 136905372803241) (lf 136905372803241)) (lf 3490145)) (node (node (lf 102265185861787) (lf 8855337975369133785142) (lf 102265185861787) (lf 102265185861787)) (node (lf 14027432139) (lf 1126029657402867720) (lf 14027432139) (lf 14027432139)) (lf 1135043461982863572) (lf 900799095143424016)) (node (node (lf 12483674284) (lf 17247289352) (lf 12483674284) (lf 12483674284)) (node (lf 16443482325) (lf 90162503909390) (lf 16443482325) (lf 16443482325)) (lf 9445872510601273245884) (lf 1117004865827602499)) (node (node (lf 134702591025317) (lf 1107974029354909722) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980353243) (lf 1125984577425555482) (lf 16980353243) (lf 16980353243)) (lf 3162407) (lf 8043492068447412797464))) (node (node (node (lf 43433863553039) (lf 8043744273325080887326) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564861) (lf 134148203331592) (lf 1564861) (lf 1564861)) (node (lf 139104396091565) (lf 1126015369120530514) (lf 139104396091565) (lf 139104396091565)) (lf 3375473)) (node (node (lf 1302559) (lf 981886981804605498) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 693631310979350540) (lf 1695823) (lf 1695823)) (lf 1117028513516011702) (lf 927825091357073432)) (node (node (lf 15906218149) (lf 725164211797442572) (lf 15906218149) (lf 15906218149)) (node (lf 8120901717) (lf 137447141064718) (lf 8120901717) (lf 8120901717)) (lf 3219847) (lf 1135026961187029059)) (node (node (lf 8120639529) (lf 13557309478) (lf 8120639529) (lf 8120639529)) (node (lf 8523603999) (lf 945846087204519972) (lf 8523603999) (lf 8523603999)) (lf 3391797) (lf 7822131141761518780444))) (node (node (node (lf 114361021759633) (lf 7896107275837910876200) (lf 114361021759633) (lf 114361021759633)) (node (lf 581699) (lf 90162503909384) (lf 581699) (lf 581699)) (lf 15436726446) (lf 3408249)) (node (node (lf 319523) (lf 9298276015816687157320) (lf 319523) (lf 319523)) (node (lf 14027448525) (lf 111060069957644) (lf 14027448525) (lf 14027448525)) (lf 69827377979451) (lf 837756396606275614)) (node (node (lf 7583703085) (lf 8657354766) (lf 7583703085) (lf 7583703085)) (node (lf 1794139) (lf 90162503909396) (lf 1794139) (lf 1794139)) (lf 3260685) (lf 6420169578360718196752)) (node (node (lf 12685107355) (lf 17248632902) (lf 12685107355) (lf 12685107355)) (node (lf 1827033) (lf 8560235096289913225252) (lf 1827033) (lf 1827033)) (lf 3162439) (lf 6863008536317934354460)))) (node (node (node (node (lf 40133852274697) (lf 1080949680932519964) (lf 40133852274697) (lf 40133852274697)) (node (lf 12685058221) (lf 1157560358258262098) (lf 12685058221) (lf 12685058221)) (node (lf 2023655) (lf 137452510461990) (lf 2023655) (lf 2023655)) (lf 3391829)) (node (node (lf 1269787) (lf 8043618181331607306286) (lf 1269787) (lf 1269787)) (node (lf 15638143177) (lf 127556905664520) (lf 15638143177) (lf 15638143177)) (lf 68727597867061) (lf 3473791)) (node (node (lf 31338833174537) (lf 88520082333708) (lf 31338833174537) (lf 31338833174537)) (node (lf 133055269994707) (lf 4697784334) (lf 133055269994707) (lf 133055269994707)) (lf 114852675792889672658419804) (lf 981883680853491747)) (node (node (lf 16241836212) (lf 88521021112346) (lf 16241836212) (lf 16241836212)) (node (lf 9224371956382669815962) (lf 738675003834531866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244315) (lf 9150548910053085855760))) (node (node (node (lf 95118293082253) (lf 7822257243650597011486) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819325087) (lf 945832893064773640) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621465768) (lf 129755928952902) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3195235)) (node (node (lf 1286173) (lf 8043681238323460374586) (lf 1286173) (lf 1286173)) (node (lf 15906480331) (lf 76968364195852) (lf 15906480331) (lf 15906480331)) (lf 2023543) (lf 963849490866397200)) (node (node (lf 1523886) (lf 115459526115336) (lf 1523886) (lf 1523886)) (node (lf 103367511432038939215151174) (lf 1044925280483049486) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 14093889002893577273406) (lf 112158642372675)) (node (node (lf 11437512784544570728486) (lf 90170758316068) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832803997) (lf 945866982757646362) (lf 14832803997) (lf 14832803997)) (lf 3326247) (lf 8043618169236979400728))) (node (node (node (lf 9961593105863934074890) (lf 981871588641816606) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 2105535) (lf 2550300680) (lf 2105535) (lf 2105535)) (node (lf 138554573168812) (lf 1099008065007419500) (lf 138554573168812) (lf 138554573168812)) (lf 3506545)) (node (node (lf 10551960982613844549646) (lf 918844283602698312) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 14027448523) (lf 8707556834106585333772) (lf 14027448523) (lf 14027448523)) (lf 66528440393833) (lf 1116976278525206552)) (node (node (lf 8707709976289488437388) (lf 141296639983628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120901657) (lf 129749620408334) (lf 8120901657) (lf 8120901657)) (lf 3318163) (lf 1135039055815114819)) (node (node (lf 12416639129) (lf 127554154201126) (lf 12416639129) (lf 12416639129)) (node (lf 14967038159) (lf 1107975676205776932) (lf 14967038159) (lf 14967038159)) (lf 3473719) (lf 9297870667660967264284))) (node (node (node (lf 46732801155093) (lf 900812292907139112) (lf 46732801155093) (lf 46732801155093)) (node (lf 14228750536) (lf 1098968476816801800) (lf 14228750536) (lf 14228750536)) (lf 111225898279994892218925104) (lf 3539321)) (node (node (lf 1315079681179164706) (lf 1117004866230616140) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027432137) (lf 1098955282677284876) (lf 14027432137) (lf 14027432137)) (lf 69827243630683) (lf 1134993975838007326)) (node (node (lf 11879702701) (lf 13557309454) (lf 11879702701) (lf 11879702701)) (node (lf 138003542139083) (lf 1062939679260966932) (lf 138003542139083) (lf 138003542139083)) (lf 3375377) (lf 6198817656675055681552)) (node (node (lf 2056379) (lf 141302814277702) (lf 2056379) (lf 2056379)) (node (lf 1810649) (lf 9003074047650059616292) (lf 1810649) (lf 1810649)) (lf 3293511) (lf 7600896313666168111132)))) (node (node (node (node (lf 1006739467) (lf 9150341752166807830558) (lf 1006739467) (lf 1006739467)) (node (lf 16980091053) (lf 1108013062487457896) (lf 16980091053) (lf 16980091053)) (node (lf 62129453998121) (lf 1062977062656868390) (lf 62129453998121) (lf 62129453998121)) (lf 3473751)) (node (node (lf 50029725442059) (lf 9150485876150976970798) (lf 50029725442059) (lf 50029725442059)) (node (lf 13826097355) (lf 1062964968028782600) (lf 13826097355) (lf 13826097355)) (lf 1675407239156768820) (lf 684626312694005776)) (node (node (lf 89464347826477860678565896) (lf 141296639508488) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 64327135158293) (lf 84664945688590) (lf 64327135158293) (lf 64327135158293)) (lf 114852675792886373586534460) (lf 1116992771199516707)) (node (node (lf 33538661720085) (lf 111061480194074) (lf 33538661720085) (lf 33538661720085)) (node (lf 6241869853) (lf 8707601877799440515098) (lf 6241869853) (lf 6241869853)) (lf 3473693) (lf 6198808653873847435288))) (node (node (node (lf 94568470151309) (lf 9150422816960100646942) (lf 94568470151309) (lf 94568470151309)) (node (lf 516157) (lf 84664140283912) (lf 516157) (lf 516157)) (node (lf 1941613) (lf 1062964968028782662) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 33537051025421) (lf 8043708259921224646714) (lf 33537051025421) (lf 33537051025421)) (node (lf 130305886871693) (lf 1044912086343335948) (lf 130305886871693) (lf 130305886871693)) (lf 69826975031351) (lf 1134986279256612880)) (node (node (lf 11068532865974057410596) (lf 134151224066056) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 16577650899) (lf 1125990074983677966) (lf 16577650899) (lf 16577650899)) (lf 1056893) (lf 1117010363385823267)) (node (node (lf 1515577) (lf 141298250596388) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1107996569343279130) (lf 1826911) (lf 1826911)) (lf 3522857) (lf 6198817663272125448220))) (node (node (node (lf 44531361882121) (lf 7379517376979811090472) (lf 44531361882121) (lf 44531361882121)) (node (lf 2105533) (lf 129749619998728) (lf 2105533) (lf 2105533)) (node (lf 16175128783) (lf 9003074085033454960744) (lf 16175128783) (lf 16175128783)) (lf 3277173)) (node (node (lf 270365) (lf 8043744296414825070664) (lf 270365) (lf 270365)) (node (lf 5436465229) (lf 738667309400621068) (lf 5436465229) (lf 5436465229)) (lf 113643749955257345633878072) (lf 810733699330375708)) (node (node (lf 11142112670088899641358) (lf 1157554856002420748) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16711885015) (lf 129755928952846) (lf 16711885015) (lf 16711885015)) (lf 3449251) (lf 138546921832515)) (node (node (lf 16711622837) (lf 141303619682342) (lf 16711622837) (lf 16711622837)) (node (lf 778329) (lf 1062939679261245476) (lf 778329) (lf 778329)) (lf 3350935) (lf 8043537106642709839900))) (node (node (node (lf 1243039680132513813) (lf 8855401018067335692328) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 47834058006599) (lf 115454224154632) (lf 47834058006599) (lf 47834058006599)) (lf 16577896691) (lf 3277179)) (node (node (lf 98967590600869) (lf 1080980467258097748) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399313) (lf 945832893065248780) (lf 14027399313) (lf 14027399313)) (lf 13946297033705294348346) (lf 981877083783626787)) (node (node (lf 11879686313) (lf 141303619682318) (lf 11879686313) (lf 11879686313)) (node (lf 122610245066907) (lf 127550328455188) (lf 122610245066907) (lf 122610245066907)) (lf 3490065) (lf 711647914417700880)) (node (node (lf 4094124061) (lf 141303753916486) (lf 4094124061) (lf 4094124061)) (node (lf 1777873) (lf 9224480012531250675748) (lf 1777873) (lf 1777873)) (lf 3391821) (lf 9150422815860589019164)))) (node (node (node (node (lf 24740957921293) (lf 8043564129339985739806) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341883) (lf 1157560360003092588) (lf 8523341883) (lf 8523341883)) (node (lf 1621361843598065704) (lf 1099008059235991590) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375457)) (node (node (lf 50031738740763) (lf 9298122882434240004148) (lf 50031738740763) (lf 50031738740763)) (node (lf 1495254456089575501) (lf 1108013059601661960) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 139104933028053) (lf 756683904920084496)) (node (node (lf 1044936280432255140) (lf 17247141896) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832804051) (lf 1044919782924828686) (lf 14832804051) (lf 14832804051)) (lf 9445872513900345131228) (lf 1117002666804314147)) (node (node (lf 16443187381) (lf 1044923634571608090) (lf 16443187381) (lf 16443187381)) (node (lf 6241755165) (lf 1044919782924927002) (lf 6241755165) (lf 6241755165)) (lf 3195173) (lf 6198817661073102192664))) (node (node (node (lf 112161730035853) (lf 9150485867354883948574) (lf 112161730035853) (lf 112161730035853)) (node (lf 499761) (lf 13556105224) (lf 499761) (lf 499761)) (node (lf 62129722466349) (lf 1062977062656868422) (lf 62129722466349) (lf 62129722466349)) (lf 3342697)) (node (node (lf 990879889489084556) (lf 963872583295090746) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14832738445) (lf 76968364245004) (lf 14832738445) (lf 14832738445)) (lf 136905775538359) (lf 756688304778575896)) (node (node (lf 11879686285) (lf 137449758998536) (lf 11879686285) (lf 11879686285)) (node (lf 5973401673) (lf 127550328455182) (lf 5973401673) (lf 5973401673)) (lf 2105593) (lf 1080983764853276707)) (node (node (lf 3825639465) (lf 1098968479837356068) (lf 3825639465) (lf 3825639465)) (node (lf 6376054863) (lf 9076843004048964386842) (lf 6376054863) (lf 6376054863)) (lf 3408175) (lf 6862900449926877265948))) (node (node (node (lf 82209907429036952849055752) (lf 8043618178033072422952) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1450145) (lf 945840589646282760) (lf 1450145) (lf 1450145)) (lf 16108011726) (lf 3211639)) (node (node (lf 1319069) (lf 963880279876485192) (lf 1319069) (lf 1319069)) (node (lf 5436448785) (lf 9002749775282748817420) (lf 5436448785) (lf 5436448785)) (lf 9445854496202495295672) (lf 981870486714081308)) (node (node (lf 1450033) (lf 88521021014030) (lf 1450033) (lf 1450033)) (node (lf 14564368537) (lf 1108013059601661966) (lf 14564368537) (lf 14564368537)) (lf 3178761) (lf 8043465042451602014224)) (node (node (lf 67624059232283) (lf 141304022384678) (lf 67624059232283) (lf 67624059232283)) (node (lf 1056857) (lf 1062960573740580900) (lf 1056857) (lf 1056857)) (lf 3473729) (lf 6862972507520915324956))) (node (node (node (lf 1761463) (lf 9298239969427482083368) (lf 1761463) (lf 1761463)) (node (lf 1468220762355195970) (lf 137447141064712) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 16846348531) (lf 3441021)) (node (node (lf 30239724216359) (lf 9298276023513268551766) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470404365078758056002) (lf 945866981818122252) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 138555311407290) (lf 918828887084204067)) (node (node (lf 16174686377) (lf 141304022384654) (lf 16174686377) (lf 16174686377)) (node (lf 120410684874907) (lf 137447141064724) (lf 120410684874907) (lf 120410684874907)) (lf 3293461) (lf 9150341744470226436112)) (node (node (lf 8389107765) (lf 141302815080552) (lf 8389107765) (lf 8389107765)) (node (lf 1712289) (lf 129749620408358) (lf 1712289) (lf 1712289)) (lf 3457359) (lf 8043699236229295472668))))) (node (node (node (node (node (lf 548875) (lf 9150566931048665137180) (lf 548875) (lf 548875)) (node (lf 12685107373) (lf 1044950573076250706) (lf 12685107373) (lf 12685107373)) (node (lf 1982694) (lf 129755928952870) (lf 1982694) (lf 1982694)) (lf 3277139)) (node (node (lf 10330573028833030774792) (lf 918828890439909420) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259986953) (lf 134148203790344) (lf 57729259986953) (lf 57729259986953)) (lf 1990867) (lf 3383707)) (node (node (lf 22542605918217) (lf 1117024657439916144) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605092925651) (lf 8560235083095773691916) (lf 133605092925651) (lf 133605092925651)) (lf 68727732084845) (lf 927837185984806947)) (node (node (lf 16308986039) (lf 127554154201108) (lf 16308986039) (lf 16308986039)) (node (lf 9224371956933029675162) (lf 129755928952852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473689) (lf 9298059812248247402512))) (node (node (node (lf 9887797112474236461066) (lf 7379535385880762466334) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8523341855) (lf 76968364179464) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 1126035154961088550) (lf 132506789159081) (lf 132506789159081)) (lf 3514795)) (node (node (lf 981886983952629915) (lf 9150485880549023481910) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 130306155323595) (lf 1108019656671526920) (lf 130306155323595) (lf 130306155323595)) (lf 1135043461982863540) (lf 927820693310300176)) (node (node (lf 12483674284) (lf 10805100552) (lf 12483674284) (lf 12483674284)) (node (lf 1098999269854716114) (lf 90164651393038) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 14093889002893577470046) (lf 1135019264605519907)) (node (node (lf 1098981675520925860) (lf 1157560354500165658) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853149) (lf 111061009743898) (lf 14832853149) (lf 14832853149)) (lf 3211559) (lf 6862945483724127797272))) (node (node (node (lf 43433863536651) (lf 8855419026968287068190) (lf 43433863536651) (lf 43433863536651)) (node (lf 1564857) (lf 137447140868104) (lf 1564857) (lf 1564857)) (node (lf 132507057627309) (lf 1062977068965134440) (lf 132507057627309) (lf 132507057627309)) (lf 3441009)) (node (node (lf 34636696870927) (lf 9150666026733141884986) (lf 34636696870927) (lf 34636696870927)) (node (lf 44535523106831) (lf 693631313126834188) (lf 44535523106831) (lf 44535523106831)) (lf 9150697582724241866934) (lf 954846689523949592)) (node (node (lf 12684992653) (lf 88520081588236) (lf 12684992653) (lf 12684992653)) (node (lf 5973385241) (lf 13556563982) (lf 5973385241) (lf 5973385241)) (lf 3227907) (lf 119855223881763)) (node (node (lf 8120639513) (lf 17248632870) (lf 8120639513) (lf 8120639513)) (node (lf 14967070935) (lf 1044925280483065892) (lf 14967070935) (lf 14967070935)) (lf 3359031) (lf 8043492070646436053020))) (node (node (node (lf 936845490254913676) (lf 8043681228427855724584) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 680003) (lf 111061680553992) (lf 680003) (lf 680003)) (lf 1974385) (lf 3424633)) (node (node (lf 1351717) (lf 1117002667207360584) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 945832893064986636) (lf 14027448521) (lf 14027448521)) (lf 68727732002907) (lf 927828389891694622)) (node (node (lf 3288670225) (lf 17247289358) (lf 3288670225) (lf 3288670225)) (node (lf 67626072694811) (lf 90164651393044) (lf 67626072694811) (lf 67626072694811)) (lf 3293453) (lf 6862891436130552741904)) (node (node (lf 1564859) (lf 115459526115398) (lf 1564859) (lf 1564859)) (node (lf 1827025) (lf 8707809048879858073636) (lf 1827025) (lf 1827025)) (lf 3211591) (lf 8043600157037493141532)))) (node (node (node (node (lf 40134926016521) (lf 6862945487022662680606) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685058205) (lf 1157562557281550418) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 1062964968028782630) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 17044376608779) (lf 9297996778346138517550) (lf 17044376608779) (lf 17044376608779)) (node (lf 127557846040777) (lf 134153975529480) (lf 127557846040777) (lf 127557846040777)) (lf 66528305913909) (lf 3506559)) (node (node (lf 57727112241161) (lf 141303619682337) (lf 57727112241161) (lf 57727112241161)) (node (lf 133055538430163) (lf 127550328307726) (lf 133055538430163) (lf 133055538430163)) (lf 114852675792889672658419772) (lf 1116991671687995444)) (node (node (lf 16241868980) (lf 141297579245594) (lf 16241868980) (lf 16241868980)) (node (lf 6241869909) (lf 909817295017377818) (lf 6241869909) (lf 6241869909)) (lf 3277083) (lf 1080943083862753296))) (node (node (node (lf 112710479126669) (lf 7896044219945569435678) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292335) (lf 1044912086343319560) (lf 12819292335) (lf 12819292335)) (node (lf 1080992019110232232) (lf 134153975529542) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3228003)) (node (node (lf 15944730714125) (lf 8855337977568157040698) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758980237) (lf 76970511679500) (lf 13758980237) (lf 13758980237)) (lf 69827109511255) (lf 981863889644052496)) (node (node (lf 1417261) (lf 127554154201096) (lf 1417261) (lf 1417261)) (node (lf 12617996333166656897094) (lf 1062939679260966926) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 14093889002893308837950) (lf 981897974504865827)) (node (node (lf 1515703) (lf 90168610832420) (lf 1515703) (lf 1515703)) (node (lf 16980353229) (lf 1044946174559977498) (lf 16980353229) (lf 16980353229)) (lf 3375401) (lf 7600959361861928157208))) (node (node (node (lf 1187857) (lf 7379481348182792060968) (lf 1187857) (lf 1187857)) (node (lf 1548473) (lf 13556154376) (lf 1548473) (lf 1548473)) (node (lf 131957301805228) (lf 1108015264262176876) (lf 131957301805228) (lf 131957301805228)) (lf 3539313)) (node (node (lf 999903581619609754) (lf 7896134315027861192776) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14966972619) (lf 9076491715581447454732) (lf 14966972619) (lf 14966972619)) (lf 66528440393817) (lf 1134990677303123992)) (node (node (lf 1433647) (lf 945844441829752844) (lf 1433647) (lf 1433647)) (node (lf 103972048106303450790821912) (lf 137447141326862) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3326211) (lf 1135043453861691459)) (node (node (lf 16711622839) (lf 141302814277670) (lf 16711622839) (lf 16711622839)) (node (lf 14967038111) (lf 1125990074983694372) (lf 14967038111) (lf 14967038111)) (lf 3522871) (lf 711654511487467548))) (node (node (node (lf 46732801187861) (lf 918826691416653864) (lf 46732801187861) (lf 46732801187861)) (node (lf 1671368) (lf 1125990074983677960) (lf 1671368) (lf 1671368)) (lf 16175177961) (lf 3187075)) (node (node (lf 1315079681447600162) (lf 1135019264740130892) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 16174948557) (lf 1107962482066243596) (lf 16174948557) (lf 16174948557)) (lf 69827243630651) (lf 918826688061136936)) (node (node (lf 11879702697) (lf 115459526115342) (lf 11879702697) (lf 11879702697)) (node (lf 121510733373595) (lf 1125990074983677972) (lf 121510733373595) (lf 121510733373595)) (lf 3408145) (lf 6862900443329807499280)) (node (node (lf 16845856923) (lf 129753177489478) (lf 16845856923) (lf 16845856923)) (node (lf 1810641) (lf 9076861023945032040484) (lf 1810641) (lf 1810641)) (lf 3342663) (lf 7822257242551085383708)))) (node (node (node (node (lf 1812045835) (lf 6862963501421172195358) (lf 1812045835) (lf 1812045835)) (node (lf 16980091037) (lf 1157560359734657128) (lf 16980091037) (lf 16980091037)) (node (lf 66527500509225) (lf 1099005860212703270) (lf 66527500509225) (lf 66527500509225)) (lf 3211609)) (node (node (lf 50031738724379) (lf 9150666020136072118318) (lf 50031738724379) (lf 50031738724379)) (node (lf 14631403723) (lf 1098993765584617480) (lf 14631403723) (lf 14631403723)) (lf 1675405039931916340) (lf 702640709056036880)) (node (node (lf 128104984289445) (lf 10804641800) (lf 128104984289445) (lf 128104984289445)) (node (lf 102762974726248130400632852) (lf 84667093172238) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139105067245805) (lf 963872580610506787)) (node (node (lf 64324987297813) (lf 141300801421338) (lf 64324987297813) (lf 64324987297813)) (node (lf 8389369941) (lf 9224110711864247484442) (lf 8389369941) (lf 8389369941)) (lf 3490077) (lf 6862891440528599253016))) (node (node (node (lf 112160656195725) (lf 9297996769550045495326) (lf 112160656195725) (lf 112160656195725)) (node (lf 516153) (lf 90162369511432) (lf 516153) (lf 516153)) (node (lf 68727060930667) (lf 1098993765584617542) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)) (node (node (lf 51129237069837) (lf 8043735281518988918842) (lf 51129237069837) (lf 51129237069837)) (node (lf 15906513101) (lf 1062926485121253388) (lf 15906513101) (lf 15906513101)) (lf 1684415537923154006) (lf 79173293465616)) (node (node (lf 11068532865974057410572) (lf 135250735710216) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1108007568621101266) (lf 4697931790) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056889) (lf 1135024762163740707)) (node (node (lf 3825655849) (lf 141300801503268) (lf 3825655849) (lf 3825655849)) (node (lf 6376087631) (lf 1126010967852793882) (lf 6376087631) (lf 6376087631)) (lf 3391789) (lf 6346391615862070296604))) (node (node (node (lf 82209907356971112272592904) (lf 8855256902879259574312) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515697) (lf 137447140917256) (lf 1515697) (lf 1515697)) (node (lf 16175128751) (lf 9076861061328427384936) (lf 16175128751) (lf 16175128751)) (lf 3309941)) (node (node (lf 270361) (lf 8855401035659521736776) (lf 270361) (lf 270361)) (node (lf 5436465225) (lf 909817294077853708) (lf 5436465225) (lf 5436465225)) (lf 9445854497302812360920) (lf 837755297094647836)) (node (node (lf 1360121175547961382) (lf 1098966829160628236) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14564384921) (lf 135253487173646) (lf 14564384921) (lf 14564384921)) (lf 3482023) (lf 5756068777307456864272)) (node (node (lf 12416524441) (lf 135250735710246) (lf 12416524441) (lf 12416524441)) (node (lf 778321) (lf 1125990074983956516) (lf 778321) (lf 778321)) (lf 3375425) (lf 6862963500321660567580))) (node (node (node (lf 14429905049) (lf 9150548923247225389096) (lf 14429905049) (lf 14429905049)) (node (lf 12027664488512367419458) (lf 129749620146184) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16846332147) (lf 3375485)) (node (node (lf 11544101029) (lf 9298140915524447191126) (lf 11544101029) (lf 11544101029)) (node (lf 16174948497) (lf 1044912086343794700) (lf 16174948497) (lf 16174948497)) (lf 139105067229371) (lf 1116985074618007587)) (node (node (lf 11879686289) (lf 135250735710222) (lf 11879686289) (lf 11879686289)) (node (lf 138003676356811) (lf 129749620146196) (lf 138003676356811) (lf 138003676356811)) (lf 3522833) (lf 6862945479326081286160)) (node (node (lf 8389107771) (lf 137449758998598) (lf 8389107771) (lf 8389107771)) (node (lf 2105561) (lf 13556564006) (lf 2105561) (lf 2105561)) (lf 3457357) (lf 9297996768450533867548)))) (node (node (node (node (lf 42333143965709) (lf 6862999530218191224862) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228309039) (lf 1126029660020228204) (lf 4228309039) (lf 4228309039)) (node (lf 132506789404873) (lf 1108015258624950310) (lf 132506789404873) (lf 132506789404873)) (lf 3408225)) (node (node (lf 10404369013426366930954) (lf 8855419039062914973748) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1495245659191222284) (lf 1126027458379579400) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 139104933028021) (lf 756683906732064784)) (node (node (lf 127555698294953) (lf 88521021014024) (lf 127555698294953) (lf 127555698294953)) (node (lf 134705007206611) (lf 1062934181702746126) (lf 134705007206611) (lf 134705007206611)) (lf 9445872513900345131196) (lf 1135017065582231619)) (node (node (lf 12685058213) (lf 1157552657918656538) (lf 12685058213) (lf 12685058213)) (node (lf 8389369885) (lf 1062934181702844442) (lf 8389369885) (lf 8389369885)) (lf 3260709) (lf 6420178589958019465240))) (node (node (node (lf 918828892453732493) (lf 8043699237328807100446) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 466993) (lf 115454223958024) (lf 466993) (lf 466993)) (node (lf 68726792233005) (lf 1126029657402867782) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 990895282853224602) (lf 8855419042361449857082) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 15906480269) (lf 76970511728652) (lf 15906480269) (lf 15906480269)) (lf 136905775440055) (lf 810731500307120152)) (node (node (lf 15906250925) (lf 137447611514888) (lf 15906250925) (lf 15906250925)) (node (lf 8120901719) (lf 129749620146190) (lf 8120901719) (lf 8120901719)) (lf 2105585) (lf 1117012562409111587)) (node (node (lf 3825639449) (lf 1157560355171254308) (lf 3825639449) (lf 3825639449)) (node (lf 8523604055) (lf 9224416956638909235226) (lf 8523604055) (lf 8523604055)) (lf 3440943) (lf 7379409283991684235292))) (node (node (node (lf 96767761850508) (lf 8855274917277769089064) (lf 96767761850508) (lf 96767761850508)) (node (lf 2105521) (lf 1044919782924828680) (lf 2105521) (lf 2105521)) (lf 16108011694) (lf 3252619)) (node (node (lf 1319065) (lf 8855419050058031251528) (lf 1319065) (lf 1319065)) (node (lf 7583965257) (lf 9076536751577721241612) (lf 7583965257) (lf 7583965257)) (lf 2056315) (lf 1134992876326379548)) (node (node (lf 3288719377) (lf 141297579147278) (lf 3288719377) (lf 3288719377)) (node (lf 16711885001) (lf 1126027458379579406) (lf 16711885001) (lf 16711885001)) (lf 3211529) (lf 684626316653428752)) (node (node (lf 1414164371881811994) (lf 13556564001) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1056849) (lf 1098989370759610404) (lf 1056849) (lf 1056849)) (lf 3506497) (lf 8043564128240474112028))) (node (node (node (lf 117659959279768) (lf 1080956278002286632) (lf 117659959279768) (lf 117659959279768)) (node (lf 1468220762757849154) (lf 13556563976) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 16577880275) (lf 3473789)) (node (node (lf 1324083581899038754) (lf 9150666044325327929434) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1522263958689046594) (lf 1044946173620453388) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 138555311210682) (lf 981879282806915107)) (node (node (lf 16174686353) (lf 10804838420) (lf 16174686353) (lf 16174686353)) (node (lf 138003407855771) (lf 13556563988) (lf 138003407855771) (lf 138003407855771)) (lf 3326229) (lf 8043618164838932889616)) (node (node (lf 4094009373) (lf 141303083516012) (lf 4094009373) (lf 4094009373)) (node (lf 9445732885817342951584) (lf 134148203790374) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3490127) (lf 918820094346887196))))) (node (node (node (node (node (lf 141841429446666) (lf 9298140883638609985564) (lf 141841429446666) (lf 141841429446666)) (node (lf 12685107357) (lf 1157552661676752978) (lf 12685107357) (lf 12685107357)) (node (lf 1908967) (lf 134153975529510) (lf 1908967) (lf 1908967)) (lf 3293523)) (node (node (lf 84628054252200188107194376) (lf 1080958477025542188) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12101532535098593320968) (lf 137447141326856) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 2007157) (lf 3408255)) (node (node (lf 57727112241189) (lf 1135039055949430896) (lf 57727112241189) (lf 57727112241189)) (node (lf 1089990970954121427) (lf 9076842996352382992396) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 68727329366109) (lf 981880382318559267)) (node (node (lf 12483739828) (lf 137449758998548) (lf 12483739828) (lf 12483739828)) (node (lf 9224371956933029609626) (lf 137452510461972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3490073) (lf 918813497277120528))) (node (node (node (lf 9887797121270329483274) (lf 7527109338470707314718) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819325111) (lf 76970511663112) (lf 12819325111) (lf 12819325111)) (node (lf 136904835670185) (lf 115462277578822) (lf 136904835670185) (lf 136904835670185)) (lf 3539297)) (node (node (lf 119859250954395) (lf 9150666024534118629430) (lf 119859250954395) (lf 119859250954395)) (node (lf 114912724082829) (lf 1126034055449444360) (lf 114912724082829) (lf 114912724082829)) (lf 1117027414004367540) (lf 954842291477438480)) (node (node (lf 1425580) (lf 17247551496) (lf 1425580) (lf 1425580)) (node (lf 1761367) (lf 111061680553998) (lf 1761367) (lf 1761367)) (lf 14093889002893577470014) (lf 1135019264605519939)) (node (node (lf 1499191) (lf 1125988427864424474) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 945840589646643226) (lf 14832804045) (lf 14832804045)) (lf 3260711) (lf 8043537104443686584344))) (node (node (node (lf 43433863667727) (lf 9150566932148176764958) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 84664140333064) (lf 1564849) (lf 1564849)) (node (lf 139104127393965) (lf 1108013065238921320) (lf 139104127393965) (lf 139104127393965)) (lf 3457393)) (node (node (lf 52228882915343) (lf 9298276008120105762874) (lf 52228882915343) (lf 52228882915343)) (node (lf 1504253957957607494) (lf 7748326142271943819276) (lf 1504253957957607494) (lf 1504253957957607494)) (lf 1117028512710705334) (lf 981868287690563608)) (node (node (lf 15906349229) (lf 141296639721484) (lf 15906349229) (lf 15906349229)) (node (lf 8120901705) (lf 115454224416782) (lf 8120901705) (lf 8120901705)) (lf 3260675) (lf 1117024657037197347)) (node (node (lf 12416639157) (lf 115459526115366) (lf 12416639157) (lf 12416639157)) (node (lf 14967070927) (lf 1062939679260983332) (lf 14967070927) (lf 14967070927)) (lf 3408183) (lf 8855148809891132719132))) (node (node (node (lf 29139004497941) (lf 9150485872852442087464) (lf 29139004497941) (lf 29139004497941)) (node (lf 14295867593) (lf 945846087204503560) (lf 14295867593) (lf 14295867593)) (lf 13577380161132188794928) (lf 3449251)) (node (node (lf 10773132750418941878306) (lf 1135017065716875336) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 16174948559) (lf 1044912086343532556) (lf 16174948559) (lf 16174948559)) (lf 68727732002875) (lf 963857187447529502)) (node (node (lf 7583703081) (lf 10805100558) (lf 7583703081) (lf 7583703081)) (node (lf 12765570287955625000986) (lf 111061680554004) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3162383) (lf 7379400270195359711248)) (node (node (lf 16845889723) (lf 141301337702470) (lf 16845889723) (lf 16845889723)) (node (lf 2105567) (lf 9076743930354720194596) (lf 2105567) (lf 2105567)) (lf 3227975) (lf 7379535384781250838556)))) (node (node (node (node (lf 40134926082057) (lf 7379454321087469649950) (lf 40134926082057) (lf 40134926082057)) (node (lf 16980091061) (lf 1157554862176436328) (lf 16980091061) (lf 16980091061)) (node (lf 66528037642313) (lf 1098993765584617510) (lf 66528037642313) (lf 66528037642313)) (lf 3359063)) (node (node (lf 32437673631771) (lf 837765196658720814) (lf 32437673631771) (lf 32437673631771)) (node (lf 120410416455883) (lf 137452510461960) (lf 120410416455883) (lf 120410416455883)) (lf 68727329169461) (lf 3539327)) (node (node (lf 57727112224777) (lf 134151224172660) (lf 57727112224777) (lf 57727112224777)) (node (lf 133055538446547) (lf 135247849226254) (lf 133055538446547) (lf 133055538446547)) (lf 114852675792889672658288700) (lf 1135006070465912884)) (node (node (lf 16241868982) (lf 88521021374490) (lf 16241868982) (lf 16241868982)) (node (lf 6241869901) (lf 7748371185964799000602) (lf 6241869901) (lf 6241869901)) (lf 3391773) (lf 1134986279391297552))) (node (node (node (lf 112711552868493) (lf 8043618172535514284062) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819292319) (lf 1062926485121237000) (lf 12819292319) (lf 12819292319)) (node (lf 1117024664621220008) (lf 135253487173702) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3260771)) (node (node (lf 33537051025429) (lf 9150485882748046737466) (lf 33537051025429) (lf 33537051025429)) (node (lf 130306960629963) (lf 111060069761036) (lf 130306960629963) (lf 130306960629963)) (lf 69827109511223) (lf 981863889644314640)) (node (node (lf 59926403915789) (lf 141302814277640) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564384979) (lf 1098968476816801806) (lf 14564384979) (lf 14564384979)) (lf 2105473) (lf 1135020364117164099)) (node (node (lf 1564855) (lf 141298250334244) (lf 1564855) (lf 1564855)) (node (lf 14832738461) (lf 1062960573069492250) (lf 14832738461) (lf 14832738461)) (lf 3424553) (lf 9150548914451132366872))) (node (node (node (lf 9346855575561) (lf 8855220874082240544808) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548465) (lf 115454224007176) (lf 1548465) (lf 1548465)) (node (lf 1135039063399170220) (lf 1126029662771691628) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3178869)) (node (node (lf 1318945) (lf 8855365006862502707272) (lf 1318945) (lf 1318945)) (node (lf 122059751022794) (lf 9224065668171392303116) (lf 122059751022794) (lf 122059751022794)) (lf 66528306077785) (lf 711654507528044572)) (node (node (lf 26941189316623) (lf 1157540562351046668) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564384981) (lf 115462277578766) (lf 14564384981) (lf 14564384981)) (lf 3350935) (lf 136347898544163)) (node (node (lf 12416622761) (lf 141303082745894) (lf 12416622761) (lf 12416622761)) (node (lf 14966972575) (lf 111061680832548) (lf 14966972575) (lf 14966972575)) (lf 3359035) (lf 6862945485923151052828))) (node (node (node (lf 1243039678521868309) (lf 8855364989270316662824) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1736904) (lf 4697931784) (lf 1736904) (lf 1736904)) (lf 16175177937) (lf 3219847)) (node (node (lf 1315079681447624741) (lf 9150666037728258162766) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 14027432081) (lf 1125976880844161036) (lf 14027432081) (lf 14027432081)) (lf 69827243499579) (lf 927833887450095656)) (node (node (lf 11879702673) (lf 141301337702414) (lf 11879702673) (lf 11879702673)) (node (lf 122610245066955) (lf 13556301844) (lf 122610245066955) (lf 122610245066955)) (lf 3440913) (lf 7895918111459421437968)) (node (node (lf 4094124085) (lf 141303082745926) (lf 4094124085) (lf 4094124085)) (node (lf 2105565) (lf 9076897052742051069988) (lf 2105565) (lf 2105565)) (lf 3424585) (lf 8043618171436002656284)))) (node (node (node (node (lf 1812062219) (lf 8043555122140730982430) (lf 1812062219) (lf 1812062219)) (node (lf 4228341815) (lf 1157562558757945448) (lf 4228341815) (lf 4228341815)) (node (lf 1621361844068098088) (lf 1108013059601661990) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3359067)) (node (node (lf 32437673615371) (lf 8043618184630142189620) (lf 32437673615371) (lf 32437673615371)) (node (lf 14631420107) (lf 1126015363751493640) (lf 14631420107) (lf 14631420107)) (lf 1675407238955171892) (lf 702640711203520528)) (node (node (lf 128105521160357) (lf 17247092744) (lf 128105521160357) (lf 128105521160357)) (node (lf 12544308438262711230484) (lf 111061009383438) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 139105067180253) (lf 981886979388424227)) (node (node (lf 11363716799950966136868) (lf 945844442769276954) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 6241820701) (lf 111061009481754) (lf 6241820701) (lf 6241820701)) (lf 3490079) (lf 7379400274593406222360))) (node (node (node (lf 112161729937549) (lf 837756400565698590) (lf 112161729937549) (lf 112161729937549)) (node (lf 516145) (lf 2550251528) (lf 516145) (lf 516145)) (node (lf 68727060930637) (lf 1108000964973576262) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)) (node (node (lf 85837127663781805736230924) (lf 8043744288718243676218) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027432077) (lf 1107962482066046988) (lf 14027432077) (lf 14027432077)) (lf 1684412239320891446) (lf 702645109250031640)) (node (node (lf 90673421238059478307602444) (lf 141303753916424) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1777753) (lf 13556301838) (lf 1777753) (lf 1777753)) (lf 1056881) (lf 1135024762163740739)) (node (node (lf 3825655833) (lf 1157540563961659428) (lf 3825655833) (lf 3825655833)) (node (lf 8523604059) (lf 8560235090792355086362) (lf 8523604059) (lf 8523604059)) (lf 3506477) (lf 6420178592157042720796))) (node (node (node (lf 82209907429036952849072140) (lf 9150404808059149271080) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1515681) (lf 84664945688584) (lf 1515681) (lf 1515681)) (node (lf 16174932143) (lf 9224480049914646020200) (lf 16174932143) (lf 16174932143)) (lf 3342709)) (node (node (lf 270353) (lf 9150548940839411433544) (lf 270353) (lf 270353)) (node (lf 7583965263) (lf 7748371178268217606156) (lf 7583965263) (lf 7583965263)) (lf 9445854497302812229816) (lf 927827290380328988)) (node (node (lf 1450159) (lf 1125988426924900364) (lf 1450159) (lf 1450159)) (node (lf 14564368585) (lf 137452510461966) (lf 14564368585) (lf 14564368585)) (lf 3514795) (lf 5829855753602429288464)) (node (node (lf 16711622825) (lf 141303753916454) (lf 16711622825) (lf 16711622825)) (node (lf 761945) (lf 945866983428735012) (lf 761945) (lf 761945)) (lf 3408193) (lf 8043555121041219354652))) (node (node (node (lf 1499295) (lf 8855419032465845207080) (lf 1499295) (lf 1499295)) (node (lf 12027664488512367419458) (lf 134148203528200) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 16443662547) (lf 3391869)) (node (node (lf 12080971941) (lf 981902374967394390) (lf 12080971941) (lf 12080971941)) (node (lf 1728595) (lf 1098955282677547020) (lf 1728595) (lf 1728595)) (lf 139105067032763) (lf 1116985074618228776)) (node (node (lf 16174686381) (lf 141303753916430) (lf 16174686381) (lf 16174686381)) (node (lf 122610245001371) (lf 134148203528212) (lf 122610245001371) (lf 122610245001371)) (lf 3178773) (lf 7379454313390888255504)) (node (node (lf 4094074925) (lf 141304022384710) (lf 4094074925) (lf 4094074925)) (node (lf 1777825) (lf 115454224416806) (lf 1777825) (lf 1777825)) (lf 3490125) (lf 837755301054070812)))) (node (node (node (node (lf 42334217707533) (lf 8043591150937750011934) (lf 42334217707533) (lf 42334217707533)) (node (lf 8523341879) (lf 1157562559697469558) (lf 8523341879) (lf 8523341879)) (node (lf 128108608430249) (lf 1126029657402867750) (lf 128108608430249) (lf 128108608430249)) (lf 3440993)) (node (node (lf 10404369013426501148682) (lf 1080962875072053300) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12249124504285802504204) (lf 1099008059235991560) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 136905641074869) (lf 783705503086960656)) (node (node (lf 1044936280432255140) (lf 90170758299656) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 16443416787) (lf 1107970178647539726) (lf 16443416787) (lf 16443416787)) (lf 9445872513900345000124) (lf 981896874993221667)) (node (node (lf 16443220149) (lf 1062938033081122842) (lf 16443220149) (lf 16443220149)) (node (lf 14832853205) (lf 1098962979258679322) (lf 14832853205) (lf 14832853205)) (lf 3309861) (lf 6862900447727854010392))) (node (node (node (lf 25840603766799) (lf 8043708244528061857822) (lf 25840603766799) (lf 25840603766799)) (node (lf 1056825) (lf 127550328258568) (lf 1056825) (lf 1056825)) (node (lf 13429788191944845393964) (lf 1044950575827714130) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3260781)) (node (node (lf 8117414157133615939724) (lf 9150566947541339553850) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 130306960629901) (lf 111060069810188) (lf 130306960629901) (lf 130306960629901)) (lf 136905775308983) (lf 837753098071392280)) (node (node (lf 12684992677) (lf 88520081391628) (lf 12684992677) (lf 12684992677)) (node (lf 5973401625) (lf 134148203528206) (lf 5973401625) (lf 5973401625)) (lf 3162371) (lf 1117012562409111619)) (node (node (lf 8120639541) (lf 10805100582) (lf 8120639541) (lf 8120639541)) (node (lf 6376054815) (lf 90164651409444) (lf 6376054815) (lf 6376054815)) (lf 3457327) (lf 7526983236581629083676))) (node (node (node (lf 114359947894924) (lf 9150422822457658785832) (lf 114359947894924) (lf 114359947894924)) (node (lf 2105505) (lf 1062934181702746120) (lf 2105505) (lf 2105505)) (lf 131956832059566) (lf 3277175)) (node (node (lf 1319057) (lf 9298239987019668127816) (lf 1319057) (lf 1319057)) (node (lf 5436416017) (lf 9224110704167666089996) (lf 5436416017) (lf 5436416017)) (lf 69827377979499) (lf 85770363232284)) (node (node (lf 7583703087) (lf 90170758299662) (lf 7583703087) (lf 7583703087)) (node (lf 14564270233) (lf 84664945688596) (lf 14564270233) (lf 14564270233)) (lf 3178765) (lf 5829873768000938803216)) (node (node (lf 1414197357364871227) (lf 13557309510) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 106390194915959185433296928) (lf 1107996570014367780) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522881) (lf 6862999529118679597084))) (node (node (node (lf 48929945329673) (lf 9298275998224501112872) (lf 48929945329673) (lf 48929945329673)) (node (lf 1646665) (lf 115454224416776) (lf 1646665) (lf 1646665)) (lf 2023667) (lf 3506557)) (node (node (lf 1324087979945549858) (lf 9298239996915272777818) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1522266157712302146) (lf 1098989369148997644) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 1135045111048782010) (lf 1080958476085461027)) (node (node (lf 12550856885) (lf 10805100564) (lf 12550856885) (lf 12550856885)) (node (lf 138003407790235) (lf 115454224416788) (lf 138003407790235) (lf 138003407790235)) (lf 3375385) (lf 7600959357463881646096)) (node (node (lf 8389107757) (lf 141303620386932) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 137447141326886) (lf 876611) (lf 876611)) (lf 3162451) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 22541666230281) (lf 981870489130188828) (lf 22541666230281) (lf 22541666230281)) (node (lf 16980091067) (lf 1157554860700041298) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 135253487173670) (lf 16577798375) (lf 16577798375)) (lf 3342675)) (node (node (lf 118759605141657) (lf 1135001672554086444) (lf 118759605141657) (lf 118759605141657)) (node (lf 15638077641) (lf 115462277578760) (lf 15638077641) (lf 15638077641)) (lf 68727597867093) (lf 3441023)) (node (node (lf 26940786663433) (lf 1135043453995942008) (lf 26940786663433) (lf 26940786663433)) (node (lf 119861130461395) (lf 90162369560590) (lf 119861130461395) (lf 119861130461395)) (lf 68727329366077) (lf 1135002771931029550)) (node (node (lf 133053390700724) (lf 738678859909857306) (lf 133053390700724) (lf 133053390700724)) (node (lf 9224362949183415074970) (lf 1044950569250865172) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522841) (lf 8043744265628499492880))) (node (node (node (lf 9887797121271134789642) (lf 7600896314765679738910) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 12819325103) (lf 111060069744648) (lf 12819325103) (lf 12819325103)) (node (lf 1117024664621465800) (lf 127556905664582) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3162467)) (node (node (lf 119859250970779) (lf 7896107285733515526202) (lf 119859250970779) (lf 119859250970779)) (node (lf 14832738507) (lf 1126035154961088520) (lf 14832738507) (lf 14832738507)) (lf 1135041812513849524) (lf 963849490866135056)) (node (node (lf 1523884) (lf 13557309448) (lf 1523884) (lf 1523884)) (node (lf 65426781003847) (lf 945846087204503566) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634616894) (lf 112158642372643)) (node (node (lf 1396149973103861798) (lf 90162503909409) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16980353237) (lf 1125984577425817626) (lf 16980353237) (lf 16980353237)) (lf 3309863) (lf 7600842268271616311320))) (node (node (node (lf 9961593097067841052682) (lf 9298140884738121613342) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1564833) (lf 90162369560584) (lf 1564833) (lf 1564833)) (node (lf 138554573168844) (lf 1126027463748436072) (lf 138554573168844) (lf 138554573168844)) (lf 3482023)) (node (node (lf 52231030431771) (lf 1135009369135480890) (lf 52231030431771) (lf 52231030431771)) (node (lf 12322848423588720590862) (lf 8559982881516640485388) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 2039929) (lf 981868287690825752)) (node (node (lf 15906218125) (lf 88520081850380) (lf 15906218125) (lf 15906218125)) (node (lf 5973286937) (lf 127550328717326) (lf 5973286937) (lf 5973286937)) (lf 3293443) (lf 1135039055815114787)) (node (node (lf 12416639145) (lf 141301337702438) (lf 12416639145) (lf 12416639145)) (node (lf 14967070879) (lf 1098968476816818212) (lf 14967070879) (lf 14967070879)) (lf 3424567) (lf 9150296715071022415900))) (node (node (node (lf 46731190542357) (lf 9298059825442386935848) (lf 46731190542357) (lf 46731190542357)) (node (lf 14228750536) (lf 1062939679260966920) (lf 14228750536) (lf 14228750536)) (lf 13577380161131920359472) (lf 3506553)) (node (node (lf 1315075283132653602) (lf 1080976069211586636) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 14027448465) (lf 1062926485121449996) (lf 14027448465) (lf 14027448465)) (lf 68727731871803) (lf 981871586225446942)) (node (node (lf 7583703057) (lf 17247551502) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 1044925280483049492) (lf 121510733439179) (lf 121510733439179)) (lf 3244303) (lf 8043483056850111528976)) (node (node (lf 1532059) (lf 127554154201158) (lf 1532059) (lf 1532059)) (node (lf 1826977) (lf 9224317882944665042980) (lf 1826977) (lf 1826977)) (lf 3260743) (lf 7527109337371195686940)))) (node (node (node (node (lf 1188989886728896521) (lf 8043537107742221467678) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992669) (lf 1157559260223012968) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642281) (lf 1126015363751493670) (lf 66528037642281) (lf 66528037642281)) (lf 3424599)) (node (node (lf 50029859676187) (lf 8855337970971087274030) (lf 50029859676187) (lf 50029859676187)) (node (lf 119860593524939) (lf 1044950569250865160) (lf 119860593524939) (lf 119860593524939)) (lf 1675407239156768852) (lf 684626310546522128)) (node (node (lf 89462576903014139050622984) (lf 88520081375240) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1744981) (lf 738675003700232206) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788) (lf 981884780365135907)) (node (node (lf 1482805) (lf 141297579507738) (lf 1482805) (lf 1482805)) (node (lf 8389369947) (lf 8560027925209495666714) (lf 8389369947) (lf 8389369947)) (lf 3440925) (lf 5829873772398985314328))) (node (node (node (lf 112711552966797) (lf 8855274911780210950174) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226783) (lf 1125976880843948040) (lf 12819226783) (lf 12819226783)) (node (lf 8255283307) (lf 137452510462022) (lf 8255283307) (lf 8255283307)) (lf 3309923)) (node (node (lf 51129237069845) (lf 8043699252721969889338) (lf 51129237069845) (lf 51129237069845)) (node (lf 121509793849485) (lf 945832893064790028) (lf 121509793849485) (lf 121509793849485)) (lf 66528440148023) (lf 1116971880478695440)) (node (node (lf 11068316686594672459788) (lf 129749620105224) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14967038163) (lf 1107975676205760526) (lf 14967038163) (lf 14967038163)) (lf 1056895) (lf 981902372551442467)) (node (node (lf 2023607) (lf 90170758578212) (lf 2023607) (lf 2023607)) (node (lf 16980353181) (lf 1098989370088521754) (lf 16980353181) (lf 16980353181)) (lf 3506473) (lf 1080947481909264408))) (node (node (node (lf 26939175854093) (lf 9150368779262130241576) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548449) (lf 127550328307720) (lf 1548449) (lf 1548449)) (node (lf 138554371571884) (lf 1126035160329830518) (lf 138554371571884) (lf 138554371571884)) (lf 3195253)) (node (node (lf 270367) (lf 9150512912042392404040) (lf 270367) (lf 270367)) (node (lf 1712209) (lf 738667307253137420) (lf 1712209) (lf 1712209)) (lf 113643749955258445145505848) (lf 783712101566103580)) (node (node (lf 34637770711055) (lf 1157552656979132428) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564384969) (lf 127556905664526) (lf 14564384969) (lf 14564384969)) (lf 3416479) (lf 136347898544195)) (node (node (lf 12416622745) (lf 134151224066086) (lf 12416622745) (lf 12416622745)) (node (lf 778333) (lf 945846087204782116) (lf 778333) (lf 778333)) (lf 3391803) (lf 7379454319987958022172))) (node (node (node (lf 1243039680132481045) (lf 9150512894450206359592) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 1736908) (lf 13556301832) (lf 1736908) (lf 1736908)) (lf 9445818463007429755056) (lf 3244411)) (node (node (lf 99517413531813) (lf 1080977168723214414) (lf 99517413531813) (lf 99517413531813)) (node (lf 16174948553) (lf 111060070219788) (lf 16174948553) (lf 16174948553)) (lf 67627146502203) (lf 963862685005930536)) (node (node (lf 16174686383) (lf 141302814277646) (lf 16174686383) (lf 16174686383)) (node (lf 138003676356819) (lf 115454224154644) (lf 138003676356819) (lf 138003676356819)) (lf 3457297) (lf 8043492064049366286352)) (node (node (lf 4094124077) (lf 141303619682374) (lf 4094124077) (lf 4094124077)) (node (lf 1810593) (lf 9224471005331995918372) (lf 1810593) (lf 1810593)) (lf 3375437) (lf 8855274910680699322396)))) (node (node (node (node (lf 1155085) (lf 6862972508620426952734) (lf 1155085) (lf 1155085)) (node (lf 4228341791) (lf 1157559260491448428) (lf 4228341791) (lf 4228341791)) (node (lf 1621357445551554600) (lf 1126027458379579430) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3318163)) (node (node (lf 50029859659787) (lf 918833288486420532) (lf 50029859659787) (lf 50029859659787)) (node (lf 1679437) (lf 1062977062656868360) (lf 1679437) (lf 1679437)) (lf 139104664576181) (lf 711647908310794256)) (node (node (lf 101166882300068) (lf 10804690952) (lf 101166882300068) (lf 101166882300068)) (node (lf 14564368595) (lf 945840589646282766) (lf 14564368595) (lf 14564368595)) (lf 139105067180221) (lf 981886979388497978)) (node (node (lf 12416622757) (lf 1157540563290570778) (lf 12416622757) (lf 12416622757)) (node (lf 8389369933) (lf 945840589646381082) (lf 8389369933) (lf 8389369933)) (lf 3178789) (lf 8043483061248158040088))) (node (node (node (lf 918828892453732493) (lf 8043681222930297585694) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 499769) (lf 4697735176) (lf 499769) (lf 499769)) (node (lf 68727060930605) (lf 1126015363751493702) (lf 68727060930605) (lf 68727060930605)) (lf 3309929)) (node (node (lf 846764701413228684) (lf 9298122885732774887482) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 15906611405) (lf 1125976880843964428) (lf 15906611405) (lf 15906611405)) (lf 136905775538391) (lf 711652308504789016)) (node (node (lf 11879686309) (lf 137447141023752) (lf 11879686309) (lf 11879686309)) (node (lf 5973401685) (lf 115454224154638) (lf 5973401685) (lf 5973401685)) (lf 2105597) (lf 117656200593443)) (node (node (lf 8120639543) (lf 1157552658589745188) (lf 8120639543) (lf 8120639543)) (node (lf 6376087583) (lf 8707908122574102265882) (lf 6376087583) (lf 6376087583)) (lf 3359023) (lf 6641539521041959993372))) (node (node (node (lf 82209907429036952849072136) (lf 7379535391378320605224) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105529) (lf 111061009383432) (lf 2105529) (lf 2105529)) (lf 15503843503) (lf 3162487)) (node (node (lf 1319071) (lf 9298122893429356281928) (lf 1319071) (lf 1319071)) (node (lf 5436465169) (lf 8707601870102859120652) (lf 5436465169) (lf 5436465169)) (lf 9445854497302006923448) (lf 981870486713819164)) (node (node (lf 1564847) (lf 10804690958) (lf 1564847) (lf 1564847)) (node (lf 16711885013) (lf 1044950569250865166) (lf 16711885013) (lf 16711885013)) (lf 3547567) (lf 6862873421732043227152)) (node (node (lf 1531963) (lf 137449758998566) (lf 1531963) (lf 1531963)) (node (lf 761937) (lf 1044946175231066148) (lf 761937) (lf 761937)) (lf 3440961) (lf 9297933718055750565916))) (node (node (node (lf 14429905055) (lf 9150566937645734903848) (lf 14429905055) (lf 14429905055)) (node (lf 1468216364308684866) (lf 135247849373704) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2007283) (lf 3416479)) (node (node (lf 12081004709) (lf 9150666042126304673878) (lf 12081004709) (lf 12081004709)) (node (lf 50033618231379) (lf 1125976880844423180) (lf 50033618231379) (lf 50033618231379)) (lf 138555311407322) (lf 1134999473396146216)) (node (node (lf 11879653521) (lf 137449758998542) (lf 11879653521) (lf 11879653521)) (node (lf 138003407855819) (lf 135247849373716) (lf 138003407855819) (lf 138003407855819)) (lf 3195157) (lf 8043537100045640073232)) (node (node (lf 4094074909) (lf 141301338685522) (lf 4094074909) (lf 4094074909)) (node (lf 2105553) (lf 127550328717350) (lf 2105553) (lf 2105553)) (lf 3359055) (lf 8043681221830785957916)))) (node (node (node (node (lf 42334217805837) (lf 6863008537417445982238) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243487) (lf 76966753566728) (lf 4228243487) (lf 4228243487)) (node (lf 136905372803273) (lf 1108019656671526950) (lf 136905372803273) (lf 136905372803273)) (lf 3473761)) (node (node (lf 120409073885339) (lf 8043618185729653817398) (lf 120409073885339) (lf 120409073885339)) (node (lf 12249124504285802504204) (lf 1108015258624950280) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104664330421) (lf 810727102260609040)) (node (node (lf 12550791341) (lf 10804838408) (lf 12550791341) (lf 12550791341)) (node (lf 16443449557) (lf 1125984577425457166) (lf 16443449557) (lf 16443449557)) (lf 9445872513899808129212) (lf 1080976068271767587)) (node (node (lf 16443154597) (lf 1098966830100152346) (lf 16443154597) (lf 16443154597)) (node (lf 14832853197) (lf 1107970178647638042) (lf 14832853197) (lf 14832853197)) (lf 3326245) (lf 7600770210677578252312))) (node (node (node (lf 43432789811215) (lf 8043735266125826129950) (lf 43432789811215) (lf 43432789811215)) (node (lf 96718788214909369626001440) (lf 129749619949576) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104396091597) (lf 1062964974337228882) (lf 139104396091597) (lf 139104396091597)) (lf 3285391)) (node (node (lf 990895282853224588) (lf 9298140900131284402234) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8707854109071898132620) (lf 6051225687487578062860) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1117028513516142774) (lf 918817891968114712)) (node (node (lf 11611185293) (lf 88520081440780) (lf 11611185293) (lf 11611185293)) (node (lf 5973385289) (lf 135247849373710) (lf 5973385289) (lf 5973385289)) (lf 3195139) (lf 1135026961187029027)) (node (node (lf 3825541145) (lf 17247551526) (lf 3825541145) (lf 3825541145)) (node (lf 8523604047) (lf 111061680570404) (lf 8523604047) (lf 8523604047)) (lf 3506479) (lf 7600770212876601507868))) (node (node (node (lf 936845490254913676) (lf 7600959370658021179432) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9445588753034933305504) (lf 1098962979258581000) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16107815086) (lf 3342711)) (node (node (lf 303139) (lf 1080973870188331080) (lf 303139) (lf 303139)) (node (lf 7583965201) (lf 76970511876108) (lf 7583965201) (lf 7583965201)) (lf 69827377979483) (lf 783713199668355102)) (node (node (lf 3288702993) (lf 10804838414) (lf 3288702993) (lf 3288702993)) (node (lf 16711884953) (lf 111061009383444) (lf 16711884953) (lf 16711884953)) (lf 3244301) (lf 6198808649475800924176)) (node (node (lf 1548475) (lf 13557047366) (lf 1548475) (lf 1548475)) (node (lf 1827037) (lf 1126010968523882532) (lf 1827037) (lf 1827037)) (lf 3547567) (lf 8043591149838238384156))) (node (node (node (lf 10330428900450345582600) (lf 1116985075021316136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 44535120453641) (lf 127550328717320) (lf 44535120453641) (lf 44535120453641)) (lf 16846315731) (lf 3539325)) (node (node (lf 1324087980348203042) (lf 1135026961321525338) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1522266157846519874) (lf 1107996568403755020) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 138004951417018) (lf 1135001672419213347)) (node (node (lf 16308953269) (lf 13557309460) (lf 16308953269) (lf 16308953269)) (node (lf 9224371956933029675210) (lf 127550328717332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3408153) (lf 7896107262643771342864)) (node (node (lf 8389107741) (lf 141303754604662) (lf 8389107741) (lf 8389107741)) (node (lf 194620672196642) (lf 115462277578790) (lf 194620672196642) (lf 194620672196642)) (lf 3195219) (lf 8043735265026314502172))))))
set_option maxRecDepth 524288 in
private def p20879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1544031878b07e6095c48880090beb021c3d7429b8a760fdc12d825d0aa2018c3c581bd0a9e17c429b890507360994025801b05b20a6a0dec5370a7624140ff80d10aa214e448183f704ba096c2bf8661037a227467587af0692070c041808100ce018c478878b000e002443d88df11ce038c07788850032057c132804b05b217d2473c52d04b6095c12881a3023a121420584d0837b14e429d89030afe06f467587ae837b06f4068834900ca0202464c0d3073601943fd48978a7214dc6364887847e020c2eb85818cca16022e5c5d7047d15460ca855104b6095c2e5811b110714ec29c8c908b9715441fb8433083a0f9412d82570b960b341558035027e045a2e5c53b08b1154629d878b19d61ebc069801710f6001c0b188830aa215b42e580589107001c29c853b1206070c1a480d319f921ae069808500b221a62c086650ad9172e29d83f704b60974030878b07ca0b5c16c88ef00960aac16645578aae172a2e1c6830b85161631185848ff707fc05a4729891233d22e0c53b0b82103439445c18a76170446f478587ba15be2c086650c39154e2a9856e8cb319b432c442d93da281c1938a18843714ec29b821b085a2412394c41310f517062078868885b10e4443421b8a76086a1a2c53b0a7210b448187af10f6237c209800d1259086e21a843b1109012e02583450b8214ec10d434584b6095c08b403b8096337c29d88e70a6e23ac128825b0292220c1a28785007633a43fd45738aae15ca393c4770805170629c88e90a76239c2e0886b081e012c4db892d0206272a2e0c04b04b6095c08e427384e6150663083fe8097012c3c2819587ee096c12e80608097012c67d853911d214ec47383f707e60654205840d05162322219c25b04ae046a1a2c3f704ba096c031421b8a72086a0cacd050a7214ec1f6825d04a202fc3fd8195043710142144195832a225c66f853711d614ec47383f704ba096c077888300c600ec3c2419599be14e4474853711d612240ca8c67142d0656633853b11ce14dc47584330a7223a40de81f90912063c68280e30e4e1ca429681950b82153c33084d1068a23241ff80f5083a18a42a085e30b4614e4474853711d6122448581f91a0a1c9c394853b11ce0fdc12e825b0852109c080827d00c627443c280fb01fa059c10d827913dd341666f853711d628346338a0f0a06327c50a4d038c4e0ffa322c5530c89340624281a2807702a40958437003200ec4a846438c8615442f6828499ff038c0d14cfd8b02020a2d8c5570b6133ee09f803499f30fdc1f9828a99ef059c16f846899eb07e42884cf38cee19d2636c47518d933c6241840299df03bc0d145878aae161a676c483031933ae1f9825d04ae021a674c3ed04ba094405f4ce783ce0612633c47718cd339629d853708b2100427c45598cd61562671cc7501fd325e2d48c9704f133860c980ea99bf14ec29b84468faf108426c44cf82e203bc08b433b867607cc0f787d686771f4c0fe87f284370cec29981b7043612bc11f84cf0cc6175a124c24907ca032a05dc0d9017533761ee85270c0218623cdc041007e1e6a66dc473080533661aa83228d030b8c1e28cd30d020fec1468cd786aa09ba237c53b05de11ba66ac53b08dd334e1ce839f04dd1e9e14682cc8f3f1e7c01e87a68bab175411f468185c60b32262c681047d130626084010989334623e818a999f155c31246638aa2198a2d9c6770b65333606c83ad005e02f2310c6770c1115562aa862107b9332e0fe85f5872e10ec09a829f0b6a188c2fa46818ba618063418680813b027430085898cb61622664c42509b1331e104817104bd33161d58520998712042014cc18812100a2b3c65b0acd32fe0a58cbc8b9b1a0c2e64cbd83d204a2295c52f077e14aa65dc52f0a5532e6298839b047e02d42ea8cb78cee163265ac53508ce32ce11f86450c8e1762658c65b0cdd32be09f8030995b11f4201460d8d061832655c47d098517de32086830bed18ee335863a995331d407d4ca78c520ffa652c4090985328e1b18c8c99430fdc12e825b005a017a42dc5371942139427584ef11fd215e29d853910ba215c206885a994314dc463cca11182138e27188c6994313a426e88be993f14dc6434c9d8c2e17a22a6c5a905fe15343034c9b98d2168247bc53b0a7223da64cc54d0b51325e2a685ea9917098c6454c958202041407989ba99270984070853b0a72109c214827d020209dc07d85e90c2e169a648c405084d323e13e826a8a8b151400248a58a7614e42088413114932361318c8c91ef104420988f6991b0c9c645c27b05fe32262f1866d0bfd14f629e80048b3f15342cf4c87890232160f484f8990714ec29b8c7299030aac13742fd84c60bf263fc013004d31e629d853718f131960028c6501d515d6335857498fb0404079409b802602ac04d4c7b8c2e1812316c3ff05fa18b4301c63f0c0531e60a0844898ef0c8c1364c7587fe168c336862898e70aa42234c71820a03f2637c0ab00e131b618e84a098d718b41ff4c698cd6165a2aec66b0ab9319e29c8537033e128a4d9c9b3020a27e22a1c543000915261ff862f0a8f15242a3800498cb165c335853c804f02ac0134c6384f6178c2a0853f8a7e0012630c62918bf19b42f14c5d8cda168a62dc26113c1316607080fe98af0b6c0b2841108cd) (ReplayFast.packedGroup 6 0x27d446d8a1c86ff0dfc4ea443381f610bc63a41958a721dfa03ac40900e904664268855109e1034425407580ea22ac50e89d501c227c413083f307ca0ccc29c8537080a284c4738433007617040a58119034a31642d485d10c62153443883ff032a137442b840f1189153650988ab143a282420085390a6e0fb41f281e7023e05f41c189a3192a128c1b1854d11351dfe2a688748b83101450988ab143a28242b8853b0a7209741fb83ed07ca0494094845f03ce0b341c1824913460a4c1b18ca110ea153420784111121153643b840d10c50dfe4df8327138d094629c85c1117101d603a8c6707e60fb44738c768233100412e83f3031206340f382490f1501d61f983e50666100429c853707da096c12b8251080a115c08c8075024e07a40f38383052a0dfc0be88e70946153444289bf13d227d44d889ef116e041426488768a9b15342e089f88a9b0f941f68383110628021bfc25d04920f941f9833305ab33ac03d407584b6095c12884050232115c0a583f307ca0ccc29c853707da047c6728873034a239c03a836106fe0a4465082d50a9a1dfc4df89e913ea26c401d81050956215c430c4e110f91dfe12d8257023214e41388327141628144e389b510e20414206886e8a9b096c12b81190b8227a44e58a0504c203842a642d584b6095c08c853905aa218419389bf13d21dfc4d8486184b6095c08c8539140a271c4da877f8076041443242d58a7614e429b88cb11b2234c46b88d510c2229c3bf82d5081e07040b2821903e6035465a4075852a228403a80a69143096c12b81190a7222844618885137e27a44fa89b1007622dc08284ab10ed230e43c85c11429228612d82570232230c44289bf13d227d44d888b71141236e1938a0a918721e45004873880206322e0c5390b8223dc43948919072224401e878084a332f409481e7024a0f9429d83f708be0b341f283ed07060a4c1288ccd1942230a468c9e9142a266c6518a049187096c1288c830a5a0522460c26104ed22e62e088d5081e218245bc9f706c6264a455c4010a6e3212452c4f1196218aa451c42f07fd226e29d85390a6e23f443a889b11f6122450748838a6e236446884df11ad21e629b8879110622e426f88b691430414431487f938e328c4c545718812259c2b8896d12ea0c9c451896290f314dc46088b48ae322944b180e112ce100429c853704ba10144b7887903ce092443f81a502fa237445084a301fa15c42d485d10c72106243fc40104ba0fcc3c5818890f310144b7897512c614e443c88e511ce2374450887f10cb12ac43248a592ea259c4b18325114709840708539080a239c4b788dd11421634472803b095a2192450c283122921e60708401025206340a581a510f203fa43ac53b0a72236c47d841310e9213629d8539109903b608280ec912f09840708ce29127103c45648798b52174432f8975096a225c2b845c18a761702438c03b0a7614e443884e110ae230c20988aa90e314ec29c853710f1170643888f711a500ee29c803b0b8221fc20888e2911f19b42ff82fe90ab103c2088890909b224c4268413111d214e1308c62832b1394275819490a314ec29c8851114a228420788a28a9b153407f48518a7614e44298855081a2142473c40519f12396202843291bf31d407e48dd82162452436c86d10de103442f487f8a72170443f4873881a21ca460c8f309c223d244ec63107fd22162008325064e0c344fb4879920221e420988dc910713b4273819490f70384654480981a2019c0df8084900f00240af801910d51fd6179817b00c11f2e109851e8f4f0b843d347af85d20e7c1fd44678a6a119a24fc49f074e14723c6c53703a2126c26a40bf81b202fa3c5c07b039e021a33ac1ff0a1d182623c83408beb0d3c1e482e307f5164e06881fb003202d22b7c1c306920f742b780808b1b325c07e457192e225bc26489748aa30704088452d855600ca0cac03b0a6e14e4483819511ca10342a8852d13f115460ca88828a5b14dc1fb825b04ba01843c6803b0a72241c0ca88e5081a25bc496804d04d60aac4a741958a7614dc1fb83f307ca06543c6852d05820b34145840508b6153e0a581950a7614e41fb83f304b6095c1458429022e153c2a885711926248402689448ae3249402689488aa304fc15580348a9f259c64989628a5b14ec1fb83f30516101422c441d8c4615c21a2c16705be01521a0c40708050a6e20e840284370e6c3fd85110cfa06f631185928097012c40387f501321f2a025c04b106a023c4604063996611a2025c093011a212201dc53b07da09741288551007602fc404403b8a6e14ec48281ff073614e4481852d04ae09440de854f0cea00ec02584310e521444680889c8097012c0de854f0a76018c1a0887b11e2099446f40638a761544128825b0076052444283f704ba0064031878a809700ec2a8853b04b609440258cdf0292221410d801f12a100ee29d81bd0a9e0d04478858d00760a6c29d825d04ae0fcc04387af00ca22741fb825b0aa2018c3c588df068a21ec0778019110900ee29d83f704b609742a880630f1614dc482839b01a21fec00d803b04ca237c29d83f704b609742a880630f160fcc12b8087123200243d743418a76182429b8905073614e4481848706820c5429d83f304ba095c03385f490f714ec1fb825b04ba)) (q (ReplayFast.packedGroup 6 0x177c2ee425b81c231c2124c2610491095e34185b684a3317c2cc424981c2163203ac075025106560eb812b024d04660f3812881ff051c093407583ce0e0a01dc075007603ae0f3847d035e063203ac0750a7603ac01d83f708b20f9416682c1193e079c4ec80ff09060de40c6830d00ee029a07fc9bf04c20fcc1f28333138e0dfc13d88790bc60d8444740eb80ea14ec22d80e1007611641f2814b058214e41f98c9f03ce049c09580eb0852100c649810108ee120c4f889f513de279408c833301f6169c2d485a30c2e174433686050c62197c2cc80ff030a06940ca88a3085a31e407389b0832b14dc43c84b506c20be42458487113103fe080812b031e03bc07289b081d703ac241847719f20fb41f98c76807700ec24180eb80ea100a01dc0750a7200ec23e81af097d00ee1fb80750a7611641f2845b059a0fb464f838305260a5c12e824902960b0429c83f30666103401d82d5034a109c20181830556049c095854f01d6275464989f081d7094403a80e101fe324c2d3898f1292185c00a8563004900ee03a853b08b20b0422d8c9f07ca0fb41c1803b141228744d18363142627541fb83f304b6095c08d828b126a042c0ca403b87e60f94199803b01d6094612889be81d706941f283ed070604640a5807501c203fc2d385a90c2e17442f486050c6203ac2a684030232060c42d83fe80770fdc1f9825b04ae046c14588d104ee00ea206c96712b625b44bc8ca312e9094643f89d88233098413189e481d709ec4f289f5131e0d8c17f407591ca15c408c840501d6272c22b80750a7214dc12e88ab11ce276401d841313860a443bc824904a22144219812710e232842078411081a17e2207c871007614e429b840e886722ac4ec88e7080a272c20489d5137e100429d85390a6e047c0be8449094627344e885031242132414188e084a301d408c845701d610144e588e713860a5420489d5007612c4379825081d701d464f8571023210240758a1d13e2101450980e108ae052c20085390a6e0974473803b082627fc1488779049210cc095811f194206340c58871034a063c07f85a90b46174433686310b321504207c5970b82103c27088668a83098420885408867098464f8a1d01c214ec29b8449192a10cc50c45f990c22172075cc9f01c204642028457029610042fc89e9142a09843088127031a062c09581a5031e03fc2d485a30ba219b43188599109a31e407589b68c23327c50a826101c2052c29d853703ae047c2248a0d109a10bc314862b0cda196c2d1866f01f627e414a8361125a13c40818503136e319c50745f980ea04642028457080217e40f38779031a33e4209861100f20942308c03b193e12ac4f085390a6e09c450088ad09c223822fcc4010bf2184403c818c8c2317e408c845700ea239c202814b0a7614dc08f84490c220a54379c30104d9189e26484b48c23327c0708c5b0c22069407f85a90ba218c450088a313f5184603a840107da327c1f2838506160c3c62d803b031221440c784ad193e038450089fb085e0ffc31486270cda19ac2d1864d01f6124c4d98c6713f917e62b8811908ae01d464f88e70076104c1df825d049203840a582f5080214e41f683e504a20c3418484b109560e14187885101fe0a442d485d10caa1bcc0938ca10b2e09c41698339058a0cac2fc86470c211bce2b884010a7614e429b825d07ee096c08f817d0892128c030859704e227d44f789ed0a06123a2cbc839007e1e02209c53b0efe165c209840f1199165e29d853911da104446742779022094208cc277023210142048719142509de08c82770812275213bc4050b2e046429d840908be01e413b4597823210040c4818f193e0384092812b0a76102422f8a1313e22874160826104ee0c9413d8cf90bc2178c428866b0cda03e42cb86290a8303941ff89bb085e31e450c427793e209841608075193e2874070840107ca0c343d38cdf191e286413b842f0a81046620287450de60fdc1f989cb051604623bcc37905291d162028075193e038437984010a7614dc1f2845f0e8a069407f88e70b5204642e889e9142a213c3188261064a213418687a7088d1d1629d845f04ba04a40f3824901c21e2c38cc8e702311bce202853b08be0b04094812500ea100429c853707ca1de44df89cb0de606940be88e7094627442648719064a0c343d3826a8e33098413d84b50bce197631f865c8de7272c03a83e5058204ac200884b080206240c788ab13b226fc130853b0a7209ec2f085e30cd619b42cb862911ce00ec42884ad10ae273421783ff0e8a1bcc208871890af31e44d6885581be03aa3bcc25d0252079c1248075115614ec22f81d7080214e429b83e501c21de44f48a1504c21e2c0be84a3141e213c192830d06c21e9c66f8a0d109a10bc28188a48ce318fc338484f915628544f4826101c20fdc1f282cd058209ec2f1866d0c52320c426478b93d209844558a150582100412e83f30312213c42686290cda178c13d83250f15213e1fb83e519060b32426c8a314191de612e812903ce092403a853b08be10041f2877910970c9418687a711ce09aa408c4b110a11de642588e700f200ec2b8853904ba0fdc12d885101f212b4408803d00c21de2425c8e704a11db602080450ed9046629c81188eff14ec29c886c8b8314e444988568a9b) (ReplayFast.packedGroup 6 0x3302483c4e109da1cfa482c35b06ae09b2481c4fb120313fc23984328dff22ac37f840e88b31c8c148416f88b211840b78cd491fb0f0c1fd88fb869e0d3413648f78bea0f24136834d07f51ebe1e187ae91e70f2c3e546df808200fc36f487182ae049c3a3c13f10e21d1c47980f691eb212c2864893824e049407980f71126080447a48f3840223ca47ac22711e705ac12f48f1875a02fa449c0f7039a03ca3a6c8930c211d1e09f8871039a03da391c26b0d020a4a38fc13d024d1bfe10381268dfb03dc37cc201024d10ee21d871f0df210dc391443b887610e421a86fe88771bf421d87468e63162c2e547118e221cc4258874c91df132446b841891db0ddc31a42038252080c09248eb814223a6107812686ff037c0708007037e0dfc08747af869e1eba473c7fb0972100a472c14701fe00dc102809f0175238e0e388e182e2080c12f457b85fa15ec30348df826e049246ec989015625ea349c8db11ba036406e8caf01ba0364070898912f6250c055869312be013448f48dd81be03844d448db81ae03640f380a08c8f040c07d86470b412366241830891af327431b48d3869a23461e483fa919f12040c548cd98ba317c13c84af01f9061e0cf81869197083c05d48c58cbe12e425d840291870d4421348b9880a336a45bc33108f60c222dec1d50b7904ce2d98132915b0aa414848ab84221114207485d8216106442e80fc914f3354207841b19b610ca452c3770525228e23c8cc091430aec135445d880a11ac22e4779873e0e9418542bd857a11ac225403b80761de2311c03b0c451ebe01d87ae8beb00ec2fa468180761a022e0c03b0b810fee01d83fa84bf00ec12f4275864e09d244dc879108d1fce04787f2911b00442a3488b9116223426f88889133125417e889398f6194a448c5ed05f9223e16088c0910b0f041118cdc902b180429448138ff220ec04688ae8f671ecc40a80931025220e180838090ff038446f487d821603ea43cc8bf011a201243bc1e7024d21d60a581248e17132438540a783ce029a41ac4df106921ce155829084e712ac1394871827e03ca437c2230a5121b6254852690cf11fc201463b8c7610f2432c10501f5218e0c980e890c304140738c9b01f5217664c863890b7069442bc18f0311202640484648bf717ec13d461f8c3e0a52259c4c90965214664e88c0909f00542a3484d828e0492425ccf30a391536008854c9073039c408c59918ba03f2404c6450d11201e15882908ff7072c21347f581aa148428f85530b02015c11d80848faf0e741c247cb845e032a3d3c47f06f60c2a3cfc4c908291e6e63d82fe8f170d4c0434781880a100a3bfc37b0c691de6104816904bd1d164a6894b04bd1ca64cb899504bd1c6626484908d0703cc08080fa88df11bc0bc826b05d6335233bc463082d19d60d280fc8cdf0c9c13c44c5898a14a2336c19f031111be237817902ea03ca335c1a101e9199627f84f7040e10ca32fc1cb0825196e19282788ca30c74136464d821603f231dc63b1a05191e634862a8c7f0c74137463588fe0c32319c27d04cd18c664e82788c5f0c4417d462b8206039a314c30f0c060bea312c30f04dd188e136826b069a0e941fd461f86c20bfa30ec27d0c370c3c13646198bc614a230bc28304f118560958c7d052e10e4135827d082d184e0c786118992124a2efc5df07fd183e187860584f217ee64482fa8bf30ebc10980be85730ae413745f3831e12922f8c10d01cd17b663d859c8a9b01342a1854d004917a632284648bc7155434545df98f60bea2eec4810319176e23286450a4115be17f836109fd086e16e880681a7034c2b740d181a2086a2ecc0d11971175e3cd879e8ba70d0c40445d18a6219d22e7c5330e51171e06887fa8a7314e43eb45c1839a331a2dec5391991134629984d0816b034405a45278a5e149a294c52f0a51148e29785228a4b14bc292405381aa014a285c5310a15039e06f80e684eb098413a427984c209e2074c0df01d1039606f80e480b3035402c405581aa0152234c53508d1021606980848103034c040407f81a601fa041c0d301051436298850c8a2314c428845098a621422287c5310a1d119629a84648b6f188c2fd45958c461652002c5d1000915ee2e8857a8af3185c2bc45ad8c8e17ca2d4c6470b79168e332860e8b1b19942f6458b8cca171a2b8c6770be1158e33b85ce8abf1a0c30a455b8c7e19422a7c63f0b15153632d855e869719b41a5454b8cda18d22a0c66d0ab514ee335864c8a6f19ac31943ff8c5e0ffa1eec62507b9148630f83dc8a3f18741ee451d8c360f7228dc61907b90d2e309834a847f176c11f45198bb208fa002c54b00090bee13182fa85ff098c17f405781aa015a07ec0e101f903ee07080fa84f7098413d40c9819e032226cc3c50f4d127e29b849e89af14dc3e5434581aa0d1226ac53519ed134e06f8ce0899f073426744bf8a6e331202ec0dd00b9016e06e805a80c30374030405f81ba017a05cc0d9017102de06c80b6817b036405e44b58a6a315a043c0db010d10ce29b8520885b14e426c44278a72135a209c53909a9104629c84d28197035c065440f8a6e147a206c5370a390fde29b851a87e714dc28c43ed81ba1fd21f2c20f19990dfe11f85d705f319942d642d5847e0f7466785dc84ef174c11f425d847e))) (q (q (ReplayFast.packedGroup 6 0x36c3d480d90fda03743bd80d7105a014c1fa8255019a093c1f78259047e17542e5841d0b0a203c67982f91152211442c80070ba622cc2f18433085a21e4205841f0736174408888bb01c60b7c21b80591102005c0a4484583ba270c41e84fd00a621124e1c0d7105a03644ddc223009520f606c81dd0fda035c416824f07de07dc0ff8895107a21e2422c0db0f5203643f680dd0ef6035c41683f5019a08fc2ea858519e6203c45485bd0bc622cc1a180670101203e2c2841d068e20122f1c485093221e41cd850c89fb03743bd816302ce21644da88ba83bb014c06e80d7019a036413984fd011a07c43b781dd07a20f641ea8343068e0d2441f8837108a141402585250b9a09740b18167101e240442145cd87ea035c0df81bb101e207424e85bc8a4b0fd412a80d70d1a19fc29384a90826121424c85cc8a0b035c06c85e283bb035c27e808d00a603640ee880f009609cc0df80dd01ae02343b78163000e07c4066852f0432141412e823f01561a3420e805907a614a20eec0d709fa023406e876f04e6014c06680d9049e0fbc29281dd046606d40e181bb1042211440e89b510860b7c0258819095212f442083bb0a4e1a2c2aa8337107b126c219481981ae023406e876f03e20fd412a878d084e197c19b884708161214286867b0c8a1c0a0eec0d701b207742f1c2190095077627e808d0a4a037406b876f00a6033406c824f07de07740ad81671032210c4808455106e20f4025890305ba0efc2078529066e178a2e6c50d108d077627e808d019a14940f882770b9a0772490c0670629077627e81f100a60772480c3f904b2108c66a480580120b74401c08501560162292c0d70a6a14cc42189b51089141600381631242021227ec0d909fa20141f7824f1202103a27ec0d701b21f0c10b827303e6149440181c306921414280848109f9141629880d901ba1d9c06b87c300a603341fc82591436012c1e085050816335440081670989141606b80d90f860f0429880dd0ece03344dd880102ce0b7c12e82d50cd2141426849bb81ae03643e183c10a6203743b380cd0a521a1c345868d0cc60974268815b0a0a1f6c2aa845505ae1ff2292c1f30a62140406b80d90f86085c06e876704e6014c1fa8255019a0fe412c84fb009626ec66a8427085a2004254848502ce1494342868d19e6097428681bb07261f7c4dfc49d0ffd26ee02980d901ba1d9c49c8009000e1fdc21287d0936f001c49c48b581ba035c3b58167105d222e06b80d91062023c3f847f381ae03643f9479381ae036406d8793011e1e723fac345015602023d0c803011a211219bc08d0736211a139c0d701b2036c3d0808d0f2d014e1f7824f09b6103c06e80d7019a03641fc825901b6012c29789b3136220b43bd88bf0fda1ea41e0839b04e6059c0b1815b117621644458cd50842108c22a88bd115222c41a4800905ba00fc29087f50aa602ac029427381b21fb41f7824f09b6103c45f839b03fe035c41683c10446036c3d480dd0ef614bc06683f904b20cdc11f825d0d1a19a465d84a9116a22ec66a840b04e622f420f88a905ba0d1c16a427381b21fb41f7824f09b6103c45f839b09ba035c41683c101b61ea406e877b0e2e14bc34980cd0692155426882dd05ae140c13989ea916b033412e864b01b61ea406e877b07ea095416f870305aa102c1a4842711790cde06b882d0782088c06d87a901ba1dec29783f504aa03340df81b5038606ec42c889f117a22544da88bb05be26dc2138993095212f44598cbb116a0cdc2f149b78816109423388a90c920d1c2aa49b587f209642108cd49367035c06c84ed09c2226a4d8c0d701b2137c3f9c7f3106526b6193862e934725d42f588c0933705a40a448cb8746232a4cbc1df024d021e0e78359010d23c601788f09327074424e842c931f0054002498b863e0c841fd497985520a4a4bac0e1000911e623c84fe813b02fc1b1809c92e30a4c170829492df11cc28984fc92db0e7c13682e911f925a60c581c50319238e155828e8e470a3439148d3844a03dc47180f48c6b0b8423f877908fe18d4469830a92cf0c5c13649458522115c0944745915a0f14149462d84c618b21c0c94507de0f9c3a282f511b60e024b1cc9b18b1256e4ad8011002a25024adc93d002625624a4c19f01e9251606e80d90a5a251406e80d90a5a25224a8c4770f012536199807a929300444a44945927a004c4a24949802a236c4a0494591b62562496c40719591d164a2892d129a1d140088948929f24a41418a02929b251400a8013127925264b5837912b12516496893581ba0364296474584aa093c12c82470e8a0de44a0492d92d2005446d8990924b102423d84028c77140c31d49218b02172a48cc1ff0a19245623b8188922300f44ae4883800e243a37ec13d0df921a61ce83c3110502fe1b182fe814302841d180be8e07059c16f84668dc7070c1a4808310d2015a36fc34f066508b6241822d031a08a611480cb065e1b7a116c483045a01dc06586df878e0c32351c36305f9127e106849e86a30d4420846a18ab2003a178c2f100c11a761d780ba8d330e84207468f809a1a3c350800d0d311a5e34e86e30dbe1a5a34ec7030d3a01143514703807a1b7c3814871827e21c2485c2e508aa049409b814119a921c643881248dff0eac37f447188e2) (ReplayFast.packedGroup 6 0x33424c849b1052206c1a1806703760142034c0a30cc61e4c029896f090a10c406e80d7019a03643b187b9076e012c29785090932126c3f587dd07160d0c0dd806900a326141b1897f06260f4c3058621127e161c28e80510109142606b80d90f72088c1db87f313620e3c34285088cc7014c4b78485014610c406b80d90126026402584ed076a086433187c903e6142c342c8150ce5198e06b80db01b21e3c24c849b0f821edc31dc0691309176e06b80d91002023442145d988e215422d7c007037e0164058825c8aa30fd412a842708d6014a27ec0a309fa22f2291c0a301ae036444d451f8432149a091c1410245143663785750a7913f606b80d90f4113be05180d701b2227c40f808f0fc1119e29d84948147035c06c80a313220a4c0298467024e111427d44e78f022662272c1410345119e06b80d90146262406b80d90146264406b80d9014626940298129024e0a4c0a58141088a261c4c6846709c6231c27284eb11fd138e27784e909c512362048cac88cf098443d81031235118e0b382df0bb50f4e158829283f3067c191405381ae0364051805313220a4c14b8127025604a414a80d701b2028c029899d08ae1f644c689a503f2100a118c42f0c7507e621782610d2611dc31d899e83bb077427384e11091077641a882c80a70fd412a80dd01ae033406c824f07de036c02981dd03f20264049878f0eba08c43e2853502ce0b7c1e9804b0fb2086420785290f921a143448601071e07cc67986450a3614342338349090a102c21687c687a703640ee80d70b8d08c60ee80d701b2171c0ee81f90132024c1e9823101ae03641fc825919aa20f43e481f3071e14c420580dd0eba036c3c78053019a155428f867d0b5e163428684630f7600241424463890a035c06c83f904b2335441e87c9081603743ae80db0f1e0954127846312021f1c3d88489000e058c2a88cff0f6d0f4e06b80db01b21e3c1a383490f76118c3e3423183f2035c0ee8099012603641fc825919aa20f43e481f30a6203743ae80db0f1e014c06683d305ae0b743df87bb08aa118c02587b50f8e08640ad81c3098907e60ee805301ba035c06680d9049e0fe41f782590f2613f43dc876b108a07e444581c304620f4c16f82d705ba20bc413882308aa229c02588170fe608840ad81ff098908c60ee879303f2222c1a481c3108a035c06c84fd0f720e4406e876b00a6033402583b50aaa0f7434585730b0e08c42948235100a10ac41180071202202a118c1dd0f2607e44458349019a035c06c84fd0f720e44422804b076a1554324867d0d1603743b58053049e0fbc41787030fb214a4291840f0462132428687f28857161c2b9880283f3211406b84fd03ba036424681f90856171e1da804a83f3035c27e80d90f7207743c983f504aa0d0c19e8347105220ac411804b08c622d42e38663084e10b44c984bd0932206c40f87f303f201940dd821d0bb1198e23188b501ae20bc24680dd0ed6102c212880b000e016420e864908cd171e06b80dd0ed603643dc801b04ca2092231c3f904b2118a246c0d701ba1dac1fc825905be0b74417882308c7107c66a442b83ba035c06c84fd0f720e4406e876b0f2603341fc82590aaa14741ee867d0b5e32dc31085730b0e10ac4178cd5136a107c405882302c606fc402442b83ba035c06c84fd0f720e4406e876b0f26014c1fa8255049e0fbc23181670cc61214219842d08261fcc20584070ba210d421b88250f661234414842b103606ec4028265104510ae06b80dd0ed60954127842b002e016400381a301de202a215c24f04b2052407782650855123606b80dd0ed603643dc824f04b2019c24685c71036005c0a480e301de202c00381bf0221198e06b80d90f72093c1f78919106610cc24c8507924220a227ec0dd01b2077404787630a0e1fbc16f816701ae012c29784fd076e1e4c02983f504aa033412783ef0a521a24345864508ce102c3ec840f0fe60e3c2aa83491116198c21647d9849e0fbc4814663890a1a14679868b019a03641c7850d0aaa07e41a187dd093a1faa283c0d701b2012c29784fd01ba07740478763076e1e4c02983f904b23354205883d0a521fcc27d86870d161a341c78a1b0cc6141c44589b5136e1f32283c0dd01b21d8c06681c3069213442aa850705ae09743f4815b08aa1f6227ec0d901ae26ea0eec0d701b2077441689bb01b207743f680d7105a0fe412c87f51176335441e887903fe0e6c06d87a909fa22f41a481c3108a03743bd8053019a012c1e085290d161a342aa825d05ae056c442c8b108aa2222437c3c110dd20f612783ef081e22e421947f581b607743d484fd117a0d240e1884501b21fb406e877b01ae20b4066816705be270c06381f703f602b40588895110221ac00384cf10b1031e06382df02ce0b5411f80af0b0a0202063c167018d034e0b38349038607fc06980c7818e031411f841d0b0a1fd2069c1ff07360b7c0b3834903860b541ee80c30ae60d1405580d289fb21140ee80db0f5203643f680dd0ef6035c416805307ea0954066824f07de20f427e81bf0376216444a89b51176012c16f83c111ea10cc20985bd10f212a4454839b068e221247ac0db0f5203643f680d7105a0334242849d093622cc43c8395068623d2422c0d701b2178e297804a89fb07744e1883d09fa)) (q (ReplayFast.packedGroup 6 0x14c406b87c3042e036c3cb805308620fd412a80cd0ad61074679823f0a16070c242841309f902d600d80d901ae1f0c06e8767007e1ff401e87db0146012c05980590fda014c218845510de20242ed4081801209943fb403781b2006c3f6852301ae028c01b80808167035c06c80a30a46006c01b87ec8103036400d87ed03e614c402c80d70f86085c06d87970146014c21883f504aa033428786730cfa19fc300825d038606ec27e87df00960f04293855509520d0c4df841280b3036400d87ed01ae1f0c10b80db0f2e03743b380a300a610c41fa80cd07b60f5c16c82df05ae204c2ed87fd088610fc291833b00b2143c33f825d037e06d40e187d10fc613f4210845111cd016605180d701b200de270804a8037028c02c80b300361414040401b81ba035c0518059011a1dbc02980d90a6a14c42ed8847087e110441d803700362422059c0dd01ae028c02c808d0ede059c2ed805301b2057c3d984431076006c220852309f6077407f89548103035c0518059011a07c413980cd01b2093c1f7808107a20f541a18349068e20fc27e88370b9a012c12e852509b626cc24c840c8103035c0518059011a09cc029843101b202040da81c30376208427e881d009602c429183371366174433e86730c0202cc1dd8841097a154440c85da8167037406b80a300b202343b780cd0aaa0b7c29385db09521542058c3f5049e0fbc3c6849b08f21032040c0dd01ae028c02c808d0ede07c413980cd01b2146412e85d5047e16b4322867f101e20dc04080b105aa0e641ca881304ca20fa058c0a300b2023406b81f100a610c41e784650bb602c429181dd0a1d02c606e80d701460164046876f00a610c406c8441087e1ecc41d8019053d020606e80d701460164046876f03e2014c21880d905b20b7c40985db08861ecc00c813280b3028c06e80d7019a036406d882d0f521dec02c80b501a213f429983490162012c11180c71176020445884510e4d020606680a301ae20b406e877b01b61ea406884fd0a660d2405a805901b2014c0258223018e22ec1e0808108620b5c01f80b302be220422085230736155433e85108167146416a855301660152058c0db0f52034427e83490a6602d402c80dd0ef6035c41680a3019a036405888bb1376031a058c0d7105a028c06c89bb01a213f429980b50102016406e877b00a610c406680d901620974069867f110200644a98037087e148c1cd85108163036c3d480d109fa0d24299808100b203743bd80d7105a028c0298431019a03640af88810162110c29188af00960e6c28882d90782212a068c0b50102016406e877b01b61ea4051805308620fd412a80cd13860344486842d0816018c45d853910b2001c49840d18146270c05a808100b203743bd80db0f52035c41680530862033406c804b0a5e176445d8167018e09741ea83430cfe22cc2888499117d02d6040805901ba1dec06d87a901ae20b405180530862033406c823d038606ec27e889500960f0405a849b093a148c459839b0686019c28880d10cfa006400d85551102204c16f8443117502d606d87a9038613f40da84ef07ea2312040c0db0f520fd42428081036a070c27788c509f9020612783ef090a02d445f840d01b61ea41fa808100ce22cc191847f09fd020606e877b03ee22040af80590146033404083d907aa164c0de89c3047d020606e877b03ee220406d87a90146035c06c821b115202041cc839510260994459408181ba1dec06d87a903ee22042c9858f0b02020205ac0b509fa121c4598489112a036c3d481c3092e03743bd81f7110200640af848500b2028c029843104aa093c0d180e304ca04d4454880f0b6902d624280dd0ef607dc440815f016a22ec298805901b61ea405183f504aa033421689c30a72107c42c88a9037e203c11f4497890a03743bd81f71102057c05a88bb0032036c3d483f504aa03644578037092e13f429c888310b1125e06e877b05b207dc440801902be121412a824f091222540d180e3199507de24280dd0ef60fd412a824f0162148c069816302ce216445d853909fa1224677889481a702c429180dd0ef6035c4168053016a22ec22188af05b2006c069855300aa00f401f888481a703743bd80530162148c05a88bb088622bc00d80db0f52095412785911192139444a40b5873614c406e877b01b61ea406b882d0146014c21883f504aa033406c80d305be13f421689c308161354324864b0c8a10742d788590b7a22a4025834707821482058c05901ba1dec06d87a900a6110422288bb115e006c1cc80b10b2202d40fb8065112907de0298255049e1392058c0dd0ef60b7c0b38053086217a202cc0a301ae20b404580dd0ef6036c3d4805304aa093c1f78259046e08e40fd80b103ee02b40ff8881112a22fc22088bb00b2001c004849710b222a424280ef081a0474240829a80b303743bd82df01b61ea4029843107ea0164435841d06860d2432488b309fa11a42058992892f220444a80dd0ef6036c3d487170d26095412c800700122164454854701de167408e80e50536125c4dc45878a220b64425406382ce0b7c031450981b203743b387ed0146014c0af81670faa11042ed4313887e26c214ec2d9003614742b8829c80a3035c06c80a300a625bc3318069011e012c1da852f01ba1dac1c88793090a) (q (ReplayFast.packedGroup 6 0x70c1a48431010617a42c140b181b21f9c06e80d90ec6002413287e480a3037406c801b014601fc047876300d21fbc1db80370f260d24299805100a5020612a8259023501a606c801b014601fc04783b7006e1e4c1a4853300a610c406b80cd016202043e680690a4215542d6867d018e1f4c06287e7087e02cc05a87f2818f02c406c843104aa093c22087f30b9e33bc3ee40c581ba03643b1801d053d02ce058843101b2110c21f833b0a1e1fca034c01b014601fc04780d901ba1d8c01b8793038614cc02980d705b21f9c22187d302be012c11180690129020602980a30036023c05880dd01b21d8c1db80370f26070c1a4853301ae033404082d90fce10fc3f980b3016b137c02540b3811e036406e8763019a1e4c1db80b101020b643f3843f0fe6110c19d80070862143c33c8581010502c606c838f071a1fcc21f87e68103001c0b1805781020f742b98056812b037406c8763086203341eb82d90fce110c21f833b0fe6097433f850e80ff028c00d805301ba035c06c876b0f72012c03f806905b20b7c412882f088610fc3d984fb00320aec4aa407f8146006c06b80d9009601a41da87b9072200dc3c983490a66014c21880cd049e0fbc2aa867d0ba21fcc068840c80d3093c1f784db081a26c2031c00905ba016621583dc80a310c40668462806f006c051805308620fd412a80dd01ae033406c80db006e023c1c880930ed61e74418806300a216f421685391046102c02c882f068e14d426a86490b8e1552028c01b014600dc04780d7012620c41c8805308620364242805100961fcc1da89b103fe1444339860100d208d42944069890a00dc051801b0126023c06b883100a21fcc0ff839100a610c4288867b0c8a19cc30080d9009626c41da806301ba1dac1fa825500d208cc29384a9084e102c210805908d220ba034c485006e028c00d8093011e035c41880510fe607fc1c880530862144433f867d01b2012c2978063019a0974034821d09dd01a606b80db0f3a03743b583f504aa203c4118425084e12ec47340638036028c01b808f01ae024c41880db0f3a03743b5839100a610c406c880b000e018c242896f00a2012c3f989b103fe144433c85810ba620a424e881b00ca2612031c0a3003600dc04980db01ae023c41883f504aa104c2168407080612e425b807a80b30b7c16e882f083e208a01bc01b0146014c21883f504aa037406c809500d210b401b80590f261d8c031807f05be0b743f7841f0fc901fe06e80d90ec61f3400381630162015a031c0dd01b21d8c3e6800702c606fc06b87b904aa0fd4216840b0862033412780c308d61fbc29a84d500c6192432585850b6201fc08880e30322068c3ee40b181ba03643b187cd000e058c12a83f5085a102c2b6841d0b1a192423487ef083e1f941a3828480b309541fa801b00d210b420580590952028c02980d701b2026405880b308d61f12059c0d701b2028c00d809901ba1d74029843109aa1904300804b09da147a01bc0a30036025412a83f500d210b42058053086200dc2de80b501ba03643c987630fde02cc3f240b584aa0fd400d8069085a102c05180530862037406b80d901b602643ae878f0f8a1eec059c2df09aa0d1c00486428163006c05180d701b2171a04ac0d701b2222c04c87c680b3006c1fa825500d2104a01bc01b07ea095406c80370fe201a429c40378036028c1fa825501ae036404c87c70cc614e200dc0a307ea095406e80d900361fb43b3803702c6059c3e885db00b213f429c842108e2109a02cc01b006e028c06c87ed01ba1d9c0b385db00b208ec06d87970692020c00d80370a12148c06c80dd0ece057c3ea805301461fb40b385db08861fe41cb8239086215fc67980b30a1d020606287850105016606c80dd0ece058c3e880db0f2e095412c80090fee108c08d403781b2006c06d879701ba1d9c3f68255049e096401b8081046e07bc0f687d50fbe02c427e834900b2020c00380090fa21fdc077811d034611dc14d405981b2006c02c80d70f861fb4051804b012a031410b88150af9020606b80d90146006c01b80590f86012c2978095018a1fb410b80db0f2e0fd412a80cd0102031c27e80b504ee172c30085810a4e020c2548343082612643ff40c78692070c4434081812a036400d80d70f8603743b380370fda085c06d8797019a001c00487d10fee020427e85330386031a04ac0d90036035c3e180a30fda025436c869301a5016606c801b0fda028c06b87c3012a1b64349805901a7012c275854880b3036400d87ed01b61e5c06e876700b2001c3e880d303de07b43ea84cf0fbd034e06d80d900361e5c01b80dd0ece016400387d100121fdc04084fd038614cc3f680d70f86085c06680c784ee180406340d1890213fa063c0d900361fb406b87c3042e028c02583c10a51020606d80d900361e5c02983f50b7a25bc24d84990fbe18ec3ff405981b2037400d876700b2015c20e80db0f2e020437184fc810300dc06c801b0fda035c3e18217019a02d4063823f03da0202063c0d90146035c2f140b581b6036400d87970376020605887de806f016406c801b0fda028c06b87c3042e03743b38523006e0f3c1cb839310261ffc059804b016a020402b8569018e1804436408181b603643cb80dd01021d9a063c0b301b2006c3f6852303e6) (ReplayFast.packedGroup 6 0x2ec395872f00aa1b5a064c0d501c200f410f8151026a16fc12b86c50b2a09dc06481b3077a1c3c039872e83df07f40fd81bf8e7e1a7436b413581be038400381bf026a043c0fa81ef0b561c2438a85c302fa0b1e0d3870e81770f7c12680ba80ab0b5c0ac80df01c2010411081530b7e16a420e85b70d120154163852b00320c9c37d8137164d142e122816d02e6032c090c1e702410f86030813900b9027614a83e101c20f2c3a1872f180e12a425584b10e761c3c32f89510ff500060f481e703ae037c00080e10a1603041168bc108c2118c5e5809d08122f24286c327082d142e092802d82ea037c0708b210d2e0bcc02f802d05222efa284c8d30315141e23a830a8a0b11ac27fc44b088e08441d3840c89fb11d418e830889e70a4c185830d074a13be1a682dc873b0e741a683c307f513ae275826c89db1ebc15385f5052913ae13787af0615139658480111575137e130854689af09844d1413582c604d226ac96d04dd0a26158828889a3118422dc90b08b513160aa825e897b144c27b44bb820a20e225cc147089d12de16085fa893b1404095844e892f10146614489864e0bea23fc18f00e10cde217833688f30f8c1c140e798ba31a4073446981c2037c5e2446381c2037c5c441e1828a0784093444d8a26129a15ec14705790dae156836b0525110e64c859f01cd110626385f2887f2704438442b90e204fc0184429894e1284213c1d111850e6e070839a88430df414940e7820a039a20fc0131559105e07080df1779105618882fc87bb047c22d43db83ca04a21ecc5350a6610521ebc42f17090f5600a8ac487a3004c06f81930a190f3e09684d28777004c088439781c20e5a1d1c81101d10e6e00a854883d70df40f5439784360e56130884e843704142ce85a701cf039c10d8864872309844c7438f8bd6181c11c41eb83d613fa107c211081d00be01a8033041e00ba1c5c10d04bb047412e43898b3e218a1c3c1e9024d0dfe048807086ef055c12f4369967610bc5a0402f817600bc1d1829286930f2414a4347820a040c51e403181b2037401843438aea01ba19dc2090df10cde28184f08647068c0f481c519d90c56115803a854b17ac13c41bd854a06f2189c20501750b7e27a820708190b7614a897111a10b661d083f2855f156c249429f88aa113214ec1d508590a6e06f889d0b3e040c315821b10f50a264728292850b0c9c0b3427386d20a4a12ec59d01d108fe1ce83a5052508f61ab841084770b241528290847309ec160861e846f07a404b4235824a052c07d4233820618ac07d821b825621d210cc377114a18d414a42178cea06220ffc1e7031507de088889c83db07a407f41dd96aa10bc5a841c3969610bc5a441bd855e0fea0ddc6070d4506461b08297052504e609c818782aa04920b3c2630bbd04d606a837e8267089c3a3411d81be151a03fc40500fd01a61708068822309844ba40d385521d12063c483061903161448966816b050444940b388ee061a058c20f11e1028e1ab899281330eac45540978906062a04ac3af09ad021646684188107050407b407f88d610a2034c2e304d5018e1c483df070d0166188862c80af11f40d7818880a70e842064051840e13cc206404b854209ac01bc2e30521006e06b80d90146012c01b80a30036014404980d701b6036404c878f03860d2406e875d0a66014c21880cd09da0ed410c80570f920e3c0f9850f0cfa19fc2aa825d05b20b7c0af87bd0f8a110c3d9405780a2086400d83b509da00dc051809301ae036c06c80990f1e070c06e875d0a66014c0668057071a1ef421f84450f8a1ecc0b381ef0989015e02980a300360144049809900ae08641da84ed006e035c06d80d90f1e0d2429980cd0c31015e06c80dd01ae1d7416c82df0f7a10fc3e24051806e14cc00d80a300a610c406e80d7019a03643c98349038601442428057011e0e443b5804b076a01a400482dd00c601642aa823902be19f428887b308821fca034c01b01ae0364051805300ae023c02583b501ba1dac1c880370f260d242998431019a0a7400d80a300ae023c06b882301b2014c028804b076a02441c88485006e1e4c218882500d201fa02cc0d701ba1dac066882f116a0b7c02c407f81ae028c028801b00ae023c1c88485006e1e4c0e1834900fe0994414407f80ce021418a86210afd01a606b882510461b8406e876b06921a4c003854700fe198413286210a0d015e051801b0f26037406c876300ae00243f28069071a0e2c3f382650fd501a600d80a301ae03643dc869301ba1d8c3c98057012e1b4c2a38009000e014c028804b04460edc242803703860d242998431019a01a403f86670cd2155412e82d905be1f9c3f78443087e0cea03fc63703860d2429980cd09a2118c20b406981b203743b180a300361e4c02b80090fca001c3e681670fde108c040405781ae0364051805300a2012c00d87b9076e03743b18485006e1e4c0e183490a6610c4066806900fe1fbc02b823902be1f4c22184410fce161c3f9405781b203343c980dd0ec6035c3dc83b700fe1fbc111805705b2025418987e680ff059c16f805680d30364051805300360e3c1c687f30fce1114093405181b2006c051807f011e1e4c028838d07161fac05880530146006c03f808f01b203743b180690fde0b7c0b380370f26))))) (q (q (q (ReplayFast.packedGroup 6 0x22dc19881af00ae02ce043807a80ef037c0708bbe80c70b0434980df01c20b2420b8ca317820d9c1fd8483065a0c5c18440558166018a016c02d009e078c0ef8693024a131402a80bd0356007a016c055009e00641e283c700ee047c016845e817b013c00c83c50786015403b81e303be05f405e811f09061a4c06f80e108be05d412f81d10332130406040bd80320f0c02780bd00aa120c1e2807702fa0744260819901be0384060cbc717921c442648781178502f602781e303be1a4c0c3825e80ef078c0ef869300ee065c12f8137017a03ca03bc1e303be1a4c00f807701e2071c12f80bd82d605e422f407787c6047c09b80c080ab00641e283e3009e015403b8253017a047c060c141005102f602a809d8d26224a03bc04f00aa078c0ef869304be04dc449405581c2037c5e0801907860f1c1e283e3009e078c0ef869301be038420b805502fa01ec0e783e11642097c0aa869680ab038406f804f03d22f2c0f3846300320f0c1e383e300ae2f241938ca30dca037c0708b2107c200fc353404f80321a4c06f80e10252015405e815502ae027412f80c1035e2f24027833b012e2f0409382110a1a030a027c019025201dc02a80e101be02f40ab81550d26027412f80c1035e2f24475804f17820cec04b404f88c60cec02782c11946105a04ec12902ae015404e812681870f0c399873709c21c4a05ec12900aa037c070869317961774467822b038a00ec1c340bb8422265a02ac0bb030a08ac093813700a902ee3498197024e055c01d40b7838e03d2027c097119e013c059c383073e0a4203bc129045e00641e3869301be03843e58155024e015404e825f007608440a28097030a07fc4678cd108d22f0403b847717962f245e385030e660c9c5de409d8d26037c0708969035611dc23e8481090606145e38bc917962f040c785c103a22d84188889905fa140c2fe8bc50a7601fc3088bc280ab1a4c38f825f032e06ac0c2404f812e233c031402988c2117c2028cd4803f120c0c4401d83c604a200cc04f013a00640cd805480330274387804f0052007c00e869301c2006438a80b3042a02dc0cb825f045e029c3738743019e14bc05e86c5036a02ec0d340bd8a5e033c3878715042a038405e873b036e12b40d480bb8b8a170c2b18277017607cc0df40bd86be104c23e818c816f02740c28019809e007c00e869303c6047c12f819701e2074c362801d0d26078c12f804f003e047c0cb87090df6079c070813300b61aac05b86d70032019455c409d803a007c1158693009e1bf40d5825e80ab077c0c2404f81be0384590804f003e007434980550dce027438780bd04be030c0f388f30f961cbc1e687430e560874258812f0a56155c34640c38e1e037c070818d030a11f40e881231791030619d8184817b077c04e812703be092c027801f0d2600ec0c2409d809e007434981ab04be077c47480a5003e1f2c0d783cd01390156027801d0d26037c07080c1014e118c06180550356097c0ef8715011a1b5c1058213119e1cfc5e584e10e85015606080a708c6037c07089ab134e013c014801f003a1a4c387805503be07a408f825f0df606c409885c304ee07d40fe81fb0e121cfc36b8199075e103202ac70f01be03844d589a70d261c540c285dd011a2f2c36b81d90416097c0d88731034d013e00f80df01c209040f1822f04561c5405386e708c61d0c04686d70bba02f44838bca8053007c0ab80290d56058c378801f02be1bec08f80550192007434980df01c2097c0a18b21009e2b3a064c1cd0191015600f80290d56057c37d811f02c61bc407780550193071c0c2405580521aac0af86fb027a007c00e869306ed00a600e83ed0e7205840b286fb0de200a409f805a8053007406f80e100b6045c267802903a61c2436b86c500ca2d8200fc705003e05740ad873901921aaa00fc70501aa007434980df01c2007c35581210dce00f40a885bb05f2162c02a81df03c6097c0d881310e1e071c0e486f10d8a001c0874131836203840d341238e7612b43a140bd812a0ebc07f80bc80ab1c5438280d5003e1aac09086e7007a029c65e80df01c21d0c5908b111682048c0468055120d048638280d5003e1aac0908128825f03840d881ab058d048606a801d0d2603840f381df03c6097c06581b103560f34387872b034e01042e485a902a103561108742803f1c14070801f02a5032600e8cbd01be0384179805f109a33542028203024a1c9c09f8bc707ee2f2c23485030e7d007e65e82570c820074092801f00c102ee04681f103b5007e1f582cf05da0bcc38e873908ca10c421a820f0e7d00760ac824d02aa0074355817b02e605dc378801f0dce142c1e6845e803f048437d870501be0384067821f02a616e400f85b3002e2134097838703fa07ec39f8055812a1b5a00fc7390a6a1bec06f85b904ae16cc02a86d703f609dc09781310372070400f8431086e1c2439d871d0e7e126c25f40558df6037c05e83ad075e1cfc21d81fd026100760aa8705049a056407080bb0de205c40bc86fb02421ce402a86e7007a087c0a885bf083a0d1400b8019003a1b5c38e83ad017902ee0aa8705049a056406f80e101922c8409b86fb024201543738961017503260aa8705007a1b9c08c8054817707bc064405582aa1c14122822d01961d0c1d883cd0796) (ReplayFast.packedGroup 6 0x37406c8caf131a26f44d78103019205344b28015029e037406c8caf135e00c403c812b003e063c296817902c9053e04080dd01b232bc02489af137a040c12c8255022e031c46c803309b209940e081be829b26f446d898d07ea0f9c06b80db13c625340d280fd12ca169c07cc0150185032646d898d01ae036c0d780bd08fa01ec0c689e3064a07a44b289f300ff005403f40818092248a03fc363039d0126024808101ae036c03f81a500f60c9413c81610bd5020606b80db00fe06940d883f507ce2534489895f00f60c9413c85e118d2007c0c780dd01b203e4657803103b2257203fc1db00fe271424181b113a601241fa825501ba035c4af801502c206cc2f583251182236416089c10522099427e8781139e104c4e484c90b2d01fe06481db04c2035c06d807f064a01ec040896b018e0e040ab8c5d18b203f40a581010206257407a817d0251020603f80c90092076c1fa83f903f617ac460814d029e06e4040828b0246042c0e0414f881607ca0a6c2c30772036c06b80dd019a058c2d38c5901fa052c0a6814f008a010408481a90eaa02bc056833d0ee214bc16a41fd861e23620fdc015022107ce091898080ff0324124810304f217ac13088db01ba036403f895d195e256c4ba412389061e044c140c983b624a4064891281f3236c4ad81b2819301fc19280c7122e247c024801504c20324487810f0156169c26b8c590082052c0d440c9923e236c1f380dd01b20fbc6578031123a04ac25d852d1256125c1c2407f84f217ac0b0804991b6246c0ed88db132a120c06e80d701b2093c06d8049064a01ec46c81a512b201fc2d38c9d11820b044c8829111da09944d2852d115a0c744a0899d0192267c02685030f0501fe46d807f1311012602488db131209e42f58c9903b62654241807f8c9a139a024c8db131225640d8827903e617ac64c85e50ace1784634855903b626541fa8255034a007c676818f04162504026800f0202042c08180f91332261c02489490582104c341807f023e048a0f9c5eb1932178463488db1312037406c895b195e08cc4c341db8362236c1fa83e701ba035c06c80db05ea0ccc4a681a503b6262448d895913420c9c33782490bd6040c64c898718b232bc3b6895b09ad076e06d80d707ea0f9c0d882f5129a069413081fb03fa0c9c0ed89d3002a055c26b8c5d0582193462c81f30296117409141fd84f2179c2f5860303fe12040f4856e83f7036c06b83f507ce06c417a894d034a247c49983270cde179c2f58603193202fc62c8cbf127106c646d80d701b612a40d7847d00f6063419281e903f6179c30181fd123606c405f893883fb035c05e81fb0bd6236c12a824f04b2091c0fe872902c225aa0fec0d7017a036c0d7807b064a11f40c681e903f6179c30181fd0bc231a462f85eb00ae063c13088db03fe082c4ad81568417236c06e80d9195e00c44c381d9825607620ffc0bf02c225da0fec8db1312271405f89d683f7035c0d780db0cb601ea0fbc26103de03ea0fac97d0156251a0f9c9e714220c9c50141f18a9e026a0f7c10f0b4d076e4b9832712c9076608180e4839f098c0e741d398be04c20e7c1b505fd07260b0860682a3026c2c481508383037406b8775007e20320dfc0dd01b61df43d5800710bd06ce13081b2837b0aa413541b992d624a44e283f507ce095406e80d701b20fe412c8a03129e0a2c08d810b0eea2034026803f1296217c29682cc836f004c06141b5800a181a0d9c005054906c64998331125106a606e80d701b21d84022875c834f04040778216830f132442e417b87ea095406e80d907f2096406d811b0516248c3b28795000e1f3a0bcc26113b905ce087859c8003000444640c38002030a0b8c001050905ae00081f682cf00044c74165800231920b1c00107290586000839082bf000426f4059800201620aec0010461056e000854882b300040b34157800214fa0a9c0010a7905460008542828b00042a241438002227209fc00118d504d60008d02826700041ff41318002329a002c001000904be000885282470fe412c8028824300042a6410f8002151a078c47d031103860b8811a81bf11dc33640d58506106446b827881930fdc34c80c9081d03461a983590611033e106840c80570bb401583ad057d032e23b819f0a11032618d85068187098c2a340c1862215ec63740b7838a0e1c18a8cbc803b055c2624001803a00041b081e901a100b65ef836317a9007605b801d00020d8434980df01c2118c5e58363177e00b45e040b783ce00041b080a5003a037c070812701620a4c5df409d83ce02dc0c2401d813a00740cb80f5038e030408f8184818300740cb80f5038e04540c4840109a10076349809d026e04f412f8157003901de18c804e80c72ffc60483631729013e241830a805b120c2794019847e13ba000c019009e079c0f4802d0002018c03b87d704dd01de02786930032079c0f4802d00021164031c39f051a0e12000c04f03c6077c349806304be00640f381e9005a01540008197016e007a031c001026e061a000c019009e079c0f4802d00c6015424181e30196037c0708b2103be1a4c000815504be06ac0c481cd039e01ec530832d177e0a443d781bd159e016c34740018002117a031c0df01c20064027802d03ce118c0f48bcb00ee018c2468bc8817b)) (q (ReplayFast.packedGroup 6 0x18c411840e381b60a8415380e501c60a5205bc01d0251006e00d80b7046d06660cc819d01850a061548cd7037909fe23d830c845708ac24e82779122134a12fc28310a208c212cc1e70319095e081810d16e106e652781b9148d08f624c823c84ab13d434c424f81ae09aa126c1930c2204141c4865484970a84064424988e61132123c2630269091623984bc84830db40fb4235863a141a118c261026508ae1888193113105460098150806700cc4658034844f0ba415f422588021292110c3c30709087e26488d48077065c01d4219802609840a841a9890206a210bc51b0c1a0caa10ac26302ad07161e480d881db089407b80f5038e03b20dac1b505f506b6217813f0ce20cda0d4c1e9031b062c0d4818c80d30f4c40383c5056206f4034826f06aa334c06441a9838a04a40d4812682ef06b40f18184801f003c07d405b82ee016a107c5a30d0d082e2178a908403124c0ffc53b026907ee1988c2c801f010400741f989b209ba0fbc0c70032013a0b6c16d05e1017e0b6805e817702ec1fb41f580262af20f9c34f0191002600480de83df080411380c2819b22b44bc80cd0379076e18b80c883b30a44066829283a70aac06d41c184c2074c33741bf96c2042c5b341b9820a29220d8c2bb04dd06a6115803a834f3204439830f096d060e143826a82ff11d40bec31d019505ee13582b501b105e61a68332819705e418440098012032a0bcc00909d50076004801c8033002400c414f80120b7205bc009016d0536004839c825f002427641238012086208dc009131502d600480b4822f0024391410980121eba083c00909a903b600488e081cb002447e40e3801223da06ec0091125036e00484588077002401d40d98012188a06bc0090be903360048680819300241fd40c38012097a056c261000a0e3a048c4830f01022e0288448810310bc099407985fa2304187863280cb050407940318186086a00dc1e919d9002600488db07ce035c1f780db003606bc05e847d00f606344948923064a246c0f4838312720d8c0328c8a803701e400d803103d217740d28cbd0102052c4b1408183d2233c1c384cf0256063c00d8009049e0fbc24b892b01da24744a481410866321a03cc2610012248a018c00901ae036c018807b034a24e4489808100f2245a040c00901ae244c491893311b6246c06e80c712520d8c6518327108200fc3c340798012236c48d801500360f9c1f78361070a043c2d38c59029604a40eb893502a2243a018c00911b60fd41f380dd01b20c9403c89230666244c48d801f19da00540c781d7122e02044878caf0062247409581648103244c00a8151025e0d84032c2c1052a249a024cc6910c500f6009810e8037247c004c04911b60f9c06e80d701b20fbc06d801b13120024005800d0ea61d54047808d11ba1d643ab808b12850026024825904aa00f408b808111b6006c4c489a901ba25ec46e894301220024032869b01920972048c0490102236c4c483e701ba035c06c83ef01b61e64047808d0f4a1e8c045c1e90a5a0e1201ec8db00362624024827d01ba0364657894312f6237400989bd04c2054c2ae857504d609b414b830f00460024036401b91b600f4045801b0202040c4c3804904fa0fd41f780f503f209b2045c04911b6120c4c6828309cd006e01e804911b60fd41f380d701b6263414189990036022c496894c8117236c4ca81a5035e03f44d085a7064e31ec045401b87ea0f9c06b80db06c2053400d408b91b60bfc4ca408181ba036406d875f00121e4201ec04911b60f9c06e80d701b20fbc06d8081007a002c084800d0216041c3a98755011e02343ac875703d20e0c3ad83c10446022c4d78caf03e9022e2978049019a0a0413f8123015e02b416a403d809209f446d825501ba035c06c825901b6022c08b811b195e038c004803d03ea256c0bc80ab03ee024449e814b04d6175c26c814e807b0124071800904b20954045811701ba0364657827d11b603944ad803c82f324fc0268956807b036c06c80d70f1e1ad40fb8153007a15d44ab861b00d90396071825904aa022c08b80dd01b232bc4a3804d12c9038e12c82550116045c06e80d9195e012413e80e50d2a038c4a3801302a61574011829704d5038e12c82550116045c08d88db07ce0fbc071825504b2022c0bc811681cb096412a808b022e037406c8caf023607d407281798122096412a811b029f006c1fa83e701ae036c0a6c92d129a060c3c040e591b60f9c1f780e38122125c1c1409181ba036465788db12b609840f78483034e08d2045c08101ba022c34d80c9021e169c1f383ef11b6037406b876901b21d7c046877303d2023c3bb838301b6012413e80fd034a1bcc03d408b8092037406b80d901b600243c887990116024465781f5011607dc01e893d0156255a048c9af122207da040c04904aa036412c80db01c6040c08b808107020324004879101221e92064c38101ba03643af80910eed0206024810304b20954071811701ba0324004869b0101032606d86b90103043c1fa83e701ae036c2ce85a701fa03ec0d2814b024a04ac072818f00ae007c4a64049829e020402488db07ea0f9c06b80db128e26344de897d015603240bd894d029a040408189af02f205fc07a417b8092236c4c680ab090605e6024878102f5053e040804911b6) (q (ReplayFast.packedGroup 6 0xc612800304c2002c11a8c2b00560064043805b020e30a461785030906013c3bc826507e602543a0872d059e0bac1d980e30e9100ae063800b800609845a1802b073e0dec617817f1856002c04f82b3056a0bb461482d915de140c358804d14f5002e001826102fe0e7c00c8109012a0bb4005402b811e023404780c7011e194402080c5078e0dbc0018261185e13641cf8c2b17462d0c4ef89db04c62dec02282bb18520b64281871b0e6a1cb437482d3007e085c35880af00561b6a022c00304c22dec5d18b4315de02e40ce80ab0daa00fc022869500be1b3a062c0c504d901060018261056a2bbc17682e107c60fac5d18b4316f602e405586d50d2a00fc020819d0f961b3a047c00304c20064047809507d60ad4176812f0017002c53d408f84ca023a083c00305c20a12062c3a503b500962008225004a1282005c261010e30bc02d8c2918560fcc28186b10e36002c37b409f818e23641b881da8133120c0c6408d84ca2362035c26304c20ee41944055862e0ab2013c099081e083407b4025841a103a001c025018a000c15082510529000e15482ab04c609846188af1029a098c13081070552000c1be86ff186e30c4062829707fa2df401381e701d630d40c684771866140c21e87350ea21b6c31e84ab0ab6123c0358490804f027c186400384c609845d2810706c20aa461882a70556009414b83fd02f6136c02a86ff078e000c21e87010dd218f41f286710db60234278400384c609845d28af100062df405c80ab004e1b742b084e103e105ee1308263035230da083c0250529011e18e84750609009616580c505c20a3415582a900fa041c131826118620cd414b890504c6098453e8af105822d1402e804d004a1ab435486b30d5e0edc11184ab1976083c19440258006098c130804d008e15942ae8025029b04ac09680dd179d041e18b830681c7098437b872d0e360b142fb84b481af077c00e40c585420a9c04a80d702120a5204ac26d074a0d34064826304c20254155832f1849025613683a5038a053400c8295057d016e071805a811f0424027406788ea10a41d5863e80b7041c130808f15de2d0c00c8c29010e30bc06280cf14f6016c02680670d62140c6158475094e1284213842504d9019e35280870032098404a869516f601ac033869f0d2207343c5410784c2023c5778b43003230a40438c2f019e0c7418c8c2b07e6140c53d805b009a1ac2062c331019d023e0678331011e033c043801904c230bc6148c2d184e041c1a7828b07d60ad431f835118560fcc0624107819e05fc1308c27185a00646148087185e0d440838c2a818b140c264874a811f033c0e8808f065e05ea047c0c5050e023a0e8c3190571041e28184c90e960fcc1d383ab04d1021e00d808704c2098c1398c24810f0064043810709021992083c26104c630941be808703a2041a0cec26117462dec57780b901561b32043c01b010d04be31f82270ca1036631f812f0ca1021e0678cdb11f610240438332819f098c1308c24810f0f0c1a4407d854e092a036cabd15a62bec5708aff049a2bf200cc26104c600640718c24803300640364073888e1144201401991f60aa400c82ad051e0f2403b80c880330aa401b8301003100de01b826680db01b403e82b300e609bc043801e80fb23ec03e8319011d01f6137806d05ba013a036c26116f60cbc036807d056618fa03ec31d11f6033a036c32f11f601b403e80cf81920adc137407d856609ba036c261065e01b447d83190602032416782b314f601f40fd83310306098461589db13be23ec2188c270992104439e8721071a0a642b8851d076a1d3a036c26116f623ec03682b70566023e19780c880db09bc35f80cf098e09844ed89df06320cdc168843104c60c94187831906020c0c363838d07660a642f785710abe14741b28089011e01b435a857701720d2c049c27d1141023e044808f01261adc11486bc819f09844ed89df0d92067461580cf01b21afc18086c7063210c41958337849e1b02195c38d04c20ecc16882990ae2147426581fa81b31b240ce80cf0566099419780d8819f098461586c3090e122c36586bb04de0eac15d80cf15de17e43d386b501562e8a0cec31d04de23ec159819d04690c6e1bc81f6862b056430e81c0861b02c409342c38022073a156c36d05850a8e15682a301910b3621782cc86170054554425186da0d9c0ed88d883fb09dc128861683df0c940fe40d5821a03520aac15503dd0bee193823118f602fa0dac327062206d217cc327071d0bce0d2885701d10b7e2ce85a7046505ce0b9862a85bb0d4c0ce41ef839a07ba138c211088a266a10bc3b904e20ce410b42db84fa223a16bc2cb01910b5643185ed0c5d09ce1538272859b098c0ad42c786220562161c36701910a9625184a706ae1fea042c2830216152c042428587920b3213dc0c9056611b42234277821a03a2059c0b3003d095e23d8ca483cb079407b4255862209da124c20704a908de1d082de82d709840b5421d84c2189c30884c90f3e1c64259841905b60e4c10e833f04f604d41df84dd0c310796137849f089d02ce46c822d016506d613181b483a307440a68869054209aa0e8c30119b106fe1b98294837306e412b81be827709241c384730a2612840e882090276030c0f284f8833b0e7c1e180c881cb) (ReplayFast.packedGroup 6 0x185c64e8080833f0a0c0d9419d802204fa0c5c42f188d061e041859d0be1060e009800a82fb075c04c40e1885e02f2053c0f501c203da050c1e7014e1bf4050417b8aba031a085c0110215014e1548052806f0a8401b40278756009a0b9c311045504d6193813482db020c16f40d5899203520b4c01d07b6030a01ac16d006903060c980c082cf005420f410b809a0a0c08581658d42031a0aec44b04fa19da0adc0110009055e118815398f6327419382388293074c0a4415186fe105203cc2a912f222b41b082c100f1053e4bc88ad06c20b04646414d82c20be20a4c481198607a41c38cbd128a09c427c412f8912187433741218026005455840d9825e0bf2023c0d9008d03f609080fc828b0054041414388122e7a09fc083043504d63cd8230826713240868418826304ac051412f8c060312090c0830b4d047609680ec81cf02a407380b28007000c0b9410f80060972084c0030715041e00181508203000c0d640818006020201ec00300790006001800081e3000c1cd40ef8006059a076c00302c903a600183d081cb000c0ae40e38006047206fc00312e9033e0018156818f000c0a940c58006051205ec003028502e6001813e8167000c09a40af800604ca054c0030261001600180048147000c0904097864e073a033c31d09fa08d4033822080a30aec0e8814701fe0144227408d80060a6a041c003021d0196192827d01c900fe082803e801f0c9c18a400d801a003c0468bad085e228c5d9401f831e015a007c003003e2d7c0068b9514ae003c0468bad00ca2ecc123813f007e14ec30181a50812020c5d783110a0618bc2478325098e32aa032c8a30019003e08080a3176601940018bad001e03cc09580f5031e02a45d781ff012d02a64a4800e814700345ca810b0c122eaa04bc00302ba140c14b86250929023605a800e80cb003c0808064810711c4006400f9716295c5ca8103001a11f402b818f17460d045d582770506166462f854118ba23040078b1480e303a42cc859b18d2317c2a586590ab60872006cbb100e2295c004800d175d010e193828311de185a006c00d17462d7c00f8327172a0c444d681b50bf617fc62e804301f500365d1801f064e040407a8b5f031e0c444d686050bfa00341a14071972a295c5d8801f1716040c5af806f175e007c23b895117562e8c19382830c1e017a037c3110326218c16a83a30b3612bc157403f800621fa00fc48d003e2ea40638071176200fc5d58083175e2e545d18a57050601bc0c340838906067c06f8097054a020c124407197162e5452b810300de03f42d08c69003e2ea446c831d00e101be00f8ba9034a02ca02fc0d5088207f200fc01f007e2eac5ca8325175201bc02f4071975e218c5af406f9752120c0378b8b00122ebc31386570a76032c035830f0c2501be5d4848304b6169432e862702fa2eba00fcba9003e017e1988bb0803f00fc5d58ba9172a069402f80df175e120c5d1801f01960c3c0c786110c9e021452b405f80be2ec4204805f195a2ec2021c0431629017e192803f17562e8c5c5805f175e132406a8a5680bf05fc5d4403f880a00fa022c003040100fe6788ba880570c440b84019878607ca005c15b0007000c135805f04c2002c614806f015e00fc5bd831d0632000c0158019089e1034109849f040e078436880ff174602ac577401980be0984001800b185200ac0208bcd015e00fc18c831d09fe0bbc00c806f0256215403880448057017c130800b185202d402f8261015e002c61480190efe2e8c038886700de00fc18e8c2b005630b40018bcd10aa04ac225844f0836145c11e8c2706461c2a038c05f04c2002c614806f015e00fc18e8c2b16f60c3c001859d0b3615e42ad8c6f092a2bbc28084b8801701bc130805f001630bc00d80ae80df098402f80af007e0c746158b7b031e064c5e6806b8906007c076818a801702bc01f831908620c7426d83f30016098402f8c2b0a061c1c5bd830f0006125438686530caa15e42cf806f00e202a40358bcd04d629ec046870101de05a437b800705e21ac2046c00300be098401f830f015e0c746158503092a19542cf8b7b0ca615e403880a900d62f34135864f0a960c6421884db07e61c940958615011a03cc2118c2680d7098402f80af007e0c746158b7b000621541e7812b00722bba015c02b066202ba015c0af08f60c2418b827f00560c6406483c7017900ae057847b061200ac001818280570c3c1f882cf000602bc31f805f04c2309c01582e314f602e4051826100be000c0578b7b0c7e30ac25489df13b6002c5f9810b10fa1bac37a86ef0dda169c2d084cd077201ac2bc8c690c1a218c28d8bcd073211fc07a40b987e202bc14e81af04ad028e21680a3039603c2057c05f019d027e147809585920b5a047c2e511590236001872508721d22029cc7312f2014c225403386320234047805500660b9c148408f862e0c640a780c6811b0de4063824f11c5021e10481a304a60522029c21100a501de1488293078a0b2408d400b8016017e015800303b1016e1b38076809f0a4414982c90559011604f8ba2808305040f2403f800609ba005c00b0057000c135400b8016098413180911849002e005814b05160b8c177845e8017098c1308c25062e002c1a788d88017098c1308c25062e099c001c26304c2)))) (q (q (ReplayFast.packedGroup 6 0x10bc17d4181981610bc607417583261d344d64029824a117c0ba802881c70044071415b95c6056c59b417b82f62c440088ac082f7004c18541799586000458940ff825a045206bc0ff01ae2132087c24718d200fa07ec0fd10b6043a0b4c781151104de3c0847700a500fe08282f3007d04a60c981ca8237063c094409588e6037409e813701b60a9c1508169034219ac0ea84a5063e046c04a81be804b046c012412182422b1a0a8c31102a105de00081c282530c3c0e54115802605ec63f411382be020a053c0b5014d02862178ab6813b10ac01dc6fd014221dc08c8137045e030c01d809c81eb1b7c0bc826c814f029c05bc1150f0202dc07a80f7022604f40bb80c2816f066c0c080b6814f04a407a80f7014e11bc0e38189030a10041ee4129832e066c00e8129032e066c00e81e311be030a0f9c42f001d076e1358cd904dd07461b1800c822b065c08a80f480ab120c06581f7009601520e5c503085e119c059408f85520a0402981bd04de0a2c04784fe83170adc190826e80530a4401482eb08bd059e2178c4082bf059c006415d8316310a077c0ef03b5049e0e88a38819f313c2178c4a817f30a42178c2e810b04640f3814b024e04ac323408182ba09aa02ccaf501462a0a028c47500a100ae0158059019e2c9a02cc1a9010a00ac59280591656014c00c405980562c940408b2d160e2cc4217805902ae0d8c59780eb161d0206591802b810a00ac0408149179902060158bcd005600640e98ad100222f4c041808100a62f42056c297026100ae015808592a20062015c02b092e006201cc2bb01fe051c1378039089e0ea4102840c8057021401540878022057a042c92d003100ae067802b17822f1c5e48bbf03a602fc0da8b608057033c015801903a6014c0428be517e22b6c5f5801105990216067802b0032074c0298085010e055c056842f16d6072c56e40ad96d2072c56b4087815a2b62042cbe717c62b542178081017a00f464c8b8d03ce046443b814b010e31640d281848057033c04281ff17aa2f6c5ee802b16c902165ea801917b62f745b281f30109014e2358052819f024400c408b88d603fc0a382bd0115031607c80ae80cf033c62f8067018907fe5ef842f17b107f6217825e83f7001409741f9945a10bc51741f385761414137412f8bd604ba0f8ca43085e28fa0f4c20b15290796553842f153d0476008811c82670a0c0994123824600ca0edcb1700262aba0a8c57918f605420ecc10d02c907460008a2682cb00440b24187802204b40c34165809a05920ddc2970145067e15484208323004400a8ac281df00441ea40c986c205ca04dc0ef0375024e200825880b70054055804d0136064401140478486024a01bc1d10576051c07f8313007100ce019831d08ea011c02d826d006e100c1b680c906b60092049c2530356024a0ccc00505f102b619380110159057e0af8080832b11dc12c4035857622840a3803510990406080819501c9056e008815e8217004c0cf40bf9642004456740938332245203ccc5f00cf180c03c4033855218fa00cc01900662f340a48bd3085e03345e840338066019c0d48bde80cf00cc00c806717aa10bc5ec848d17ba2d94193810b001a02fc2ff860318be06b4337809315a5042e12c81e708ee03fc5ed8b25010b072c5694067977e006c241825917ae2f7c2178bd9080612345ee8067010a2b4c15d884d0196114c27f4085801a004c067808514c500ce00c803302162f040a48bcb085e2f144bc88ad091a0d841608c8d1791042e24181a9179610bc5e282a9080618fc0e640338066006206fc15b01fd00ce0a4803301be2f9c0858477029211c45f881d3064e2b7412c838f07762e4a097c607025d042e0a48b6b02922fbc5f3810b03a62b72085c149021612345f8410b829206d40088b3081bf00cc0858477085e052423881d304b2037c5c88be317d62b5c1b18013012d073e0d28ce6839700440da410b806605240858053115a037c22a8118821710bc5f18be916d210bc188810b0d46180c0d681d315ad06b600980c482172e44075810b165500ce0e78033085e0c7427e8235035a016c0e5404f8546013a0e7c1cf00670c6c0a48b93013207dc0eb836100662b7410c8b6a839f120c0a4842f035a100c0e6c2a90522114402941ad86362e4404c81f703ae0d840198ad704322da2019c2ab10e600cc0fc40df855225e40698383047e09ba00cc019179a02bc0e98ad100022c8a00cc01901bd069e12c800c81bf037c2468bdc81bf2efc5eb81ad14c5006606f8019091a055c5e440df81be0062085c10b17d5056e40382b1109a0f4c0a38237053d037e06f8157091a2cba085c327034e0e3c0a7815b15ad037e05780bd02a6000406f81d3157e03ac56d40df802a037a00cc01917c22f0c0858b28838b075c1b0810682170c6c0788b8e803300645e080af14c2327418d8b89050623041608873007a2b3a00cc019164e28cc24181ad19822cba00cc01914ca074c0858ad480330524241809903ee075c1b08019090a08dc0e681ad091a07120e6ca6b0202073453341c582922fc408080cd17d500660fb83670132077c2418149091a07140e7831d09fa10a401b80190d320aa413341cf835a29a20e6c2a900e622b20e5c2a9006e006413341c582fe2fb20d9c03d046106b604280a88347) (ReplayFast.packedGroup 6 0x29c002842f005606a400c8a3f15022a5c10d844305f2058c0f280eb14b9006600b80a705ea001c002802b035201a4393801903c20dac43b81e7023203ac206812b0296138c4308a9914fe28f4515832705850066053801700d200ac00c8a3d143e28c40db821a8033029c00b8069003200ac0188a21033a296a018c01500cd0066053802b146e29fc0c88030802f06a409b8017000a10bc52840178352005c09b81f0802f005c17a80070e4e24b4002842f0352014c5408a9d036a2a7a00bc1a9002204dc0d481d303f100160d480a7150a24ec49b802b002e001454a892500662a9c552819301222a6c00c805b849a07bc03840058352029c5428a4303a628bc0218004802f06a45294005802e0bd40d4802b14862a840fc8a85152a004408e8005031e0be402b8aa6808f0f5c5c1402992f20aa4064402788b600a2012cc19025a2ba200cc10502062a6a003c0a70032001c013805b004a10242028401035209640068c45188e0c9c03f8b4e800f009c003805b004a10242008259027e110c097800d002a2d4a013c02703a6016c00380250812100410d815304b2011c01e80011639011e55a81631595009e202840900b600940e98401004e2c1412c81210331009e02d8027080a10240128401008e09645ac8bb9008605840708c52808f016c012819900260044202840104b22c62013c4050812016c01281a9080231540cb8259177500960038025080a2dfc0538b6316f6074c272813e804b1004202805b000e009402e804700be2d0c0138aee808f101402f8409185a1004613806f035230ac023810f01ae02fa02fc105033501760538bcc804b029c0158007014e05240e984050802009402e8b4714fe2bcc61c8103055207340b280770c65017610d813f00ba2aac12c819080bb00f412c8178804f004407e4025800e029c0e98149080a00945128af7085e0232012c025168e29fc008816c804b10c4221821b02ee02f2003c405004a001c01381d300ba2fdc5fc8adf14da061c599405d80ba009c0e98007080a016c204840100be06640bd8157085e01cc0f58b4080e700440f58aec80bf305459f8aeb030e29da02ec02703a6009402d840918362b9c0cc804b80222cea013c40900b62fcc2008c07166a069c00a81fa800f001c0154025800e00ac204805b00ba009c02f80250096301a02fcb6d03a6067c55c8b5d0026019a012c05b004a0174202805f00ea010c59c8073167901d66008c0500e70c440ba405f804a0174013805b0802017c1b080730576076c28a84f680e72b84574819f135a2b040e48aa880bf017c5708ae9055205ca02fc1d3057605cc602402580ba009c02d8409080a100409d83210a260c7c13d824506e6009202ec02703da2b7c5f98007177a10145fb81bd14da09f40ec8b32804f009c5f982a908020a4414980d308ae01cc1d08074804f016c2048027029e012e0e98aeb167e010e0088066804f001c02d8409080a10045df8025980e30041938a6f01aa185c60285e70c52017a003c05b081203bc04a8007180e30240f980b51805001e04a80ef00b6102420281d3013e03cc02580db019a03d403e82a7004e24140128007008601741938aeb1846021c59f405d81ee017453b81a3184503de6098b71182e10bc163405d80ba29d40d18c2080bb132446a88f90506140c53c404394e6306c6088c1905060c9c10f4007813e0334202809501e6012c06d82a700fa2414012805b0812074c077827d000e0d8414a82c100860c9c13a80f70bce317c32e80a900ba304460c8c1d09d212ca02ec42f1682004410a4043982a29dc60d81fd1845001e04a809f01e6012c06680db054e01f44828025052e10240038c1b183e04046114007812a016c204809f01e6012c06680db054e01f4482802501de0d7420280f503a60c9c07b8135021629cc6088c19008613243d6805d000e1e22085c0db052e10bc53c80dd02622d0207bcae514462bb40d18ae6813f025420280f7055206f4140808f0316027c23c828a81ef074c04a80ef00b6102420280f7028629545cc8b9b17420c9c0d140f78216047c53c8c23182e03dc576411f831210bc0c18aea821729cc60d8c1115ce03de193810a81e70b2c1ba82948147047c079815501ed0256077805b0812101404a8c07180229bc19386170bce180c244830f04da09bc174828b07d22db419386170bce180c244830f04de09b417489ad180a04ec21f82be812b03bc02d8409080a074c0518ae515d6288c19386170bce180c20481d315d60c9c200848905fe0c3c1b0826f054e0aa404a8664814703bc02d84090802036c0518b3f03d607ec0098b1081470a5c06e81eb0256028c52a8167149103be5f981d315be29b406e80db025606ec599405b80b603bc5e0818d016a302c5fa842b0802056c057842f17fe07ac607418d80b62e5c02d80ef17822dbc2158ae317fe059e06e80db0256045614b811481df016c5ff805b03a62b8c2008b6f019a302c06d812d052e096408a8b9680b7016c040c0a70055016e02d808103a6100409f825901dd016e20084050102074c5c38b0304b22ed45ab80ef035a031c2a7855d031a2a3c0eb805a8103029c5ea8405187a100412c80e70102086c006803d15f102060d48167020a110c31c8c3f0576051c040419b820629fa00cc4050031065e0a68b5a8313)) (q (ReplayFast.packedGroup 6 0xfe00981d300222bb201dc0a7179d008e024802280732e0461d80ff15ed000600080e6806700040784025800202e200dc01300362f1c2158ae916ea059c01d8b9c80372fec000801b181a002c0ab8c1f01d603145ce401b80720c6c5ce803315d2009400d8b74807302640ef81e303ee0c6c241823b02720ab4061822d01a2017a01bc00102ad00ce06f8ae9063607dc04c8b75038a2e7200dc01b06c20454149401b82fa041a009c01317fe120c12c801317fe100c019801b006e300a019c00117e62b8404981b30019004e0008013177e02bc21580330105004e5b68bf3007e3004020803900262b82020c001007e30045f98b6d180a0c440c98171180e101c23e804502b2131c19281af098500fe0008b6d007e30140c980bd0b3e09dc537403f97e600e45708a6f021a0a0c0b2800a80732544600800117e600fc5ff8a6f0506070401c403f80360c740d88c02807311c46034035800202f2009c013180a0c4401a4013800a11dc00981a6806b00040b8892d180d004600580110009006e00d8c090072002401a8c0480732efc0008bf30072301427e80650ca100e65b681930036302424181cb061e032a01ac48300d6046c065403395c20044005402d800205aa00fc14b0002225a007c0010151002e59a8001166600b400a800f167e06a45a080a918be033459d800b003e072a005c1a91682002c59b830f04da09bc13e829704f20bdc0804031862204a2016c00f08e22cfa007c00100162cdc0078b32804f31a4011c0010165008623b80070805007600080ae8033000404640178122000400b800b014e00ac241817f002a02cc6348863007e2c2a00bc00b014e0d1c0154015814e00040158b3d011a2902005c0151676120c005802b03522d040bf80cb00d6046c59e4015966a06a4019808e8017120c00a800b167900560918b34801700045998925167e02cc29b8a350f0204cc59c40058016000600280a70002007415d8017002a00ac0af8018800b000400e82bb052e005c5708b6d000a005c00a800c800b004c00280ab018e1574011804d1669007613781a900420c3c00e8021002e009c5df81a9002a00341878001063a249401b8b6d0a0a3014074806c803b005c00a8bff00c6007406c4027835201040004021835200840038001063a13fc18b802100021014236828b04d5008600280a700420004201802b00a20b7c00b8015022500862018481014e005c00a800d061e1c9c010802700322f52013c0a701b200640164021814e000401c8013002e00540008b0115f207d45698afd03a205ca00ec017002a000401a815e803305b40024015802a005e0668000802b005c02380150055005e00a802b10ee04ac00081e1028e04640f3801d03562cd40c2818f01da004457040158002050443b400381ba04f466d80db097e0a840b78027022e028c27d40018352000c0008015008600c418d887703ce06540758181013a04ac05d802b002e013c12a801909c6308a00bc001184210bc60c40158002000c002802100620da42178017178a058400a81810246249460c8c1b0c7204cc2418781182100560028003004210bc0008017178a0da400a8031029a306c02b892d031e04246084017800a00040018021085e0da406d80dd015a005a010c0890002000c0028c1d16820054027802f15da031c029804d01561574015812d0041014e0008003000a2d040e980db01ba02b45764001814e000c0a480010112014c00a8013005e0284559402f847604e41558061005d014e002816d010100060408047000a000c04082df00a610bc58d800103a62b22029c0a702922c7c00081d31599011e0428004802f074c57340038352005c00280a703fe040c16f8003029603ec0ee85a118d218ac0958877028a0032001c017000a029c0ff8125025604640068003002a077200bcc09085e300a002c1a9000a005c2178a8c8033134c2f689ac802f005c00281a9189a029c015804700a630fc00c887703ce065405d812b09c609546244019802e00140298c3f0352011c0ee8019189a00340e880150136025c18880cf08e23122029c005002e300c053802b035207742418259001a005409f878102b900660d48005017e005e0028019001a21dc0a38119029621dc0958017014e00ac0028a39144e049c00885a701da31640c781ce8033014c003840308ee005c053800514720054015813f00322a240458a2680a7005c0028483014e00ac51c8a7b072e05a200cc1a9000a2a342418477150e2a2c1b180c11495005e5378005800a005c00c404f96e610bc5bc4043974210bc5cd401780d2005c0028a71009e00145118a6d008628d2027c005003100c65fe842f17f100660d48a73085e29e200bc1f706c202640eb831b000a295451181071491001600b80a7005606a4018821b000a07a451d8069000228a2002c0a7005600c408284430c720f64002842f035200644978a81124a00cc52881e5153a064c02d4019814e09040158031043632740278019115a0b6c154831704cd0066053803100d200ac00c821a8063005c002842f006208ec09c806100a601740488a9080bf0cb40d5807a80bb0af4144405380d22a5a018c017014e00ac0188a8f147a28ac241809903ee0c6c00881d706c203f452d8107037100c600b81a9012204dc0f44019944a000451b4017802e) (q (ReplayFast.packedGroup 4 0x64c000801d006a00240958877001a00cc08881511699000600b8005001e029c01581a9003228ec52180070062000200cc0a7005600140078017000600cc004812b10ee00bc52c80070035003e00b8a8b152600dc2468aa28017029c005802a800f009403c800e800b029c015800716f6001c0e984e50009001e0038003003229ea003c00701b5005600b8020800f06a414b82a90556001c00a8039174d0056154801f000e0aac0c88004800f0aac14b800703ce065443b812b016202941b0825500b20052003c017000600ec003810314f9001e00b803b16fa001c01187271865005e053802b002e02640eb81f706c2120c12c80030f0200bc01a800b088628ac527810714b5005e0018483002e00cc0d3401b800600d42cf8c990466006c510401f803a2d2400b8b45006200540e98195155600f4589401380060cec0ef82030026061200dca5f079e2972000c003000200dc0168019003a2a7c075892d18a22edc0c981508027069400f401181f22c32005c0190007000c0094009804e134a001c055000600440e98ae28007074c0048adf000600ac00e80e300150026001802b03a60bd4003800b006e100c656847715d62ddc00d81930052047460d400385ea002405b80cd0036037409580db052e10ac0038003007e0394002804b15cd) (ReplayFast.packedGroup 1 0x15002e00140058001003a292c0038a4500062932003c013014e21dc08c81d3019a266a001c037091a0042000c017000a000c053802b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20879 : (runProg 6 (evenMask 217) (s20879,get4 s20879 0) p20879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h66 h69 h74 h75 h85 h89 h98 h114 h117 h119 h127
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u68 := (R u75 (R u67 (R u65 Z116 65) 67) 75)
  have u71 := (R u75 (R u67 (R u65 Z125 65) 67) 75)
  have u83 := (R u75 (R u67 (R u65 Z128 65) 67) 75)
  have u99 := (R u75 (R u67 (R u65 Z129 65) 67) 75)
  have good : Claims4 f s20879 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5183,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z1546 96),(R Z6628 u37 37),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u113 Z2512 113),(R (R Z7606 u37 37) u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3701⟩,⟨⟨(R Z588 u11 11),Z5459,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1827,(R (R Z6851 u68 68) u99 99),Z1827,Z1827⟩,(R u113 (R u89 Z2937 89) 113),Z3880⟩,⟨⟨Z989,Z5869,Z989,Z989⟩,⟨Z2110,(R Z7015 u37 37),Z2110,Z2110⟩,Z3158,Z4363⟩,⟨⟨(R u89 Z1287 89),(R Z6206 u74 74),(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2343,(R (R Z7264 u74 74) u99 99),Z2343,Z2343⟩,Z3434,Z4865⟩⟩,⟨⟨⟨(R Z268 u2 2),Z5253,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1581 32),(R Z6716 u68 68),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2672,(R Z7631 u83 83),Z2672,Z2672⟩,Z3762⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5668,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u98 Z1951 98),(R Z6877 u68 68),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2993 u114 114),Z4009⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z5980 u68 68) u83 83),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z2179 98),(R (R Z7082 u71 71) u83 83),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3210,Z4611⟩,⟨⟨Z1348,Z6342,Z1348,Z1348⟩,⟨(R u112 Z2377 112),(R Z7422 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3498,Z4932⟩⟩,⟨⟨⟨Z310,Z5298,Z310,Z310⟩,⟨(R u96 Z1643 96),(R (R Z6745 u68 68) u71 71),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2775,(R Z7802 u37 37),Z2775,Z2775⟩,Z3826⟩,⟨⟨Z724,(R Z5746 u127 127),Z724,Z724⟩,⟨Z1977,(R Z6933 u83 83),Z1977,Z1977⟩,(R Z3048 u127 127),Z4091⟩,⟨⟨(R u85 Z1128 85),Z6042,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u48 Z2254 48),(R (R Z7106 u71 71) u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3320,Z4703⟩,⟨⟨(R u32 Z1431 32),(R (R Z6418 u37 37) u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2411 48),(R Z7494 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3564,Z5066⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u71 71),Z5376,(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6793 u68 68) u83 83),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R u119 (R Z2839 u117 117) 119) u127 127),Z3859⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5786,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 Z2058 112),(R (R Z6963 u37 37) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3109,Z4211⟩,⟨⟨(R u32 Z1216 32),(R (R Z6119 u71 71) u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2295,(R (R Z7202 u74 74) u83 83),Z2295,Z2295⟩,Z3376,Z4754⟩,⟨⟨(R u85 Z1500 85),(R (R Z6572 u37 37) u99 99),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2473 112),Z7546,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3642,Z5127⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5189 u127 127),Z159,Z159⟩,⟨(R u96 Z1556 96),Z6648,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7611 u37 37) u83 83),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3708⟩,⟨⟨Z618,Z5537,Z618,Z618⟩,⟨(R u98 Z1858 98),(R (R Z6857 u37 37) u68 68),(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2959,Z3884⟩,⟨⟨Z997,Z5879,Z997,Z997⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7044 u71 71) u74 74) u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z3179,Z4449⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z6298 u83 83),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2347,(R Z7398 u83 83),Z2347,Z2347⟩,Z3445,Z4891⟩⟩,⟨⟨⟨Z287,Z5261,Z287,Z287⟩,⟨(R u96 Z1601 96),(R Z6724 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2676 u114 114),(R (R Z7771 u37 37) u99 99),(R Z2676 u114 114),(R Z2676 u114 114)⟩,Z3767⟩,⟨⟨Z671,Z5712,Z671,Z671⟩,⟨(R u98 Z1956 98),(R (R Z6888 u71 71) u83 83),(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2999,Z4027⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z6002 u68 68),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z2210,(R Z7089 u71 71),Z2210,Z2210⟩,(R Z3235 u55 55),(R Z4619 u127 127)⟩,⟨⟨(R Z1382 u25 25),(R Z6350 u83 83),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2387 112),(R Z7461 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3506,Z5007⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z5306 u127 127),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1647 96),(R (R (R Z6751 u68 68) u74 74) u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7809 u37 37),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3831⟩,⟨⟨(R Z749 u11 11),(R Z5760 u127 127),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u119 Z2006 119),Z6941,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3054,Z4111⟩,⟨⟨Z1147,(R Z6068 u99 99),Z1147,Z1147⟩,⟨(R u48 Z2261 48),(R (R Z7140 u71 71) u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3326,Z4715⟩,⟨⟨(R u96 Z1445 96),(R Z6426 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2432 112),(R Z7499 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3577,Z5071⟩⟩,⟨⟨⟨Z475,(R Z5381 u127 127),Z475,Z475⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R Z6803 u68 68),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2866,Z3864⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z5815 u127 127),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u112 Z2067 112),(R Z6968 u83 83),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3119,Z4247⟩,⟨⟨(R u96 Z1229 96),(R (R Z6138 u37 37) u71 71),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2329,(R Z7210 u74 74),Z2329,Z2329⟩,Z3392,Z4768⟩,⟨⟨(R u89 (R u85 Z1510 85) 89),(R Z6580 u99 99),(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2477 112),Z7558,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3649,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5205,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1560 96),Z6666,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2647,(R Z7618 u83 83),Z2647,Z2647⟩,Z3721⟩,⟨⟨Z627,Z5548,Z627,Z627⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6864 u68 68),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R (R Z2968 u50 50) u57 57),Z3975⟩,⟨⟨Z1015,(R Z5956 u68 68),Z1015,Z1015⟩,⟨Z2146,(R (R Z7069 u71 71) u83 83),Z2146,Z2146⟩,Z3184,Z4501⟩,⟨⟨Z1324,(R Z6318 u37 37),Z1324,Z1324⟩,⟨(R u48 Z2352 48),Z7406,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3455,Z4905⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5265,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z6733 u68 68) u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2734,(R Z7777 u99 99),Z2734,Z2734⟩,Z3774⟩,⟨⟨Z679,Z5727,Z679,Z679⟩,⟨Z1960,(R Z6895 u71 71),Z1960,Z1960⟩,Z3018,Z4043⟩,⟨⟨(R Z1117 u21 21),(R Z6018 u68 68),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u75 Z2231 75),(R Z7094 u71 71),(R u75 Z2231 75),(R u75 Z2231 75)⟩,(R u48 (R u32 Z3280 32) 48),Z4681⟩,⟨⟨Z1413,(R Z6368 u99 99),Z1413,Z1413⟩,⟨Z2401,(R Z7466 u37 37),Z2401,Z2401⟩,Z3515,Z5057⟩⟩,⟨⟨⟨Z366,Z5353,Z366,Z366⟩,⟨(R u96 Z1651 96),(R (R Z6759 u68 68) u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u119 Z2819 119),Z7834,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5774,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2032 48),(R Z6950 u99 99),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3078,Z4139⟩,⟨⟨(R Z1169 u21 21),Z6084,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2274 112),(R (R Z7147 u37 37) u71 71),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3333,(R Z4731 u127 127)⟩,⟨⟨(R u96 Z1452 96),(R Z6440 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2457 48),(R Z7534 u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3613,Z5083⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u9 9),Z5404,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1770,(R (R Z6811 u68 68) u83 83),Z1770,Z1770⟩,(R u113 Z2921 113),Z3870⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z5849 u127 127),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u112 Z2074 112),(R Z7002 u99 99),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3130 u57 57),Z4293⟩,⟨⟨(R u96 Z1238 96),(R Z6160 u71 71),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2334,(R (R Z7221 u74 74) u83 83),Z2334,Z2334⟩,Z3397,(R Z4783 u127 127)⟩,⟨⟨(R u32 Z1522 32),(R Z6596 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2481 112),Z7566,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3672,Z5145⟩⟩⟩,⟨⟨⟨⟨Z261,Z5230,Z261,Z261⟩,⟨(R u32 Z1576 32),Z6684,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7624 u83 83),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3758⟩,⟨⟨Z634,Z5641,Z634,Z634⟩,⟨(R (R Z1945 u34 34) u37 37),(R Z6872 u68 68),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,Z2984,Z3985⟩,⟨⟨(R Z1037 u83 83),(R (R Z5964 u68 68) u74 74),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u98 Z2167 98),(R Z7076 u71 71),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3205,Z4577⟩,⟨⟨(R u89 Z1337 89),Z6326,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2363 48),(R Z7417 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3489,Z4921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5274,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1633 32),(R (R (R Z6740 u37 37) u68 68) u71 71),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2750,(R Z7782 u99 99),Z2750,Z2750⟩,Z3800⟩,⟨⟨(R Z719 u74 74),(R Z5742 u127 127),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u98 Z1968 98),(R (R Z6904 u74 74) u83 83),(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z3029,Z4059⟩,⟨⟨(R u85 Z1124 85),(R Z6026 u68 68),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u48 Z2247 48),(R (R Z7101 u71 71) u83 83),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112),Z4693⟩,⟨⟨(R u32 Z1424 32),Z6390,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2406 48),Z7477,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3538,Z5062⟩⟩,⟨⟨⟨Z379,Z5368,Z379,Z379⟩,⟨(R u96 Z1655 96),(R Z6786 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R u119 (R Z2834 u117 117) 119) u127 127),Z3852⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5778 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2045 48),Z6956,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3104,Z4171⟩,⟨⟨Z1201,(R Z6110 u71 71),Z1201,Z1201⟩,⟨(R u112 Z2281 112),(R Z7161 u71 71),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3351,Z4746⟩,⟨⟨Z1476,(R Z6448 u83 83),Z1476,Z1476⟩,⟨(R u48 Z2466 48),(R Z7541 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3617,Z5104⟩⟩,⟨⟨⟨(R u75 (R u67 Z558 67) 75),Z5413,(R u75 (R u67 Z558 67) 75),(R u75 (R u67 Z558 67) 75)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z6817 u68 68) u83 83),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u113 Z2930 113),Z3876⟩,⟨⟨Z941,Z5860,Z941,Z941⟩,⟨(R Z2104 u57 57),(R Z7009 u37 37),(R Z2104 u57 57),(R Z2104 u57 57)⟩,(R (R Z3153 u117 117) u127 127),Z4333⟩,⟨⟨(R u96 Z1245 96),(R Z6168 u71 71),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2339,(R (R Z7226 u74 74) u83 83),Z2339,Z2339⟩,Z3418,Z4796⟩,⟨⟨(R u32 Z1532 32),(R Z6608 u37 37),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2485 112),(R (R Z7600 u83 83) u99 99),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3684,Z5160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5184,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1547 96),Z6630,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z7607 u37 37) u83 83),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z3703⟩,⟨⟨(R Z590 u11 11),(R Z5480 u127 127),(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1828,(R (R Z6853 u68 68) u99 99),Z1828,Z1828⟩,(R u113 (R u89 Z2939 89) 113),Z3881⟩,⟨⟨Z992,(R Z5870 u127 127),Z992,Z992⟩,⟨Z2112,Z7016,Z2112,Z2112⟩,Z3163,Z4389⟩,⟨⟨(R u89 Z1293 89),(R Z6210 u74 74),(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2344,(R (R Z7267 u37 37) u74 74),Z2344,Z2344⟩,Z3436,Z4866⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5258,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1582 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2673,(R Z7632 u83 83),Z2673,Z2673⟩,Z3763⟩,⟨⟨(R Z668 u69 69),Z5669,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1953,(R Z6881 u68 68),Z1953,Z1953⟩,(R Z2994 u114 114),Z4017⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z5994 u68 68) u99 99),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z2185 u74 74),(R (R Z7086 u71 71) u99 99),(R Z2185 u74 74),(R Z2185 u74 74)⟩,(R Z3232 u55 55),Z4613⟩,⟨⟨(R Z1359 u74 74),Z6344,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2378 112),(R (R Z7453 u37 37) u99 99),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3500,Z4941⟩⟩,⟨⟨⟨Z316,Z5303,Z316,Z316⟩,⟨(R u96 Z1644 96),(R (R Z6747 u68 68) u71 71),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2776,(R Z7803 u37 37),Z2776,Z2776⟩,Z3828⟩,⟨⟨Z738,Z5747,Z738,Z738⟩,⟨Z1984,(R Z6937 u99 99),Z1984,Z1984⟩,Z3049,Z4095⟩,⟨⟨(R u85 Z1129 85),(R Z6050 u83 83),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2255 48),(R (R (R Z7137 u37 37) u71 71) u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3321,(R Z4705 u127 127)⟩,⟨⟨(R u32 Z1432 32),(R (R Z6420 u37 37) u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2428 112),(R Z7495 u83 83),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3572,Z5068⟩⟩,⟨⟨⟨(R Z405 u68 68),Z5377,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6798 u37 37) u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2840,Z3860⟩,⟨⟨Z883,(R Z5787 u127 127),Z883,Z883⟩,⟨(R u112 Z2061 112),(R Z6964 u83 83),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3113,Z4221⟩,⟨⟨(R u32 Z1218 32),(R (R Z6120 u71 71) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2314,(R (R Z7206 u74 74) u99 99),Z2314,Z2314⟩,Z3378,Z4757⟩,⟨⟨(R u89 (R u85 Z1503 85) 89),(R Z6574 u99 99),(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2474 112),Z7547,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3644,Z5133⟩⟩⟩,⟨⟨⟨⟨Z160,Z5197,Z160,Z160⟩,⟨(R u96 Z1557 96),Z6652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2628,(R Z7613 u83 83),Z2628,Z2628⟩,Z3715⟩,⟨⟨Z620,Z5540,Z620,Z620⟩,⟨(R (R Z1869 u68 68) u99 99),(R (R Z6860 u37 37) u68 68),(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,Z2962,Z3885⟩,⟨⟨Z999,Z5942,Z999,Z999⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z7047 u71 71) u74 74),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z3180,Z4459⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z6300 u83 83),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2349 48),(R Z7403 u37 37),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3446,(R Z4900 u127 127)⟩⟩,⟨⟨⟨Z288,Z5262,Z288,Z288⟩,⟨(R u96 Z1603 96),(R Z6725 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R Z2677 u114 114),(R (R Z7773 u37 37) u99 99),(R Z2677 u114 114),(R Z2677 u114 114)⟩,Z3769⟩,⟨⟨Z676,Z5713,Z676,Z676⟩,⟨(R u98 Z1957 98),(R (R Z6892 u71 71) u99 99),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3005,Z4029⟩,⟨⟨Z1095,(R Z6006 u68 68),Z1095,Z1095⟩,⟨(R Z2211 u11 11),(R Z7090 u71 71),(R Z2211 u11 11),(R Z2211 u11 11)⟩,(R Z3236 u55 55),Z4629⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),(R Z6351 u83 83),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u112 Z2388 112),(R Z7462 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3508,Z5013⟩⟩,⟨⟨⟨Z353,Z5330,Z353,Z353⟩,⟨(R u96 Z1648 96),(R (R (R Z6756 u37 37) u68 68) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7810 u37 37),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3832⟩,⟨⟨(R Z774 u71 71),Z5762,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u119 Z2017 119),Z6944,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3055,Z4115⟩,⟨⟨Z1148,Z6074,Z1148,Z1148⟩,⟨Z2266,(R (R Z7144 u71 71) u99 99),Z2266,Z2266⟩,Z3327,Z4723⟩,⟨⟨(R u96 Z1446 96),(R Z6428 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2434 112),(R Z7500 u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3579,(R Z5072 u127 127)⟩⟩,⟨⟨⟨Z478,(R Z5389 u127 127),Z478,Z478⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6805 u68 68),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u119 Z2867 119),Z3866⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z5816 u127 127),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u112 Z2070 112),(R Z6969 u83 83),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3120,Z4279⟩,⟨⟨(R u96 Z1232 96),(R Z6142 u71 71),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2330,(R Z7214 u74 74),Z2330,Z2330⟩,Z3393,Z4773⟩,⟨⟨(R u85 Z1512 85),(R Z6582 u99 99),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2478 112),Z7559,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3651,Z5141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5211,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1561 96),Z6668,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2648,(R Z7620 u83 83),Z2648,Z2648⟩,Z3726⟩,⟨⟨Z628,Z5581,Z628,Z628⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6866 u68 68),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R (R Z2970 u50 50) u57 57),Z3977⟩,⟨⟨Z1028,(R (R Z5958 u68 68) u71 71),Z1028,Z1028⟩,⟨Z2159,(R (R Z7073 u71 71) u99 99),Z2159,Z2159⟩,Z3189,Z4529⟩,⟨⟨Z1327,(R Z6320 u37 37),Z1327,Z1327⟩,⟨(R u48 Z2360 48),Z7410,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3456,Z4910⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5266,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1628 32),(R (R Z6734 u68 68) u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2736,(R Z7779 u99 99),Z2736,Z2736⟩,Z3793⟩,⟨⟨Z680,Z5733,Z680,Z680⟩,⟨(R u98 Z1962 98),(R Z6896 u71 71),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z3020 u51 51) u57 57),(R Z4047 u127 127)⟩,⟨⟨(R Z1119 u21 21),(R Z6022 u68 68),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z2236 u99 99),(R (R (R Z7098 u71 71) u83 83) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R u48 (R u32 Z3283 32) 48),Z4685⟩,⟨⟨(R u32 Z1418 32),(R Z6372 u37 37),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2403 48),(R Z7467 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3528,Z5058⟩⟩,⟨⟨⟨Z375,Z5359,Z375,Z375⟩,⟨(R u96 Z1652 96),(R (R Z6763 u68 68) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u119 Z2820 119),Z7835,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5775,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2035 48),(R Z6951 u37 37),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3099,Z4147⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z6090,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2275 112),(R (R Z7150 u37 37) u71 71),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3335,Z4733⟩,⟨⟨(R u96 Z1456 96),(R Z6442 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2458 48),(R Z7538 u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3614,Z5091⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5405,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1786 u51 51),(R (R Z6813 u68 68) u83 83),(R Z1786 u51 51),(R Z1786 u51 51)⟩,(R u113 Z2924 113),Z3873⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5855,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2076 112),(R Z7003 u99 99),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3138,Z4301⟩,⟨⟨(R u96 Z1241 96),(R Z6162 u71 71),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2335,(R (R Z7222 u74 74) u83 83),Z2335,Z2335⟩,Z3399,Z4788⟩,⟨⟨(R u32 Z1523 32),(R Z6598 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2482 112),(R (R (R Z7597 u37 37) u83 83) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3675,Z5146⟩⟩⟩,⟨⟨⟨⟨Z262,Z5236,Z262,Z262⟩,⟨(R u32 Z1577 32),Z6686,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2660,(R Z7625 u83 83),Z2660,Z2660⟩,Z3759⟩,⟨⟨(R Z643 u9 9),Z5643,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z6873 u68 68),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,Z2985,Z3987⟩,⟨⟨(R (R Z1040 u68 68) u83 83),(R Z5970 u68 68),(R (R Z1040 u68 68) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z2168,(R Z7077 u71 71),Z2168,Z2168⟩,Z3206,Z4583⟩,⟨⟨(R u89 Z1338 89),Z6328,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2364 48),(R Z7418 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3493,Z4923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5280,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1636 32),(R (R Z6741 u68 68) u71 71),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2754,(R Z7790 u99 99),Z2754,Z2754⟩,Z3810⟩,⟨⟨(R Z720 u74 74),Z5743,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u98 Z1969 98),(R (R Z6908 u74 74) u99 99),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3034,Z4071⟩,⟨⟨(R u85 Z1125 85),(R Z6027 u68 68),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2248 48),(R (R Z7102 u71 71) u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u112 (R u96 Z3310 96) 112),Z4697⟩,⟨⟨(R u32 Z1425 32),Z6396,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2407 48),Z7478,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3539,Z5063⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u71 71),Z5369,(R (R Z400 u68 68) u71 71),(R (R Z400 u68 68) u71 71)⟩,⟨(R u96 Z1656 96),(R Z6787 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R u119 (R Z2835 u117 117) 119) u127 127),Z3854⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5779,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2047 48),Z6957,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3105,Z4183⟩,⟨⟨(R u32 Z1209 32),(R Z6112 u71 71),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2285 112),(R Z7162 u71 71),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3352,(R Z4750 u127 127)⟩,⟨⟨(R (R Z1487 u21 21) u25 25),(R (R Z6569 u37 37) u99 99),(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2468 48),(R Z7543 u37 37),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3618,Z5110⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),(R Z5414 u127 127),(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R (R Z6848 u37 37) u68 68) u99 99),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u113 Z2933 113),Z3877⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5863,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7010 u37 37),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R (R Z3155 u117 117) u127 127),Z4349⟩,⟨⟨(R u96 Z1247 96),(R (R Z6182 u74 74) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2340,(R (R (R Z7257 u37 37) u74 74) u99 99),Z2340,Z2340⟩,Z3420,Z4854⟩,⟨⟨(R u32 Z1533 32),(R Z6612 u37 37),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2487 112),(R (R Z7602 u83 83) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3686,(R Z5164 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5185,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6632,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R (R Z7609 u37 37) u83 83),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3704⟩,⟨⟨Z591,(R Z5505 u127 127),Z591,Z591⟩,⟨(R Z1844 u34 34),(R (R Z6855 u68 68) u99 99),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2946,Z3882⟩,⟨⟨Z993,(R Z5871 u127 127),Z993,Z993⟩,⟨(R Z2130 u97 97),Z7025,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3175,Z4401⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6230 u74 74),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2345,(R (R Z7271 u37 37) u74 74),Z2345,Z2345⟩,Z3437,(R Z4875 u127 127)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5259,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1599 96),(R (R Z6722 u68 68) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2674,(R (R Z7769 u37 37) u99 99),Z2674,Z2674⟩,Z3764⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5702,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1954,(R Z6882 u68 68),Z1954,Z1954⟩,(R Z2996 u114 114),Z4023⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z5996 u68 68) u99 99),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2189,(R (R Z7087 u37 37) u71 71),Z2189,Z2189⟩,(R Z3233 u55 55),Z4615⟩,⟨⟨Z1360,Z6346,Z1360,Z1360⟩,⟨(R u112 Z2385 112),(R Z7454 u99 99),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3503,Z4947⟩⟩,⟨⟨⟨Z320,Z5304,Z320,Z320⟩,⟨(R u96 Z1645 96),(R (R Z6749 u68 68) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2780,(R Z7806 u37 37),Z2780,Z2780⟩,Z3829⟩,⟨⟨Z739,Z5750,Z739,Z739⟩,⟨(R (R Z1998 u37 37) u55 55),Z6939,(R (R Z1998 u37 37) u55 55),(R (R Z1998 u37 37) u55 55)⟩,(R Z3050 u127 127),Z4101⟩,⟨⟨(R u85 Z1130 85),(R Z6052 u83 83),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2259 48),(R (R Z7138 u71 71) u99 99),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3323,Z4709⟩,⟨⟨(R u96 Z1440 96),(R Z6422 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2429 112),(R Z7496 u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3574,Z5069⟩⟩,⟨⟨⟨Z471,Z5379,Z471,Z471⟩,⟨(R u98 Z1749 98),(R Z6799 u68 68),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R Z2864 u55 55),Z3861⟩,⟨⟨(R Z905 u50 50),(R Z5788 u127 127),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u112 Z2064 112),(R Z6965 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3114,Z4229⟩,⟨⟨(R u32 Z1219 32),(R (R Z6134 u71 71) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2317 u37 37),(R (R Z7207 u37 37) u74 74),(R Z2317 u37 37),(R Z2317 u37 37)⟩,Z3382,Z4758⟩,⟨⟨(R u85 Z1507 85),(R Z6576 u99 99),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2475 112),Z7550,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3645,Z5138⟩⟩⟩,⟨⟨⟨⟨Z161,Z5198,Z161,Z161⟩,⟨(R u96 Z1558 96),Z6656,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2645,(R Z7615 u83 83),Z2645,Z2645⟩,Z3716⟩,⟨⟨Z621,(R Z5541 u127 127),Z621,Z621⟩,⟨Z1899,(R (R Z6862 u37 37) u68 68),Z1899,Z1899⟩,Z2965,Z3886⟩,⟨⟨Z1005,Z5943,Z1005,Z1005⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z7051 u71 71) u74 74),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z3181,Z4463⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R Z6314 u99 99),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2350 48),Z7404,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3452,(R Z4903 u127 127)⟩⟩,⟨⟨⟨Z289,Z5263,Z289,Z289⟩,⟨(R u96 Z1604 96),(R Z6726 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R Z2680 u114 114),(R (R Z7774 u37 37) u99 99),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3771⟩,⟨⟨Z677,Z5714,Z677,Z677⟩,⟨Z1958,(R (R Z6893 u37 37) u71 71),Z1958,Z1958⟩,Z3006,Z4031⟩,⟨⟨Z1114,(R Z6008 u68 68),Z1114,Z1114⟩,⟨(R u75 Z2219 75),(R Z7092 u71 71),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3264,Z4643⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R Z6352 u83 83),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u112 Z2389 112),(R Z7463 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3510,Z5044⟩⟩,⟨⟨⟨Z354,Z5336,Z354,Z354⟩,⟨(R u96 Z1649 96),(R (R Z6757 u68 68) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2784 u117 117),(R Z7811 u37 37),(R Z2784 u117 117),(R Z2784 u117 117)⟩,Z3842⟩,⟨⟨Z777,Z5764,Z777,Z777⟩,⟨(R (R Z2025 u71 71) u99 99),Z6945,(R (R Z2025 u71 71) u99 99),(R (R Z2025 u71 71) u99 99)⟩,Z3066,Z4123⟩,⟨⟨Z1154,Z6076,Z1154,Z1154⟩,⟨(R u112 Z2269 112),(R (R Z7145 u37 37) u71 71),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3328,(R Z4725 u127 127)⟩,⟨⟨(R u96 Z1450 96),(R Z6432 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2436 112),(R (R Z7531 u37 37) u99 99),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3589,Z5077⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u9 9),Z5393,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R (R Z6809 u68 68) u83 83) u99 99),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R u119 Z2869 119),Z3868⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5832,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u112 Z2071 112),(R Z6970 u83 83),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3121,Z4283⟩,⟨⟨(R u96 Z1235 96),(R Z6144 u71 71),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2332,(R (R (R Z7219 u37 37) u74 74) u83 83),Z2332,Z2332⟩,Z3394,Z4778⟩,⟨⟨(R u32 Z1520 32),(R Z6584 u99 99),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2479 112),Z7564,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3654,Z5143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5217,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1573 32),Z6672,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7621 u83 83),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3733⟩,⟨⟨Z632,Z5603,Z632,Z632⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6868 u68 68),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R (R Z2971 u50 50) u57 57),Z3979⟩,⟨⟨Z1030,(R (R Z5960 u68 68) u71 71),Z1030,Z1030⟩,⟨(R Z2162 u34 34),(R (R Z7074 u37 37) u71 71),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3192,Z4533⟩,⟨⟨(R Z1329 u25 25),Z6322,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2361 48),(R (R Z7415 u37 37) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3465,Z4911⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z5267 u127 127),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1629 32),(R (R (R Z6735 u68 68) u71 71) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2748,(R Z7780 u99 99),Z2748,Z2748⟩,Z3794⟩,⟨⟨Z697,Z5738,Z697,Z697⟩,⟨(R u98 Z1963 98),(R Z6899 u71 71),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R (R Z3023 u51 51) u57 57),Z4051⟩,⟨⟨Z1121,(R Z6024 u68 68),Z1121,Z1121⟩,⟨Z2242,(R (R (R Z7099 u37 37) u71 71) u83 83),Z2242,Z2242⟩,(R u48 (R u32 Z3284 32) 48),Z4687⟩,⟨⟨(R u32 Z1419 32),Z6376,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2404 48),Z7468,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3533,Z5059⟩⟩,⟨⟨⟨Z377,Z5360,Z377,Z377⟩,⟨(R u96 Z1653 96),(R (R Z6780 u68 68) u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u119 Z2823 119),Z7842,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3849⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5776,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2038 48),Z6952,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3101,Z4159⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),Z6098,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u112 Z2279 112),(R (R Z7151 u37 37) u71 71),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3337,Z4734⟩,⟨⟨(R u96 Z1457 96),(R Z6444 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2461 48),(R Z7539 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3615,Z5097⟩⟩,⟨⟨⟨(R u75 (R u67 Z555 67) 75),Z5408,(R u75 (R u67 Z555 67) 75),(R u75 (R u67 Z555 67) 75)⟩,⟨(R Z1787 u3 3),(R (R Z6815 u68 68) u83 83),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u113 Z2927 113),Z3874⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z5856 u127 127),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z2083,(R Z7006 u99 99),Z2083,Z2083⟩,Z3141,Z4303⟩,⟨⟨(R u96 Z1242 96),(R Z6164 u71 71),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2336,(R (R Z7224 u74 74) u83 83),Z2336,Z2336⟩,Z3412,Z4789⟩,⟨⟨(R u32 Z1530 32),(R Z6600 u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2483 112),(R (R Z7598 u83 83) u99 99),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3677,(R Z5147 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z263,Z5242,Z263,Z263⟩,⟨(R u32 Z1579 32),Z6712,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2664,(R Z7626 u83 83),Z2664,Z2664⟩,Z3760⟩,⟨⟨(R Z644 u9 9),(R Z5649 u127 127),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R Z1948 u37 37),(R Z6875 u68 68),(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2988,Z3993⟩,⟨⟨(R Z1041 u68 68),(R Z5974 u68 68),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u98 Z2170 98),(R Z7080 u71 71),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3207,Z4601⟩,⟨⟨(R u89 Z1340 89),Z6330,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2375 112),(R Z7420 u83 83),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3495,Z4926⟩⟩,⟨⟨⟨Z308,Z5287,Z308,Z308⟩,⟨(R u32 Z1638 32),(R (R Z6742 u68 68) u71 71),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2759 u50 50),(R Z7797 u37 37),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3814⟩,⟨⟨Z721,Z5744,Z721,Z721⟩,⟨Z1970,(R (R Z6909 u37 37) u74 74),Z1970,Z1970⟩,Z3035,Z4079⟩,⟨⟨(R u85 Z1126 85),(R Z6030 u71 71),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2249 48),(R (R Z7104 u71 71) u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317,Z4699⟩,⟨⟨(R u32 Z1426 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2408 48),(R (R Z7492 u83 83) u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3540,Z5064⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u71 71),Z5370,(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u96 Z1657 96),(R Z6788 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u119 (R Z2836 u117 117) 119),Z3855⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5784,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2048 48),Z6958,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3107,(R Z4187 u127 127)⟩,⟨⟨(R u32 Z1210 32),(R Z6114 u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2286 112),(R (R Z7189 u74 74) u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3372,Z4751⟩,⟨⟨(R (R Z1488 u21 21) u25 25),(R (R Z6570 u37 37) u99 99),(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2471 48),(R Z7544 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3619,Z5116⟩⟩,⟨⟨⟨Z580,Z5415,Z580,Z580⟩,⟨Z1818,(R (R Z6849 u68 68) u99 99),Z1818,Z1818⟩,(R u113 (R u89 Z2934 89) 113),Z3878⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5864,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7013 u37 37),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3156 u117 117),Z4353⟩,⟨⟨(R u89 Z1281 89),(R (R Z6198 u74 74) u99 99),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2341,(R (R Z7258 u74 74) u99 99),Z2341,Z2341⟩,Z3432,Z4860⟩,⟨⟨(R u32 Z1534 32),(R Z6620 u37 37),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u49 Z2500 49),(R (R Z7604 u83 83) u99 99),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3697,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z5186 u127 127),Z158,Z158⟩,⟨(R u96 Z1549 96),Z6636,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u113 Z2603 113),(R (R Z7610 u37 37) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3706⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z5508 u127 127),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u98 Z1856 98),(R (R Z6856 u37 37) u68 68),(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2958,Z3883⟩,⟨⟨Z995,(R Z5872 u127 127),Z995,Z995⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z7039 u71 71) u74 74),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3176,Z4415⟩,⟨⟨(R u89 (R Z1302 u81 81) 89),Z6294,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2346,(R Z7272 u74 74),Z2346,Z2346⟩,Z3439,Z4889⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5260,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u96 Z1600 96),(R (R Z6723 u37 37) u68 68),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2675 u114 114),(R (R Z7770 u37 37) u99 99),(R Z2675 u114 114),(R Z2675 u114 114)⟩,Z3765⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5711,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u98 Z1955 98),(R Z6883 u68 68),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z2997 u114 114),Z4025⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z5998 u37 37) u68 68),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z2203,(R Z7088 u71 71),Z2203,Z2203⟩,Z3234,(R Z4617 u127 127)⟩,⟨⟨(R (R Z1381 u11 11) u25 25),(R Z6349 u83 83),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2386 112),(R Z7460 u99 99),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3505,Z4971⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5305,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1646 96),(R (R Z6750 u68 68) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7807 u37 37),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3830⟩,⟨⟨Z740,(R Z5752 u127 127),Z740,Z740⟩,⟨(R Z2002 u55 55),Z6940,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3052,Z4103⟩,⟨⟨(R u85 Z1131 85),(R Z6066 u99 99),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2260 48),(R (R Z7139 u71 71) u99 99),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3325,Z4713⟩,⟨⟨(R u96 Z1444 96),(R Z6424 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2431 112),(R Z7498 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3575,Z5070⟩⟩,⟨⟨⟨Z472,Z5380,Z472,Z472⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6801 u68 68),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R Z2865 u55 55),Z3863⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z5813 u127 127),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u112 Z2065 112),(R Z6966 u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3115,Z4233⟩,⟨⟨(R u32 Z1221 32),(R (R Z6136 u71 71) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2326,(R Z7209 u74 74),Z2326,Z2326⟩,Z3385,Z4763⟩,⟨⟨(R u89 (R u85 Z1509 85) 89),(R Z6578 u99 99),(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2476 112),Z7551,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3647,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5203,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1559 96),Z6664,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2646,(R Z7617 u83 83),Z2646,Z2646⟩,Z3719⟩,⟨⟨Z622,Z5547,Z622,Z622⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6863 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2967 u50 50) u57 57),Z3973⟩,⟨⟨Z1010,(R Z5954 u68 68),Z1010,Z1010⟩,⟨Z2136,(R Z7068 u71 71),Z2136,Z2136⟩,Z3182,Z4493⟩,⟨⟨Z1307,(R Z6316 u99 99),Z1307,Z1307⟩,⟨(R u48 Z2351 48),Z7405,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3454,Z4904⟩⟩,⟨⟨⟨Z293,Z5264,Z293,Z293⟩,⟨(R u96 Z1606 96),(R Z6730 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2686 49),(R (R Z7775 u37 37) u99 99),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3773⟩,⟨⟨Z678,Z5720,Z678,Z678⟩,⟨Z1959,(R Z6894 u71 71),Z1959,Z1959⟩,Z3009,Z4039⟩,⟨⟨(R Z1116 u21 21),(R Z6009 u68 68),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u75 Z2228 75),(R Z7093 u71 71),(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u48 (R u32 Z3274 32) 48),Z4673⟩,⟨⟨(R u89 (R u75 Z1402 75) 89),(R Z6366 u99 99),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2390 112),(R Z7465 u37 37),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3514,(R Z5053 u127 127)⟩⟩,⟨⟨⟨Z356,Z5337,Z356,Z356⟩,⟨(R u96 Z1650 96),(R (R Z6758 u68 68) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7817 u37 37),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3843⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5765,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2030,(R Z6946 u83 83),Z2030,Z2030⟩,Z3077,Z4135⟩,⟨⟨Z1165,Z6080,Z1165,Z1165⟩,⟨(R u112 Z2273 112),(R (R Z7146 u37 37) u71 71),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3331,(R Z4727 u127 127)⟩,⟨⟨(R u96 Z1451 96),(R Z6438 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2456 48),(R Z7532 u99 99),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3591,Z5078⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5394,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R (R Z6810 u37 37) u68 68) u83 83),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z2892,Z3869⟩,⟨⟨Z920,(R Z5834 u127 127),Z920,Z920⟩,⟨(R u112 Z2073 112),(R (R Z7001 u37 37) u99 99),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3125,Z4291⟩,⟨⟨(R u96 Z1236 96),(R Z6148 u71 71),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2333,(R (R Z7220 u74 74) u83 83),Z2333,Z2333⟩,Z3395,Z4779⟩,⟨⟨(R u32 Z1521 32),(R Z6592 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2480 112),Z7565,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3671,Z5144⟩⟩⟩,⟨⟨⟨⟨Z247,Z5224,Z247,Z247⟩,⟨(R u32 Z1575 32),Z6680,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7622 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3756⟩,⟨⟨Z633,(R Z5624 u127 127),Z633,Z633⟩,⟨Z1924,(R Z6869 u68 68),Z1924,Z1924⟩,Z2979,Z3981⟩,⟨⟨(R (R Z1036 u68 68) u83 83),(R (R Z5962 u68 68) u74 74),(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u98 Z2164 98),(R Z7075 u71 71),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3193,Z4535⟩,⟨⟨(R u89 Z1335 89),Z6324,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2362 48),(R Z7416 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3488,Z4916⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5272,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u32 Z1632 32),(R (R (R Z6739 u68 68) u71 71) u99 99),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2749,(R Z7781 u99 99),Z2749,Z2749⟩,Z3799⟩,⟨⟨(R Z718 u74 74),Z5741,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u98 Z1967 98),(R Z6900 u71 71),(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z3028,Z4055⟩,⟨⟨(R u85 Z1122 85),(R Z6025 u68 68),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2243 48),(R (R Z7100 u71 71) u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112),(R Z4689 u127 127)⟩,⟨⟨(R u32 Z1420 32),Z6380,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2405 48),Z7474,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3536,Z5060⟩⟩,⟨⟨⟨Z378,Z5363,Z378,Z378⟩,⟨(R u96 Z1654 96),(R (R Z6785 u37 37) u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u119 Z2832 119),Z3850⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5777,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2039 48),Z6954,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3103,Z4169⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R (R Z6102 u71 71) u74 74),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u112 Z2280 112),(R Z7152 u71 71),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3339,Z4740⟩,⟨⟨Z1466,(R Z6446 u83 83),Z1466,Z1466⟩,⟨(R u48 Z2462 48),(R Z7540 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3616,Z5100⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5409,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z6816 u68 68) u83 83),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u113 (R u89 Z2928 89) 113),Z3875⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5857,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z2084,(R Z7008 u99 99),Z2084,Z2084⟩,(R (R Z3152 u117 117) u127 127),Z4307⟩,⟨⟨(R u96 Z1244 96),(R Z6166 u71 71),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2338,(R (R Z7225 u74 74) u83 83),Z2338,Z2338⟩,Z3413,Z4794⟩,⟨⟨(R u32 Z1531 32),(R Z6604 u37 37),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2484 112),(R (R Z7599 u83 83) u99 99),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3680,Z5152⟩⟩⟩,⟨⟨⟨⟨Z267,Z5247,Z267,Z267⟩,⟨(R u32 Z1580 32),(R (R Z6713 u68 68) u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2671,(R Z7630 u83 83),Z2671,Z2671⟩,Z3761⟩,⟨⟨Z654,Z5658,Z654,Z654⟩,⟨(R Z1950 u34 34),(R Z6876 u68 68),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2991,Z3999⟩,⟨⟨(R u85 Z1070 85),(R (R Z5978 u68 68) u83 83),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z2176 98),(R Z7081 u71 71),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3208,Z4605⟩,⟨⟨(R u89 Z1342 89),Z6338,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2376 112),(R Z7421 u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3496,Z4929⟩⟩,⟨⟨⟨Z309,Z5293,Z309,Z309⟩,⟨(R u32 Z1642 32),(R (R Z6743 u68 68) u71 71),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2774,(R Z7798 u37 37),Z2774,Z2774⟩,Z3823⟩,⟨⟨(R Z723 u74 74),Z5745,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1974,Z6932,Z1974,Z1974⟩,(R Z3047 u127 127),Z4087⟩,⟨⟨(R u85 Z1127 85),(R Z6034 u74 74),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2253 48),(R (R Z7105 u71 71) u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3319,Z4701⟩,⟨⟨(R u32 Z1430 32),(R (R Z6416 u83 83) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2409 48),(R (R Z7493 u37 37) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3542,Z5065⟩⟩,⟨⟨⟨(R Z403 u71 71),Z5374,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u96 Z1658 96),(R Z6790 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R u119 (R Z2837 u117 117) 119) u127 127),Z3857⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5785 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2050 48),(R (R Z6962 u83 83) u99 99),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3108,Z4197⟩,⟨⟨(R u32 Z1215 32),(R (R Z6118 u71 71) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2287 112),(R (R Z7194 u37 37) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3375,Z4752⟩,⟨⟨(R u89 (R u85 Z1497 85) 89),(R (R Z6571 u37 37) u99 99),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2472 112),(R Z7545 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3620,Z5122⟩⟩,⟨⟨⟨(R Z586 u11 11),(R Z5416 u127 127),(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1825,(R (R Z6850 u68 68) u99 99),Z1825,Z1825⟩,(R u113 Z2936 113),Z3879⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R Z5868 u127 127),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7014 u37 37),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R (R Z3157 u117 117) u127 127),Z4361⟩,⟨⟨(R u89 Z1284 89),(R (R Z6202 u37 37) u74 74),(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2342,(R (R Z7259 u74 74) u99 99),Z2342,Z2342⟩,Z3433,Z4862⟩,⟨⟨(R u32 Z1535 32),(R Z6624 u37 37),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z7605 u37 37) u83 83),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3699,Z5173⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20879 ok20879)
