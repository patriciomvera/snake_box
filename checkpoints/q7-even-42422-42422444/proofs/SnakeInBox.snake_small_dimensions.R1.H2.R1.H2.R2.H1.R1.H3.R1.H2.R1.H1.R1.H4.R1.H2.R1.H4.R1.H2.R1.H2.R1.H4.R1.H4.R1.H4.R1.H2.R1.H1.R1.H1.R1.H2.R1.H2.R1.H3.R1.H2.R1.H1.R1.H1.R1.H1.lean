import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s39399 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3547567) (lf 9224065673668950442006) (lf 90117)) (node (lf 855780697969049742) (lf 9371909846634584522782) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 17248124940) (lf 1679437) (lf 1679437)) (node (lf 2105553) (lf 84672461881366) (lf 2105553) (lf 2105553))) (node (node (lf 12147990681) (lf 7526983229984559317008) (lf 9002758790178584969242) (lf 12147990681)) (node (lf 34638307680295) (lf 7600977387255553949740) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448521) (lf 725164211931660302) (lf 14027448521) (lf 14027448521)) (node (lf 61580100878382) (lf 127556905664586) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 10537361549) (lf 8855148809891132719132) (lf 9076897052742051069988) (lf 10537361549)) (node (lf 138001528610995) (lf 9371864822732938641460) (lf 138001528610995) (lf 138001528610995)) (node (lf 1108007568621101266) (lf 747687708901818404) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554777) (lf 9076536751577721241612) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 127005875314855) (lf 8855419025868775440412) (lf 1044942873072304196) (lf 127005875314855)) (node (lf 1564849) (lf 9298077857433082495048) (lf 1564849) (lf 1564849)) (node (lf 6241869901) (lf 1044946175029739594) (lf 6241869901) (lf 6241869901)) (node (lf 1153061708849987774) (lf 6567779558648170446862) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 5033287691) (lf 3408225) (lf 8560090973405255712790) (lf 5033287691)) (node (lf 11879702697) (lf 9297942731852075089960) (lf 11879702697) (lf 11879702697)) (node (lf 130305886871749) (lf 11946434610) (lf 130305886871749) (lf 130305886871749)) (node (lf 61579698176040) (lf 107762474844186) (lf 61579698176040) (lf 61579698176040))) (node (node (lf 47282624118807) (lf 9150485859658302554128) (lf 8560235090792355086362) (lf 47282624118807)) (node (lf 135802505322675) (lf 7600869301964008489006) (lf 135802505322675) (lf 135802505322675)) (node (lf 119861130461395) (lf 88520216395790) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 15838593132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664234464075638292494) (lf 6862972507520915324956) (lf 9076707902657212792870) (lf 86441664234464075638292494)) (node (lf 8389107757) (lf 9371846809433940754486) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 1157522971909570598) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163867) (lf 9076599801972504543244) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 128105521160359) (lf 9297915704756752678942) (lf 1044946171607187530) (lf 128105521160359)) (node (lf 42336097181701) (lf 8855365009061525962828) (lf 42336097181701) (lf 42336097181701)) (node (lf 14832738461) (lf 1157554862176436328) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 7748434229762512535566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 9076707893861119770646) (lf 94568470151309)) (node (lf 102266796671155) (lf 8855337967672552390696) (lf 102266796671155) (lf 102266796671155)) (node (lf 1695823) (lf 2105454) (lf 1695823) (lf 1695823)) (node (lf 1117024664621220008) (lf 11006754852) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 12416393367) (lf 7895909108658213191704) (lf 8707610890496253411364) (lf 12416393367)) (node (lf 3825639449) (lf 9371783754641110941742) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771155) (lf 1157540563022135318) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 7748272099076415275020) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270365) (lf 9297978754052024352796) (lf 9076680887656518287410) (lf 270365)) (node (lf 4228341791) (lf 9371927874227233570870) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195859) (lf 141298385141798) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727329366109) (lf 945832894944395276) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3892690954) (lf 9297978755151535980574) (lf 1126015363751723090) (lf 3892690954)) (node (lf 639048) (lf 9298239990318203011150) (lf 639048) (lf 639048)) (node (lf 14967070879) (lf 1157562559563251828) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 8707773007988211138574) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11745353871) (lf 3506559) (lf 6567779565245240213530) (lf 11745353871)) (node (lf 12685058227) (lf 9298122875837170237480) (lf 12685058227) (lf 12685058227)) (node (lf 999913480378728590) (lf 1157516373094875148) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104127639757) (lf 115460666966066) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 405355854314037258) (lf 9371900836136794882072) (lf 909817292064899108) (lf 405355854314037258)) (node (lf 4094124083) (lf 9371900848231422787630) (lf 4094124083) (lf 4094124083)) (node (lf 1761367) (lf 1157522971104264218) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 6051225687487578062860) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99517413531813) (lf 9371846795140289593372) (lf 9076861031641613434930) (lf 99517413531813)) (node (lf 17114325151) (lf 9371873833230728282170) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 1157560356110778418) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243729007) (lf 8559964868217642598414) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1062952877965025444) (lf 9150485867354883948574) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 729121) (lf 135249326424076) (lf 729121) (lf 729121)) (node (lf 3375413) (lf 9224434964440348983310) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 4630814725) (lf 3391821) (lf 8560027923010472411158) (lf 4630814725)) (node (lf 855780697969049742) (lf 9371927861033094037534) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 42336231399437) (lf 10805755926) (lf 42336231399437) (lf 42336231399437)) (node (lf 1917158) (lf 107762206408726) (lf 1917158) (lf 1917158))) (node (node (lf 12080873624) (lf 7379454313390888255504) (lf 8560090975604278968346) (lf 12080873624)) (node (lf 65424633258007) (lf 9371864818334892130348) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948557) (lf 1157516373229092878) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695729) (lf 135253487173706) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684861581) (lf 6715371533333206204444) (lf 7748434242956652068902) (lf 12684861581)) (node (lf 1126004373065261234) (lf 9371909858729212428340) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 5973401685) (lf 801730902282879012) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 7453232280287582666764) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1035927981531660455) (lf 9298239962830412316700) (lf 9003074065242245660740) (lf 1035927981531660455)) (node (lf 1548465) (lf 9371873840927309676616) (lf 1548465) (lf 1548465)) (node (lf 8389369941) (lf 111061479833674) (lf 8389369941) (lf 8389369941)) (node (lf 1056889) (lf 8707601871202370748430) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1155085) (lf 3514795) (lf 9224173760060007530518) (lf 1155085)) (node (lf 16174686381) (lf 8855256902879259574312) (lf 16174686381) (lf 16174686381)) (node (lf 130305886871693) (lf 17248583748) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 129752707727386) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12282175639) (lf 9371873810140984098832) (lf 8707908122574102265882) (lf 12282175639)) (node (lf 135802505322663) (lf 7822239238048180518958) (lf 135802505322663) (lf 135802505322663)) (node (lf 14631485651) (lf 1107974028549603342) (lf 14631485651) (lf 14631485651)) (node (lf 65978550091828) (lf 16375513198) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 87421577519247) (lf 8043564128240474112028) (lf 8707908129171172032550) (lf 87421577519247)) (node (lf 12685107357) (lf 8855364996966898057270) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 909818394999078950) (lf 14564368537) (lf 14564368537)) (node (lf 140204578660539) (lf 8560172032700990390284) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8560118009301034123428) (lf 6862972508620426952734) (lf 1098989367538335818) (lf 8560118009301034123428)) (node (lf 41786274258948) (lf 9298140910026889052236) (lf 41786274258948) (lf 41786274258948)) (node (lf 6376087631) (lf 1126027460996972648) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 9002812826777043746830) (lf 3457297) (lf 3457297)))) (node (node (node (lf 918828892453732493) (lf 3375485) (lf 945838392502534166) (lf 918828892453732493)) (node (lf 1482805) (lf 7822347321140702724136) (lf 1482805) (lf 1482805)) (node (lf 5436465167) (lf 17248993398) (lf 5436465167) (lf 5436465167)) (node (lf 137454793089226) (lf 97867675353126) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 1269787) (lf 8043492068447412797464) (lf 7231925407792333471780) (lf 1269787)) (node (lf 8120639513) (lf 9298059828740921819182) (lf 8120639513) (lf 8120639513)) (node (lf 14832804051) (lf 82470754328598) (lf 14832804051) (lf 14832804051)) (node (lf 69277286588502) (lf 9002650696090946486284) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 1319069) (lf 7600896313666168111132) (lf 8707773027779420438578) (lf 1319069)) (node (lf 8523341879) (lf 9372062982216054931510) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 1157560355305472038) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658288700) (lf 1044912086746726412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7315234853) (lf 7600896314765679738910) (lf 9224435013918372233320) (lf 7315234853)) (node (lf 7047028805) (lf 8855401042256591503444) (lf 7047028805) (lf 7047028805)) (node (lf 17114587343) (lf 82472767504396) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9224281842053018107918) (lf 3408159) (lf 3408159)))) (node (node (node (lf 26939175854093) (lf 5829873768000938803216) (lf 8560027925209495666714) (lf 26939175854093)) (node (lf 12416622757) (lf 9372062974519473537064) (lf 12416622757) (lf 12416622757)) (node (lf 122059683872910) (lf 909815644810723340) (lf 122059683872910) (lf 122059683872910)) (node (lf 139104396091565) (lf 134152364916786) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 120409073901723) (lf 6198817663272125448220) (lf 945846089083928612) (lf 120409073901723)) (node (lf 4228341811) (lf 9371909855430677545006) (lf 4228341811) (lf 4228341811)) (node (lf 65427317907539) (lf 945844442769276954) (lf 65427317907539) (lf 65427317907539)) (node (lf 1117028512710705334) (lf 8559982881516640485388) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 12080971941) (lf 7896134290838605381660) (lf 9224471013028577312818) (lf 12080971941)) (node (lf 516129) (lf 9150548933142830039098) (lf 516129) (lf 516129)) (node (lf 138003676356763) (lf 945863684692525124) (lf 138003676356763) (lf 138003676356763)) (node (lf 69826975227967) (lf 6051225688587089690638) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8707709976289488437388) (lf 7896134291938117009438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42886054371338) (lf 9298276037806919712880) (lf 42886054371338) (lf 42886054371338)) (node (lf 1827037) (lf 90169483231246) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 9224470993237368012814) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1368215) (lf 3424597) (lf 9076536757075279380502) (lf 1368215)) (node (lf 3288719377) (lf 9372080983420424912926) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 10335821850) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135255501365414) (lf 129752439291926) (lf 135255501365414) (lf 135255501365414))) (node (node (lf 116560313417880) (lf 7600842263873569800208) (lf 7453367395972985421850) (lf 116560313417880)) (node (lf 93696104730989123407855638) (lf 9371873825534146887724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948497) (lf 909815644944941070) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 14093762642) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044242358287) (lf 7895963154052764991516) (lf 9002812839971183280166) (lf 17044242358287)) (node (lf 1126004372998078618) (lf 7379535399074901999670) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 1062939682818326564) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 747674511339733004) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112241189) (lf 6420223629252828135454) (lf 1126007667170328644) (lf 57727112241189)) (node (lf 1515681) (lf 9150548940839411433544) (lf 1515681) (lf 1515681)) (node (lf 8389369885) (lf 1157562556744679498) (lf 8389369885) (lf 8389369885)) (node (lf 2105593) (lf 9224110705267177717774) (lf 2105593) (lf 2105593)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 882787997719232534) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 7600896320263237877800) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 130306960629957) (lf 17248698450) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 137449289236506) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14429708439) (lf 9298122862643030704144) (lf 1062934181837635610) (lf 14429708439)) (node (lf 9076653869361651925158) (lf 9297978763947629002798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045651) (lf 1157509776696098838) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641074869) (lf 137455463252086) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122606218076303) (lf 6862999529118679597084) (lf 1098969576329035814) (lf 122606218076303)) (node (lf 16980091061) (lf 7896161326730020814902) (lf 16980091061) (lf 16980091061)) (node (lf 9150562459341049888920) (lf 1044926379994693665) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052860663316666) (lf 9224254819355742208012) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1044936280432255140) (lf 6862999530218191224862) (lf 9224480033421971603530) (lf 1044936280432255140)) (node (lf 116561924391109) (lf 9372081008709192351820) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523604055) (lf 1157560360003092588) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 8560172033800502018062) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863553039) (lf 3473789) (lf 1044917584304865302) (lf 43433863553039)) (node (lf 64325255864357) (lf 9298086847040151207976) (lf 64325255864357) (lf 64325255864357)) (node (lf 61029271330891) (lf 725157614727577612) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129722466349) (lf 127554489745446) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 50031738724379) (lf 7600842268271616311320) (lf 801730901007810596) (lf 50031738724379)) (node (lf 16711622839) (lf 7896134300734210031662) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771141) (lf 1157559254720086038) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204444672215) (lf 6567716507153875517452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29140078370853) (lf 8855274910680699322396) (lf 8560235103986494619698) (lf 29140078370853)) (node (lf 12819325111) (lf 9150485882748046737466) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357895706) (lf 1157532868319674418) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 1062926485256241164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 97318390243469) (lf 8855274911780210950174) (lf 1108019656671527022) (lf 97318390243469)) (node (lf 128107132035269) (lf 9298239993616737894484) (lf 128107132035269) (lf 128107132035269)) (node (lf 778333) (lf 97865930522636) (lf 778333) (lf 778333)) (node (lf 3424553) (lf 9002956941965119864846) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10035389090458612408332) (lf 7895909104260166680592) (lf 9076536759274302636058) (lf 10035389090458612408332)) (node (lf 16443220149) (lf 9297942734051098345516) (lf 16443220149) (lf 16443220149)) (node (lf 7583965263) (lf 1157554856002420748) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399415980) (lf 115461874925636) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 119859250954395) (lf 6715326497336932417564) (lf 1044925280886259748) (lf 119859250954395)) (node (lf 8254873651) (lf 9150666020136072118318) (lf 8254873651) (lf 8254873651)) (node (lf 7986667543) (lf 1062938033081122842) (lf 7986667543) (lf 7986667543)) (node (lf 66528440295513) (lf 6125057699778824273932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 29689901285415) (lf 7896161312436369653788) (lf 9076707919149887209540) (lf 29689901285415)) (node (lf 1056829) (lf 9371927876426256826426) (lf 1056829) (lf 1056829)) (node (lf 138003407790235) (lf 107759522054177) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186097745982) (lf 7453178238191565750286) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 61026184060967) (lf 7896161313535881281566) (lf 61026184060967) (lf 61026184060967)) (node (lf 129206509478091) (lf 88520082333708) (lf 129206509478091) (lf 129206509478091)) (node (lf 1826977) (lf 111060204470286) (lf 1826977) (lf 1826977)) (node (lf 3440955) (lf 6567734527049943171094) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 106507) (lf 3359063) (lf 747680008897871894) (lf 106507)) (node (lf 3288670225) (lf 7822203205952626606120) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 11141390374) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 137449020801046) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 47832447000599) (lf 9371765723749927010320) (lf 882790196742488090) (lf 47832447000599)) (node (lf 135802102669491) (lf 9298239971626505338924) (lf 135802102669491) (lf 135802102669491)) (node (lf 5772050515) (lf 1044923633766301710) (lf 5772050515) (lf 5772050515)) (node (lf 1153054011328954544) (lf 129757942218856) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 882796793812254758) (lf 52228882915343)) (node (lf 8389107771) (lf 8855274924974350483510) (lf 8389107771) (lf 8389107771)) (node (lf 5973286937) (lf 1157559255659610148) (lf 5973286937) (lf 5973286937)) (node (lf 69277555056698) (lf 7748434228663000907788) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 97318121824421) (lf 7822176178857304195102) (lf 945866979804856394) (lf 97318121824421)) (node (lf 2105505) (lf 9372026963314640552008) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 1157559258746617938) (lf 14832804045) (lf 14832804045)) (node (lf 3449251) (lf 747675610851360782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 95118293082253) (lf 3539313) (lf 7748542320551616135190) (lf 95118293082253)) (node (lf 3892740147) (lf 9371783751342576058408) (lf 3892740147) (lf 3892740147)) (node (lf 8707854109071898132676) (lf 17248878696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465800) (lf 111061680865316) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1253401) (lf 9372080975723843518480) (lf 1107970178648227866) (lf 1253401)) (node (lf 3825655849) (lf 8043618181331607306286) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429731908) (lf 1157522970835828758) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136355885252788) (lf 6124958620587021942796) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8191210140627843104910) (lf 7822239228152575868956) (lf 8560172053591711318066) (lf 8191210140627843104910)) (node (lf 9298010295745849426076) (lf 8043744286519220420662) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 51133398278171) (lf 1157554857747251238) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 9076707888363561631756) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959808011) (lf 7600878300367170224158) (lf 9224416987425234813010) (lf 3959808011)) (node (lf 14228750533) (lf 9298122896727891165262) (lf 14228750533) (lf 14228750533)) (node (lf 8523603999) (lf 141303753916526) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 9076680867865308987406) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10671497359) (lf 3383707) (lf 1107967979624972310) (lf 10671497359)) (node (lf 11363716799950966136868) (lf 9298113868637915480104) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 100949364644900102929465358) (lf 725164211797442572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 61579966644268) (lf 135251071254566) (lf 61579966644268) (lf 61579966644268))) (node (node (lf 50031738707979) (lf 8855337958876459368472) (lf 9076680879959936892964) (lf 50031738707979)) (node (lf 12416524441) (lf 9298086850338686091310) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 1157562553255018518) (lf 14832804037) (lf 14832804037)) (node (lf 136905775308983) (lf 8707538819708075819020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 28590255439909) (lf 7896107269240841109532) (lf 9224317890641246437426) (lf 28590255439909)) (node (lf 12819292319) (lf 8043708259921224646714) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 1157552659529269298) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 5682272792713718054926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 130304812884133) (lf 7600959365160463040542) (lf 130304812884133) (lf 130304812884133)) (node (lf 127557309112516) (lf 9150666042126304673878) (lf 127557309112516) (lf 127557309112516)) (node (lf 761945) (lf 127552744914956) (lf 761945) (lf 761945)) (node (lf 3457325) (lf 1044913186258354190) (lf 3457325) (lf 3457325)))) (node (node (node (lf 936836693155233932) (lf 6198817656675055681552) (lf 7748380193164053757978) (lf 936836693155233932)) (node (lf 31339772796967) (lf 8043618180232095678508) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 1107974028415385612) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 134153572876356) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 51129237069837) (lf 7600770212876601507868) (lf 9224434976534976888868) (lf 51129237069837)) (node (lf 103916399648923) (lf 9371765743541136310324) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804653068499) (lf 1157560354500165658) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950812216) (lf 7748371178268217606156) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100617059377319) (lf 8043744272225569259548) (lf 945863681269973060) (lf 100617059377319)) (node (lf 1056817) (lf 9298276008120105762874) (lf 1056817) (lf 1056817)) (node (lf 9224371956933029609626) (lf 1157559257807093828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578693311) (lf 9002704740385986658318) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 7449600047) (lf 9371900839435329765406) (lf 7449600047) (lf 7449600047)) (node (lf 119860593524939) (lf 141303619682337) (lf 119860593524939) (lf 119860593524939)) (node (lf 1810593) (lf 9530359822) (lf 1810593) (lf 1810593)) (node (lf 3440961) (lf 8707556839604143472662) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 81924) (lf 3457353) (lf 6125057705276382412822) (lf 81924)) (node (lf 104465417232550) (lf 8855419026968287068190) (lf 104465417232550) (lf 104465417232550)) (node (lf 44535388921925) (lf 9529729038) (lf 44535388921925) (lf 44535388921925)) (node (lf 1712289) (lf 90170020102166) (lf 1712289) (lf 1712289))) (node (node (lf 14295474329) (lf 7822131135164449013776) (lf 9076545766473557393434) (lf 14295474329)) (node (lf 65425170161715) (lf 8043699245025388494892) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948559) (lf 1157509776159227918) (lf 16174948559) (lf 16174948559)) (node (lf 69276682272814) (lf 129755928952906) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 12684861595) (lf 9150296715071022415900) (lf 9224471005331995918372) (lf 12684861595)) (node (lf 138001528610971) (lf 8855364995867386429492) (lf 138001528610971) (lf 138001528610971)) (node (lf 999917878962176150) (lf 747687706754334756) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775456441) (lf 9224110704167666089996) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15503532199) (lf 9150566931048665137180) (lf 9076843027138708570180) (lf 15503532199)) (node (lf 1564833) (lf 8855365006862502707272) (lf 1564833) (lf 1564833)) (node (lf 8389369947) (lf 1157552661139882058) (lf 8389369947) (lf 8389369947)) (node (lf 2105473) (lf 7231862345302922264590) (lf 2105473) (lf 2105473)))) (node (node (node (lf 221195) (lf 3440993) (lf 8707664925995200561174) (lf 221195)) (node (lf 16174686383) (lf 9371729708147047514152) (lf 16174686383) (lf 16174686383)) (node (lf 112713566560397) (lf 13153894433) (lf 112713566560397) (lf 112713566560397)) (node (lf 65977744687144) (lf 111061009776666) (lf 65977744687144) (lf 65977744687144))) (node (node (lf 10671562903) (lf 9298059812248247402512) (lf 8707809043382299934746) (lf 10671562903)) (node (lf 100617327796375) (lf 9371756733043346669614) (lf 100617327796375) (lf 100617327796375)) (node (lf 119861130461395) (lf 141296774529038) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 134156257230956) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550798358) (lf 7600842270470639566876) (lf 8707809049979369701414) (lf 86441664369572614550798358)) (node (lf 8389107741) (lf 9371864823832450269238) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 882796790993436705) (lf 14564384921) (lf 14564384921)) (node (lf 139105067163835) (lf 9224173754562449391628) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 128104984289445) (lf 6862963501421172195358) (lf 9224416983027188301898) (lf 128104984289445)) (node (lf 46734143692805) (lf 9371873843126332932172) (lf 46734143692805) (lf 46734143692805)) (node (lf 16980353181) (lf 141302814326888) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 8560090969007209201678) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112160656195725) (lf 3473785) (lf 9224281846451064619030) (lf 112160656195725)) (node (lf 12215287987) (lf 9298059825442386935848) (lf 12215287987) (lf 12215287987)) (node (lf 5436465227) (lf 16375881844) (lf 5436465227) (lf 5436465227)) (node (lf 16846266603) (lf 134151425392676) (lf 16846266603) (lf 16846266603))) (node (node (lf 14563877015) (lf 8043483061248158040088) (lf 747687705479266340) (lf 14563877015)) (node (lf 8120639541) (lf 7600959373956556062766) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 1044923634303172630) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511223) (lf 8559928838321111941132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270361) (lf 9371765730346996776988) (lf 9224254840246463135794) (lf 270361)) (node (lf 8523341883) (lf 9150666024534118629430) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 1098969576328445985) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366077) (lf 9002956940865608237068) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1417261) (lf 9371765731446508404766) (lf 1062977062791118952) (lf 1417261)) (node (lf 704584) (lf 9372026966613175435342) (lf 704584) (lf 704584)) (node (lf 14967038159) (lf 1126035157578367094) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 909805197436993550) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13892837519) (lf 3539327) (lf 7231862351899992031258) (lf 13892837519)) (node (lf 12148170917) (lf 9371909852132142661672) (lf 12148170917) (lf 12148170917)) (node (lf 114363102478478) (lf 801729253753634828) (lf 114363102478478) (lf 114363102478478)) (node (lf 139104127639725) (lf 127555295051826) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 102815008792731) (lf 9372026936926361485336) (lf 9224281854147646013476) (lf 102815008792731)) (node (lf 33539064487963) (lf 8855401021365870575662) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401683) (lf 882794047985975322) (lf 5973401683) (lf 5973401683)) (node (lf 1144050661371723990) (lf 6125012663782550487052) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 98967590600869) (lf 8043699236229295472668) (lf 9224434984231558283314) (lf 98967590600869)) (node (lf 516157) (lf 8043735281518988918842) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 1157562555134066738) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827243728991) (lf 9002686725987477143566) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1062946280693858444) (lf 9298059819944828796958) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033081294923) (lf 9298239996915272777818) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056849) (lf 137448349712396) (lf 1056849) (lf 1056849)) (node (lf 3391797) (lf 1098956382189502478) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1170973288927690757) (lf 3457357) (lf 8707601875600417259542) (lf 1170973288927690757)) (node (lf 104465350049934) (lf 9298239963929923944478) (lf 104465350049934) (lf 104465350049934)) (node (lf 59929625469003) (lf 17248206870) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577798375) (lf 111060741341206) (lf 16577798375) (lf 16577798375))) (node (node (lf 14228357272) (lf 7600815242275805528080) (lf 8707664928194223816730) (lf 14228357272)) (node (lf 65425170161703) (lf 7896134299634698403884) (lf 65425170161703) (lf 65425170161703)) (node (lf 14027432081) (lf 1157522970298957838) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991998988336) (lf 137452510462026) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 14832345229) (lf 6862945485923151052828) (lf 8560090982201348735014) (lf 14832345229)) (node (lf 9224227824150620029082) (lf 9371927873127721943092) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973401673) (lf 882795697723179044) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 7748380185467472363532) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1384489) (lf 9372026939125384740892) (lf 9076861041537218084932) (lf 1384489)) (node (lf 1548449) (lf 9298113886230101524552) (lf 1548449) (lf 1548449)) (node (lf 6241820701) (lf 141300801060938) (lf 6241820701) (lf 6241820701)) (node (lf 1056881) (lf 738668411596603406) (lf 1056881) (lf 1056881)))) (node (node (node (lf 15944059559941) (lf 3539297) (lf 7453367393773962166294) (lf 15944059559941)) (node (lf 11879653521) (lf 9297978760649094119464) (lf 11879653521) (lf 11879653521)) (node (lf 130306155323589) (lf 13557309514) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 10335666202) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14429659287) (lf 8855391997673941401616) (lf 1044919783328120858) (lf 14429659287)) (node (lf 135802505322647) (lf 7896026214343152943150) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 1157560353694859278) (lf 1744981) (lf 1744981)) (node (lf 68177573347380) (lf 16509747310) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 105014032031895) (lf 8855220867485170778140) (lf 1044926380397887526) (lf 105014032031895)) (node (lf 16980091067) (lf 9150512902146787754038) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 1157536166049300518) (lf 16711885001) (lf 16711885001)) (node (lf 138004481663163) (lf 882782500161093644) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1044931881915957412) (lf 7379481342685233922078) (lf 1107996566927294538) (lf 1044931881915957412)) (node (lf 46184320770052) (lf 9371927886321861476428) (lf 46184320770052) (lf 46184320770052)) (node (lf 8523604059) (lf 1157562558757945448) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 9224173755661961019406) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1171471) (lf 3391869) (lf 9002956946363166375958) (lf 1171471)) (node (lf 31339638579237) (lf 7896134297435675148328) (lf 31339638579237) (lf 31339638579237)) (node (lf 6375989323) (lf 16778535034) (lf 6375989323) (lf 6375989323)) (node (lf 1941613) (lf 107763280150566) (lf 1941613) (lf 1941613))) (node (node (lf 17044376608779) (lf 8855193843688383250456) (lf 7748434241857140441124) (lf 17044376608779)) (node (lf 12416639157) (lf 9371846805035894243374) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319301) (lf 88520753266710) (lf 134704470319301) (lf 134704470319301)) (node (lf 65978684325942) (lf 9076437672385918910476) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 1319065) (lf 7822257242551085383708) (lf 909824988646293554) (lf 1319065)) (node (lf 4228243487) (lf 9372080996614564446262) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 1125991177113255974) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672121417788) (lf 9003056020057410568204) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7315365933) (lf 7822257243650597011486) (lf 1126027458379628648) (lf 7315365933)) (node (lf 7047094345) (lf 9298122900026426048596) (lf 7047094345) (lf 7047094345)) (node (lf 14966972575) (lf 84671790792716) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 8560235084195285319694) (lf 3440927) (lf 3440927)))) (node (node (node (lf 44531361898509) (lf 6862891436130552741904) (lf 8707601877799440515098) (lf 44531361898509)) (node (lf 134702591025317) (lf 9372080988917983051816) (lf 134702591025317) (lf 134702591025317)) (node (lf 1712209) (lf 945844441829752844) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 135251876560946) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 102265185861787) (lf 6346391615862070296604) (lf 9002956954059747770404) (lf 102265185861787)) (node (lf 4228341787) (lf 8855419035764380090414) (lf 4228341787) (lf 4228341787)) (node (lf 7986667603) (lf 1157540563290570778) (lf 7986667603) (lf 7986667603)) (node (lf 1144050110474928310) (lf 8707556834106585333772) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 12081004709) (lf 8043708243428550230044) (lf 7748542345840383574084) (lf 12081004709)) (node (lf 499769) (lf 8855419042361449857082) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 1157552660737228868) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138711704186634747998) (lf 6125012664882062114830) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1433647) (lf 8855364983772758523934) (lf 1433647) (lf 1433647)) (node (lf 49483124137994) (lf 9372063014101892137072) (lf 49483124137994) (lf 49483124137994)) (node (lf 1827033) (lf 91268994875406) (lf 1827033) (lf 1827033)) (node (lf 3522871) (lf 9224480000436622770190) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 11141300366) (lf 3473749) (lf 7231871356900223533078) (lf 11141300366)) (node (lf 7583703087) (lf 6715398561528040243240) (lf 7583703087) (lf 7583703087)) (node (lf 100344237589254090412032012) (lf 11007172644) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 10067230742) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 7895990169053459496976) (lf 7748515301152875118618) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 8855419034664868462636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728595) (lf 1157536164438687758) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 134154512400466) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696870935) (lf 8043537106642709839900) (lf 9224173768856100552742) (lf 34636696870935)) (node (lf 4094124085) (lf 7600896327959819272246) (lf 4094124085) (lf 4094124085)) (node (lf 8120901717) (lf 1157554857613033508) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 9076545758776975998988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 57727649128485) (lf 6862945487022662680606) (lf 9224471022924181962820) (lf 57727649128485)) (node (lf 2105529) (lf 9298122893429356281928) (lf 2105529) (lf 2105529)) (node (lf 14832853205) (lf 1157552661676752978) (lf 14832853205) (lf 14832853205)) (node (lf 2105585) (lf 7231871352502177021966) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 9002893895968383074326) (lf 42334217707533)) (node (lf 1466419) (lf 8043618178033072422952) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 15570108449) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 91270471270436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 118209782210711) (lf 9298239956233342550032) (lf 9003074042152501477402) (lf 118209782210711)) (node (lf 9076653869361651925142) (lf 9371765740242601426990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 738678859641421846) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664330421) (lf 5534662810227242549260) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 122608365592731) (lf 8043591149838238384156) (lf 1107976775717994534) (lf 122608365592731)) (node (lf 12684992669) (lf 8855392018564662329398) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1044926381672955942) (lf 1794139) (lf 1794139)) (node (lf 1135045110511911098) (lf 7748542315054057996300) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 3959808045) (lf 8043591150937750011934) (lf 8707908153360427843666) (lf 3959808045)) (node (lf 116561924391109) (lf 8855392031758801862734) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376054815) (lf 1126029660020228204) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 8707745986390446866446) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43433863667727) (lf 3506557) (lf 9076843001849941131286) (lf 43433863667727)) (node (lf 64325524299813) (lf 9371873823335123632168) (lf 64325524299813) (lf 64325524299813)) (node (lf 61028197556239) (lf 639588121557712908) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 129753513033766) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 32437673615371) (lf 9371765728147973521432) (lf 9002812838871671652388) (lf 32437673615371)) (node (lf 12416622761) (lf 8043708253324154880046) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 1107967979624341526) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672183) (lf 7231799293808627335180) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 24741763391493) (lf 9150422815860589019164) (lf 8707809056576439468082) (lf 24741763391493)) (node (lf 12819325103) (lf 9371846811632964010042) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 1157536166854606898) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 9076861010750892507148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 130304007577765) (lf 9150422816960100646942) (lf 1126034055449444462) (lf 130304007577765)) (node (lf 128107668906181) (lf 9372026969911710318676) (lf 128107668906181) (lf 128107668906181)) (node (lf 778329) (lf 107761535320076) (lf 778329) (lf 778329)) (node (lf 3457321) (lf 9076743918260092289038) (lf 3457321) (lf 3457321)))) (node (node (node (lf 97316511015053) (lf 8043483056850111528976) (lf 9224110711864247484442) (lf 97316511015053)) (node (lf 16443154597) (lf 9371729710346070769708) (lf 16443154597) (lf 16443154597)) (node (lf 5436465169) (lf 88520082178060) (lf 5436465169) (lf 5436465169)) (node (lf 1080994218401956012) (lf 127556503011396) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 119859250970779) (lf 6862900449926877265948) (lf 9224416962136467374116) (lf 119859250970779)) (node (lf 67623924949019) (lf 9298239972726016966702) (lf 67623924949019) (lf 67623924949019)) (node (lf 103367511432038939215151126) (lf 1157554856941944858) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 6567779557548658819084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3087335463) (lf 8043735265026314502172) (lf 9224281871739832057924) (lf 3087335463)) (node (lf 466993) (lf 9150666026733141884986) (lf 466993) (lf 466993)) (node (lf 9224371956933029675210) (lf 107762944950340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138711701987074490430) (lf 7748326143371455447054) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4228243495) (lf 8043735266125826129950) (lf 4228243495) (lf 4228243495)) (node (lf 129207314784459) (lf 141300800765985) (lf 129207314784459) (lf 129207314784459)) (node (lf 1810649) (lf 115458251046926) (lf 1810649) (lf 1810649)) (node (lf 3522875) (lf 7231817313704694988822) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 5033271307) (lf 3359067) (lf 7231925400095752077334) (lf 5033271307)) (node (lf 7583703081) (lf 7895990182247599030312) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 17248337958) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 90170288537626) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 47832447049751) (lf 8043618164838932889616) (lf 9002893898167406329882) (lf 47832447049751)) (node (lf 135802102669479) (lf 9372026947921477763116) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040485971) (lf 1157552657113350158) (lf 6040485971) (lf 6040485971)) (node (lf 9445818463007429755056) (lf 15570157672) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52231030431771) (lf 7527046286976412385308) (lf 9076680881059448520742) (lf 52231030431771)) (node (lf 4094074909) (lf 9150422830154240180278) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 1157560355171254308) (lf 8120901657) (lf 8120901657)) (node (lf 68177976049722) (lf 8707664920497642422284) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 101716168335525) (lf 7895963155152276619294) (lf 9076743951245441122378) (lf 101716168335525)) (node (lf 9445588753034933305504) (lf 9298276015816687157320) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 1157560358258262098) (lf 16980353237) (lf 16980353237)) (node (lf 3482023) (lf 9076545759876487626766) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112710479126669) (lf 3375481) (lf 8707773012386257649686) (lf 112710479126669)) (node (lf 3892756531) (lf 7527172394363048755240) (lf 3892756531) (lf 3892756531)) (node (lf 8117504253868195217548) (lf 15839010924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621465768) (lf 115459727441956) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10330573028833030774806) (lf 5829873772398985314328) (lf 6567788577942053109796) (lf 10330573028833030774806)) (node (lf 3825655833) (lf 8855274920576303972398) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 882794047717539862) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138554908508340) (lf 6567680478356856487948) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 8191210140627843072142) (lf 7896026204447548293148) (lf 8707746006181656166450) (lf 8191210140627843072142)) (node (lf 1564735) (lf 8855401025763917086774) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 91266847391777) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727732084797) (lf 9224281840953506480140) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3892690988) (lf 7822239229252087496734) (lf 9076861049233799479378) (lf 3892690988)) (node (lf 5839118409) (lf 9371909873022863589454) (lf 5839118409) (lf 5839118409)) (node (lf 14967070935) (lf 137449758998638) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 9224254820455253835790) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11745239183) (lf 3408255) (lf 9224470997635414523926) (lf 11745239183)) (node (lf 101716973740197) (lf 9371900844932887904296) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858300559) (lf 1157509776025010188) (lf 114912858300559) (lf 114912858300559)) (node (lf 68177036410924) (lf 137450094542886) (lf 68177036410924) (lf 68177036410924))) (node (node (lf 261225272941174794) (lf 9298059816646293913624) (lf 9224254832549881741348) (lf 261225272941174794)) (node (lf 16711622825) (lf 9371873826633658515502) (lf 16711622825) (lf 16711622825)) (node (lf 16443482325) (lf 738678859909857306) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323415) (lf 9002686724887965515788) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 24191940468740) (lf 8043681221830785957916) (lf 8707908135768241799218) (lf 24191940468740)) (node (lf 17114325175) (lf 8855364999165921312826) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 1157554858552557618) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 6567716508253387145230) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 130303739076749) (lf 7896107270340352737310) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557845983428) (lf 9298239994716249522262) (lf 127557845983428) (lf 127557845983428)) (node (lf 761937) (lf 129751768203276) (lf 761937) (lf 761937)) (node (lf 3359023) (lf 9076842997451894620174) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7674638256168252850316) (lf 6346391609265000529936) (lf 8560036932408750424090) (lf 7674638256168252850316)) (node (lf 65424767508531) (lf 7527172396562072010796) (lf 65424767508531) (lf 65424767508531)) (node (lf 5436416017) (lf 1125988426924900364) (lf 5436416017) (lf 5436416017)) (node (lf 69826572574767) (lf 135253084520516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10478164998020239958042) (lf 7822131141761518780444) (lf 1098968476817408036) (lf 10478164998020239958042)) (node (lf 138001394393267) (lf 8043618184630142189620) (lf 138001394393267) (lf 138001394393267)) (node (lf 122609976631447) (lf 1125988427864424474) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445145505848) (lf 8560027917512914272268) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11745435815) (lf 8855401011470265925660) (lf 9002956971651933814852) (lf 11745435815)) (node (lf 96718788214909369626001440) (lf 9372062984415078187066) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 9224362949183415074970) (lf 1126007669787672644) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118619838) (lf 9076491716680959082510) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 7449468943) (lf 8043744273325080887326) (lf 7449468943) (lf 7449468943)) (node (lf 128656686547147) (lf 141303753916449) (lf 128656686547147) (lf 128656686547147)) (node (lf 1777873) (lf 134149948997646) (lf 1777873) (lf 1777873)) (node (lf 3473729) (lf 693636813369327638) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 2483134469) (lf 3490121) (lf 7231862349700968775702) (lf 2483134469)) (node (lf 96768768655502) (lf 9150566932148176764958) (lf 96768768655502) (lf 96768768655502)) (node (lf 59928820162635) (lf 10805690382) (lf 59928820162635) (lf 59928820162635)) (node (lf 9445732885817342951584) (lf 91269531746326) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295670937) (lf 7895918111459421437968) (lf 7231925402294775332890) (lf 14295670937)) (node (lf 30239992635415) (lf 9150503889449974857772) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448465) (lf 738678859104550926) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 13556891722) (lf 1974385) (lf 1974385))) (node (node (lf 14832345243) (lf 9297870667660967264284) (lf 9224480012531250675748) (lf 14832345243)) (node (lf 138001260109979) (lf 9371873829932193398836) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076798002144061571222) (lf 1157516374705487908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641238745) (lf 6567788564747913576460) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282355879) (lf 9298140883638609985564) (lf 9224416979728653418564) (lf 12282355879)) (node (lf 2105535) (lf 9150512912042392404040) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 1062960573539254346) (lf 6241869853) (lf 6241869853)) (node (lf 1056895) (lf 7748371179367729233934) (lf 1056895) (lf 1056895)))) (node (node (node (lf 5033385995) (lf 3473761) (lf 801723204426416150) (lf 5033385995)) (node (lf 11879686313) (lf 7379517376979811090472) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629963) (lf 13154656324) (lf 130306960629963) (lf 130306960629963)) (node (lf 136905372803303) (lf 115459056353306) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 100615985504407) (lf 9371864802941729341456) (lf 945840591525789722) (lf 100615985504407)) (node (lf 135801968418983) (lf 6863008546213539004462) (lf 135801968418983) (lf 135801968418983)) (node (lf 14363033811) (lf 1157559254183215118) (lf 14363033811) (lf 14363033811)) (node (lf 68177774944340) (lf 135255768875116) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 86441664369572614550798350) (lf 7822203199355556839452) (lf 945847188595556390) (lf 86441664369572614550798350)) (node (lf 12685107381) (lf 7822347328837284118582) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 882796797234806822) (lf 14564368585) (lf 14564368585)) (node (lf 139105067032763) (lf 7453367388276404027404) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128105521160357) (lf 7527046288075924013086) (lf 9076861044835752968266) (lf 128105521160357)) (node (lf 46734412128261) (lf 9371900864724097204300) (lf 46734412128261) (lf 46734412128261)) (node (lf 1826911) (lf 1157559260223012968) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 8707664921597154050062) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112161729937549) (lf 3506553) (lf 8560235088593331830806) (lf 112161729937549)) (node (lf 12483723443) (lf 9371846801737359360040) (lf 12483723443) (lf 12483723443)) (node (lf 61028331806795) (lf 17248977012) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906726091) (lf 135250937036836) (lf 15906726091) (lf 15906726091))) (node (node (lf 14564139161) (lf 8855139800492854706200) (lf 9076545771971115532324) (lf 14564139161)) (node (lf 3825541145) (lf 8855337970971087274030) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1157552657650221078) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 8707502790911056789516) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 270353) (lf 7379535384781250838556) (lf 7748542335944778924082) (lf 270353)) (node (lf 4228309039) (lf 9298239977124063477814) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 1157559255793827878) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419804) (lf 9224317869750525509644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7315267629) (lf 7379535385880762466334) (lf 9003074085033454960744) (lf 7315267629)) (node (lf 704590) (lf 9372062995410194464846) (lf 704590) (lf 704590)) (node (lf 17114587351) (lf 1157562559697469558) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 9002920913168100835342) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13892968591) (lf 6715299469142098378768) (lf 7453223280784909303834) (lf 13892968591)) (node (lf 134702322573477) (lf 9298239969427482083368) (lf 134702322573477) (lf 134702322573477)) (node (lf 999913480378728590) (lf 882794047046451212) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 130307900154029) (lf 129754318340146) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 120407194837147) (lf 9372062965723380514840) (lf 8560235096289913225252) (lf 120407194837147)) (node (lf 4094124059) (lf 9150548926545760272430) (lf 4094124059) (lf 4094124059)) (node (lf 65426915254355) (lf 1157532866709061658) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371723958) (lf 6567734521552385032204) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 98967590600869) (lf 9371864809538799108124) (lf 1098976173398802482) (lf 98967590600869)) (node (lf 516153) (lf 8043744288718243676218) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 909834887673495620) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827243728959) (lf 9076473702282449567758) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1062952877965025420) (lf 8043699237328807100446) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 43435877294091) (lf 9372026973210245202010) (lf 43435877294091) (lf 43435877294091)) (node (lf 663585) (lf 82472901722126) (lf 663585) (lf 663585)) (node (lf 3424565) (lf 1107963581578461198) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1237135) (lf 3359055) (lf 738672809643114518) (lf 1237135)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 10335035418) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638257831) (lf 115458787917846) (lf 15638257831) (lf 15638257831))) (node (node (lf 14228553880) (lf 6862963493724590800912) (lf 801725403449671706) (lf 14228553880)) (node (lf 65424633159703) (lf 8855364991469339918380) (lf 65424633159703) (lf 65424633159703)) (node (lf 16174948553) (lf 882794047180668942) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991730552880) (lf 127557442535506) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 8117414157133615939724) (lf 7600815248872875294748) (lf 8707664934791293583398) (lf 8117414157133615939724)) (node (lf 1126004373065261210) (lf 9372026952319524274228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 1157536165915082788) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 8560036924712169029644) (lf 2056315) (lf 2056315))) (node (node (lf 26940786663461) (lf 9372062967922403770396) (lf 9224434994127162933316) (lf 26940786663461)) (node (lf 2105533) (lf 9371900862525073948744) (lf 2105533) (lf 2105533)) (node (lf 8389369933) (lf 1157559258209747018) (lf 8389369933) (lf 8389369933)) (node (lf 2105599) (lf 9002749776382260445198) (lf 2105599) (lf 2105599)))) (node (node (node (lf 24740152582149) (lf 3375473) (lf 7748515298953851863062) (lf 24740152582149)) (node (lf 16174686377) (lf 9371765736944066543656) (lf 16174686377) (lf 16174686377)) (node (lf 114912724033677) (lf 17248632906) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 134150754304026) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 118209782161559) (lf 9298113855443775946768) (lf 9076843004048964386842) (lf 118209782161559)) (node (lf 135801968320663) (lf 8855256906177794457646) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 1157562552718147598) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028053) (lf 16778215534) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 122606218076311) (lf 9297942725255005323292) (lf 1062940778907402278) (lf 122606218076311)) (node (lf 12685058221) (lf 9298086854736732602422) (lf 12685058221) (lf 12685058221)) (node (lf 14564270233) (lf 945847192018108454) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663447770) (lf 9002893890470824935436) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 1044936279962468516) (lf 7600842271570151194654) (lf 9076897073632771997770) (lf 1044936279962468516)) (node (lf 46184589205508) (lf 9372026965513663807564) (lf 46184589205508) (lf 46184589205508)) (node (lf 6376087583) (lf 141303082762348) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 7453367389375915655182) (lf 3522833) (lf 3522833)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 9076743922658138800150) (lf 25840603766799)) (node (lf 64325524299827) (lf 8855364989270316662824) (lf 64325524299827) (lf 64325524299827)) (node (lf 7449731147) (lf 17249026170) (lf 7449731147) (lf 7449731147)) (node (lf 68727060930637) (lf 111061815083046) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 32437673631771) (lf 9297915701458217795608) (lf 8560090981101837107236) (lf 32437673631771)) (node (lf 12416639145) (lf 9298077843139431333934) (lf 12416639145) (lf 12416639145)) (node (lf 14295916741) (lf 141297311399958) (lf 14295916741) (lf 14295916741)) (node (lf 69277219209270) (lf 9224011624975863758860) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1319057) (lf 7896044218846057807900) (lf 9002920932959310135346) (lf 1319057)) (node (lf 8523341871) (lf 8043681238323460374586) (lf 8523341871) (lf 8523341871)) (node (lf 104575551798932480008470554) (lf 1157562554328760358) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792886373586534460) (lf 9076842996352382992396) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7315234829) (lf 7896044219945569435678) (lf 1108015258624966764) (lf 7315234829)) (node (lf 7047159881) (lf 9371909876321398472788) (lf 7047159881) (lf 7047159881)) (node (lf 17114587295) (lf 90169349013516) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 8707809036785230168078) (lf 3490079) (lf 3490079)))) (node (node (node (lf 82209907429036952849072140) (lf 7600761199080276983824) (lf 738675008666370074) (lf 82209907429036952849072140)) (node (lf 16443187381) (lf 7600842279266732589100) (lf 16443187381) (lf 16443187381)) (node (lf 5436465229) (lf 1157540562351046668) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 137450899849266) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119857371906203) (lf 6420178592157042720796) (lf 9076743930354720194596) (lf 119857371906203)) (node (lf 8254906427) (lf 9298140893534214635566) (lf 8254906427) (lf 8254906427)) (node (lf 5839151127) (lf 1044923634571608090) (lf 5839151127) (lf 5839151127)) (node (lf 2039929) (lf 693631315811188748) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 8855364982673246896156) (lf 909834884250943556) (lf 1368103)) (node (lf 499761) (lf 9150566947541339553850) (lf 499761) (lf 499761)) (node (lf 120410684874907) (lf 1062957275004371012) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634747966) (lf 6567734522651896659982) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 3288719399) (lf 9298086841542593069086) (lf 3288719399) (lf 3288719399)) (node (lf 49483258355722) (lf 9372081028500401651824) (lf 49483258355722) (lf 49483258355722)) (node (lf 1827025) (lf 97866064740366) (lf 1827025) (lf 1827025)) (node (lf 3359035) (lf 6051225692985136201750) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1006739467) (lf 3490133) (lf 7748380190965030502422) (lf 1006739467)) (node (lf 3288702993) (lf 6862972514117985091624) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 11006910500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 134150485868566) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 30238650343447) (lf 9371756716550672252944) (lf 8560172040397571784730) (lf 30238650343447)) (node (lf 101717107957927) (lf 9298140892434703007788) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033618231379) (lf 945844441963970574) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011597586640) (lf 135254024044626) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 52228882915351) (lf 9297915703657241051164) (lf 8560172046994641551398) (lf 52228882915351)) (node (lf 4094124077) (lf 7896044233139708969014) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 90167335747617) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 7231925394598193938444) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10920940896786848227366) (lf 7379454321087469649950) (lf 8560235117180634153034) (lf 10920940896786848227366)) (node (lf 1450145) (lf 9150666034429723279432) (lf 1450145) (lf 1450145)) (node (lf 14832853197) (lf 1157554860700041298) (lf 14832853197) (lf 14832853197)) (node (lf 3391749) (lf 7748380186566983991310) (lf 3391749) (lf 3391749)))) (node (node (node (lf 42334217805837) (lf 3482023) (lf 9076680872263355498518) (lf 42334217805837)) (node (lf 32439284441139) (lf 8855274917277769089064) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886822541) (lf 15570575464) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 97867541135396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14429905047) (lf 9372026932528314974224) (lf 9224434971037418749978) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 7527109347266800336942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 1157516373765963798) (lf 64327403610181) (lf 64327403610181)) (node (lf 138555110105300) (lf 5682236762817187397644) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 7010483411371519295630) (lf 6863008536317934354460) (lf 7453367409167124955186) (lf 7010483411371519295630)) (node (lf 16980091053) (lf 9298113876334496874550) (lf 16980091053) (lf 16980091053)) (node (lf 51133398278219) (lf 1157552658723962918) (lf 51133398278219) (lf 51133398278219)) (node (lf 1144052309766652090) (lf 8560199054298754662412) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 3154485259) (lf 6863008537417445982238) (lf 1044950569653698642) (lf 3154485259)) (node (lf 13691846853) (lf 8855401038958056620110) (lf 13691846853) (lf 13691846853)) (node (lf 8523604047) (lf 1157562559026380908) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 882783599672721422) (lf 3473689) (lf 3473689)))) (node (node (node (lf 351306060776202250) (lf 3539325) (lf 1062931982814380054) (lf 351306060776202250)) (node (lf 11363464596172608782372) (lf 7896161319033439420456) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7449862223) (lf 1157503178955145228) (lf 7449862223) (lf 7449862223)) (node (lf 68177238007884) (lf 11140972582) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 50029859659787) (lf 8043618169236979400728) (lf 9224173767756588924964) (lf 50029859659787)) (node (lf 12416622745) (lf 8855364992568851546158) (lf 12416622745) (lf 12416622745)) (node (lf 16443449557) (lf 1107974029086474262) (lf 16443449557) (lf 16443449557)) (node (lf 136905775440087) (lf 7453160222693544607756) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139809902597) (lf 9297996768450533867548) (lf 945853785665323058) (lf 29139809902597)) (node (lf 12819325087) (lf 8043699252721969889338) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 1157540564901183538) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 1107962482066833420) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 130304007577741) (lf 9297996769550045495326) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044953874766045380) (lf 9372062998708729348180) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 778321) (lf 111060070252556) (lf 778321) (lf 778321)) (node (lf 3506473) (lf 9224317870850037137422) (lf 3506473) (lf 3506473)))) (node (node (node (lf 114908697059469) (lf 8855139796094808195088) (lf 6567788572444494970906) (lf 114908697059469)) (node (lf 9002857885867424759972) (lf 9371765739143089799212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 141296640311308) (lf 7583965261) (lf 7583965261)) (node (lf 1135037413930401964) (lf 129755526299716) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1286173) (lf 7379409283991684235292) (lf 1062939679395774500) (lf 1286173)) (node (lf 8254873627) (lf 9372062977818008420398) (lf 8254873627) (lf 8254873627)) (node (lf 135804250415315) (lf 141297579835418) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077785) (lf 7231862344203410636812) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3624206375) (lf 8855392004271011168284) (lf 8560235113882099269700) (lf 3624206375)) (node (lf 1056825) (lf 9298239979323086733370) (lf 1056825) (lf 1056825)) (node (lf 8191345281055680184474) (lf 141300398407748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889951) (lf 8559982882616152113166) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3154436111) (lf 8855392005370522796062) (lf 3154436111) (lf 3154436111)) (node (lf 129207314800843) (lf 141302814277665) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810641) (lf 127552879132686) (lf 1810641) (lf 1810641)) (node (lf 3375425) (lf 7748326147769501958166) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1812062219) (lf 3539291) (lf 7453286328980669349910) (lf 1812062219)) (node (lf 7583703057) (lf 8855220874082240544808) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082829) (lf 11945787425) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978214719560) (lf 91269800181786) (lf 65978214719560) (lf 65978214719560))) (node (node (lf 47281013456919) (lf 7600959357463881646096) (lf 9076680874462378754074) (lf 47281013456919)) (node (lf 105015642841255) (lf 9372062976718496792620) (lf 105015642841255) (lf 105015642841255)) (node (lf 6040502355) (lf 1157554856136638478) (lf 6040502355) (lf 6040502355)) (node (lf 2007157) (lf 134155988795496) (lf 2007157) (lf 2007157))) (node (node (lf 34636696838159) (lf 8043555121041219354652) (lf 9224254833649393369126) (lf 34636696838159)) (node (lf 8389107765) (lf 9371783759039157452854) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 1125990077601628196) (lf 14564384981) (lf 14564384981)) (node (lf 69277487677498) (lf 801717706868277260) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 128104447402149) (lf 8043537107742221467678) (lf 9224317903835385970762) (lf 128104447402149)) (node (lf 1613893) (lf 9372062992111659581512) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 1126015366369067090) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 7231925395697705566222) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 909809595483504662) (lf 112711552868493)) (node (lf 102816619602099) (lf 7600959370658021179432) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707854109071898132620) (lf 17248911468) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080992019110232232) (lf 127554355527716) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10330573028833030774806) (lf 6715317487938654404632) (lf 7231871364596804927524) (lf 10330573028833030774806)) (node (lf 8120639543) (lf 9150422825756193669166) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 909815645481811990) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135043461982617780) (lf 7231763265011608305676) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1318945) (lf 8043600157037493141532) (lf 882803390882021426) (lf 1318945)) (node (lf 4228341815) (lf 9298122883533751631926) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 91270270533670) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 8560235083095773691916) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3087368202) (lf 7896026205547059920926) (lf 9224435001823744327762) (lf 3087368202)) (node (lf 5772001352) (lf 9371927887421373104206) (lf 5772001352) (lf 5772001352)) (node (lf 14967070927) (lf 141304022384750) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 7748542316153569624078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13892722831) (lf 3441023) (lf 9224480004834669281302) (lf 13892722831)) (node (lf 12416622771) (lf 8855401018067335692328) (lf 12416622771) (lf 12416622771)) (node (lf 122609439694991) (lf 738678858970333196) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057873101) (lf 107764085456946) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 405340461017030666) (lf 9371846792941266337816) (lf 7748542328248197529636) (lf 405340461017030666)) (node (lf 16711622809) (lf 8855392014166615818286) (lf 16711622809) (lf 16711622809)) (node (lf 16443416773) (lf 747682203089248282) (lf 16443416773) (lf 16443416773)) (node (lf 140204310323383) (lf 9076473701182937939980) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 28589986979844) (lf 8855337961075482624028) (lf 1044932977467654194) (lf 28589986979844)) (node (lf 12819226783) (lf 9150512904345811009594) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 141299190448178) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445872510601273245884) (lf 7231799294908138962958) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 130304812884109) (lf 8043681222930297585694) (lf 130304812884109) (lf 130304812884109)) (node (lf 127557846040777) (lf 9372026971011221946454) (lf 127557846040777) (lf 127557846040777)) (node (lf 729169) (lf 9396142092) (lf 729169) (lf 729169)) (node (lf 3457327) (lf 9224416950041839468558) (lf 3457327) (lf 3457327)))) (node (node (node (lf 936845490254913678) (lf 6862900443329807499280) (lf 8707610884998695272474) (lf 936845490254913678)) (node (lf 65424767508519) (lf 9150485875051465343020) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965201) (lf 1157562552583929868) (lf 7583965201) (lf 7583965201)) (node (lf 62129856700463) (lf 137452107808836) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 85837127663781805736280076) (lf 7895918118056491204636) (lf 1107975676206366756) (lf 85837127663781805736280076)) (node (lf 138001394393243) (lf 7527172400960118521908) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164759) (lf 1157562553523453978) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955257345633878072) (lf 8707601870102859120652) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005338443943) (lf 9298122869240100470812) (lf 9076743947946906239044) (lf 127005338443943)) (node (lf 1564861) (lf 8855355999663247949896) (lf 1564861) (lf 1564861)) (node (lf 9224371956382669815962) (lf 1157562556342026308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 9224065669270903930894) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 61026049777679) (lf 8855401012569777553438) (lf 61026049777679) (lf 61026049777679)) (node (lf 128657491853515) (lf 137449759055994) (lf 128657491853515) (lf 128657491853515)) (node (lf 2105561) (lf 135249460641806) (lf 2105561) (lf 2105561)) (node (lf 3506497) (lf 9002704744784033169430) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 4630618117) (lf 3539273) (lf 7748371183765775745046) (lf 4630618117)) (node (lf 104465417232526) (lf 9298140884738121613342) (lf 104465417232526) (lf 104465417232526)) (node (lf 59928551710789) (lf 17248141326) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925351) (lf 97866601611286) (lf 1925351) (lf 1925351))) (node (node (lf 14295670941) (lf 8043492064049366286352) (lf 7748434236359582302234) (lf 14295670941)) (node (lf 65424633258023) (lf 9298077842039919706156) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 747686058359308302) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 134153975529546) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572230797) (lf 9371657643955939688476) (lf 7231925408891845099558) (lf 121506572230797)) (node (lf 855787295844221082) (lf 9371900851529957670964) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1108007568621101206) (lf 801730896981164065) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854497302812229816) (lf 7231871351402665394188) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 127005875364007) (lf 9371927859933582409756) (lf 1062957271581818948) (lf 127005875364007)) (node (lf 1548473) (lf 9298086864632337252424) (lf 1548473) (lf 1548473)) (node (lf 6241820749) (lf 1157554860163170378) (lf 6241820749) (lf 6241820749)) (node (lf 1056893) (lf 8560027918612425900046) (lf 1056893) (lf 1056893)))) (node (node (node (lf 614411) (lf 3490145) (lf 9002812831175090257942) (lf 614411)) (node (lf 11879686289) (lf 7822239234749645635624) (lf 11879686289) (lf 11879686289)) (node (lf 121509793849485) (lf 13154394180) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789404873) (lf 127553684439066) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 118208171548823) (lf 9298086833846011674640) (lf 9224317877447106904090) (lf 118208171548823)) (node (lf 135801968418967) (lf 7600878309163263246382) (lf 135801968418967) (lf 135801968418967)) (node (lf 14631469267) (lf 1107963581577830414) (lf 14631469267) (lf 14631469267)) (node (lf 68177774944308) (lf 137454792163436) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 86441664369572614550765582) (lf 7895990175650529263644) (lf 9076743931454231822374) (lf 86441664369572614550765582)) (node (lf 12685107373) (lf 7896134305132256542774) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 1157532867514368038) (lf 16711885013) (lf 16711885013)) (node (lf 140204578791611) (lf 7748515293456293724172) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 828759099802173604) (lf 8043555122140730982430) (lf 9224434997425697816650) (lf 828759099802173604)) (node (lf 46184589230149) (lf 8855419052257054507084) (lf 46184589230149) (lf 46184589230149)) (node (lf 6376087639) (lf 1157560359734657128) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 801718806379905038) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112161730035853) (lf 3539321) (lf 8707809041183276679190) (lf 112161730035853)) (node (lf 12483739827) (lf 9371864816135868874792) (lf 12483739827) (lf 12483739827)) (node (lf 7449747535) (lf 16510099574) (lf 7449747535) (lf 7449747535)) (node (lf 16846250187) (lf 137449960325156) (lf 16846250187) (lf 16846250187))) (node (node (lf 972878685320454294) (lf 6862900447727854010392) (lf 9224119724561060380708) (lf 972878685320454294)) (node (lf 8120639529) (lf 9150485876150976970798) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 1062938032812687382) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975031351) (lf 639588120282644492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319071) (lf 7527109337371195686940) (lf 8560199075189475590194) (lf 1319071)) (node (lf 4228309023) (lf 9372026953419035902006) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 1107976778603741222) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419772) (lf 8707908114877520871436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3020201997) (lf 7527109338470707314718) (lf 9076861061328427384936) (lf 3020201997)) (node (lf 1646665) (lf 9372081009808703979598) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 78074720927756) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 9076707889463073259534) (lf 3359007) (lf 3359007)))) (node (node (node (lf 927837191354318991) (lf 7895891089861657165840) (lf 7748371185964799000602) (lf 927837191354318991)) (node (lf 16443154611) (lf 9372026945722454507560) (lf 16443154611) (lf 16443154611)) (node (lf 122059751022734) (lf 1157532865769537548) (lf 122059751022734) (lf 122059751022734)) (node (lf 139104396091597) (lf 11946278962) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120409073885339) (lf 9372080980121890029592) (lf 8707809048879858073636) (lf 120409073885339)) (node (lf 67624059232283) (lf 9298122879135705120814) (lf 67624059232283) (lf 67624059232283)) (node (lf 6376054867) (lf 1157536165243994138) (lf 6376054867) (lf 6376054867)) (node (lf 1144050661371592886) (lf 7231817308207136849932) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 11544101029) (lf 7822347314543632957468) (lf 1125997771565678642) (lf 11544101029)) (node (lf 516145) (lf 8855401027962940342330) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 1157536168062566468) (lf 122610245001371) (lf 122610245001371)) (node (lf 69826975227999) (lf 9224047654872394416142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1062952877763625100) (lf 9371864810638310735902) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 50033081278475) (lf 9372063002007264231514) (lf 50033081278475) (lf 50033081278475)) (node (lf 106390194915959185433296928) (lf 84671925010446) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359031) (lf 9076897040647423164430) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1368207) (lf 3391829) (lf 9002749780780306956310) (lf 1368207)) (node (lf 3288719401) (lf 9372062969021915398174) (lf 3288719401) (lf 3288719401)) (node (lf 59928551661581) (lf 10805788698) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 127553416003606) (lf 16577781927) (lf 16577781927))) (node (node (lf 14228553884) (lf 7379481334988652527632) (lf 9224173762259030786074) (lf 14228553884)) (node (lf 93694038668630720082395158) (lf 9298086849239174463532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14027399313) (lf 1157532865903755278) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 129756465823826) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1302559) (lf 7822176177757792567324) (lf 801732000519438374) (lf 1302559)) (node (lf 1126003273486450842) (lf 9372062981116543303732) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 5973401625) (lf 1157552658589745188) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 8707610877302113878028) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 31338833174565) (lf 9372080982320913285148) (lf 1107993268392411204) (lf 31338833174565)) (node (lf 1515697) (lf 8855401035659521736776) (lf 1515697) (lf 1515697)) (node (lf 6241755165) (lf 1157560357721391178) (lf 6241755165) (lf 6241755165)) (node (lf 2105597) (lf 9076536752677232869390) (lf 2105597) (lf 2105597)))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 8707745990788493377558) (lf 24740957921293)) (node (lf 16174686353) (lf 7379535391378320605224) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323533) (lf 14094180434) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 135250265948186) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 12282224791) (lf 9371900831738748370960) (lf 9224416956638909235226) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 9150404811357684154414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610195) (lf 725164212468531222) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028021) (lf 137455329034356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 105014032031887) (lf 9371729701549977747484) (lf 9003074048749571244070) (lf 105014032031887)) (node (lf 12685058205) (lf 9371873831031705026614) (lf 12685058205) (lf 12685058205)) (node (lf 16711884953) (lf 1157540564095877158) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663447738) (lf 9076680866765797359628) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1044936280432255142) (lf 7895990176750040891422) (lf 9224471026222716846154) (lf 1044936280432255142)) (node (lf 117111747322053) (lf 9372062994310682837068) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1157559260491448428) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 7748515294555805351950) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43432789811215) (lf 3441021) (lf 9224317875248083648534) (lf 43432789811215)) (node (lf 64324987412517) (lf 9150512894450206359592) (lf 64324987412517) (lf 64324987412517)) (node (lf 5302214671) (lf 639588115115261964) (lf 5302214671) (lf 5302214671)) (node (lf 68727060930605) (lf 115459861659686) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 50029859676187) (lf 6862963498122637312024) (lf 8707664933691781955620) (lf 50029859676187)) (node (lf 12416639129) (lf 9371864819434403758126) (lf 12416639129) (lf 12416639129)) (node (lf 16443416787) (lf 1098966829831716886) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672231) (lf 6051207673089068548108) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1351717) (lf 8043618171436002656284) (lf 9224281861844227407922) (lf 1351717)) (node (lf 8523341855) (lf 8855337977568157040698) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 882803394304573490) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 9224416948942327840780) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 90673421238059478307602444) (lf 8043618172535514284062) (lf 1126029657402884204) (lf 90673421238059478307602444)) (node (lf 12101532535098593321028) (lf 9371927890719907987540) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 9371950412022486253726) (lf 91268860657676) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522847) (lf 945833994456023054) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10035389090458612408334) (lf 7822122127965194256400) (lf 9002749782979330211866) (lf 10035389090458612408334)) (node (lf 12685058213) (lf 8855220876281263800364) (lf 12685058213) (lf 12685058213)) (node (lf 5436465225) (lf 1044923633632083980) (lf 5436465225) (lf 5436465225)) (node (lf 1135039063399416012) (lf 111063828348996) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 981886983952629915) (lf 6641539521041959993372) (lf 9224317882944665042980) (lf 981886983952629915)) (node (lf 3959840795) (lf 9371927869829187059758) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003799) (lf 1157552657918656538) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 9076491715581447454732) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 30239724216359) (lf 9298086840443081441308) (lf 9002920942854914785348) (lf 30239724216359)) (node (lf 499745) (lf 9298140900131284402234) (lf 499745) (lf 499745)) (node (lf 138003407855771) (lf 1157554859760517188) (lf 138003407855771) (lf 138003407855771)) (node (lf 115457138711704186634616894) (lf 7231817309306648477710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288719375) (lf 9371873817837565493278) (lf 3288719375) (lf 3288719375)) (node (lf 120410416455883) (lf 9372081032898448162936) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105567) (lf 107761669537806) (lf 2105567) (lf 2105567)) (node (lf 3391803) (lf 6125012669280108625942) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1812045835) (lf 3539285) (lf 8707610882799672016918) (lf 1812045835)) (node (lf 7583703085) (lf 7379481348182792060968) (lf 7583703085) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 11140382753) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66528037642281) (lf 135249997512726) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 47830836387863) (lf 7896026197850478526480) (lf 8707745992987516633114) (lf 47830836387863)) (node (lf 101717107957911) (lf 9371927868729675431980) (lf 101717107957911) (lf 101717107957911)) (node (lf 49483795300435) (lf 1157540562485264398) (lf 49483795300435) (lf 49483795300435)) (node (lf 1153054011597390000) (lf 137453047332946) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 34636696870927) (lf 9371702679952213475356) (lf 8707745999584586399782) (lf 34636696870927)) (node (lf 4094124061) (lf 8043618185729653817398) (lf 4094124061) (lf 4094124061)) (node (lf 8120901705) (lf 141298250924068) (lf 8120901705) (lf 8120901705)) (node (lf 69277555056730) (lf 7453286323483111211020) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 10920940896786848227364) (lf 7600815249972386922526) (lf 8707809069770579001418) (lf 10920940896786848227364)) (node (lf 2105521) (lf 9298239987019668127816) (lf 2105521) (lf 2105521)) (node (lf 16980353243) (lf 141301337931858) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 8707610878401625505806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2804103272981491433476) (lf 3506545) (lf 9224254824853300346902) (lf 2804103272981491433476)) (node (lf 3624304691) (lf 9150422822457658785832) (lf 3624304691) (lf 3624304691)) (node (lf 130306960629901) (lf 15570313320) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835670185) (lf 107763145932836) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 963870386419859607) (lf 9372062961325334003728) (lf 1098962979259269146) (lf 963870386419859607)) (node (lf 3825655861) (lf 7600896323561772761134) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 801729254424723478) (lf 64327672045637) (lf 64327672045637)) (node (lf 138555110105268) (lf 6051171644292049518604) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 8191210140627843104918) (lf 7379517370382741323804) (lf 7748515314347014651954) (lf 8191210140627843104918)) (node (lf 16980091037) (lf 9371900852629469298742) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 1062940778772611105) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 9002920912068589207564) (lf 2072701) (lf 2072701))) (node (node (lf 3959791627) (lf 7379517371482252951582) (lf 9076843034835289964626) (lf 3959791627)) (node (lf 14228717765) (lf 9150548944137946316878) (lf 14228717765) (lf 14228717765)) (node (lf 6375989279) (lf 141303619682414) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 9002893891570336563214) (lf 3490073) (lf 3490073)))) (node (node (node (lf 351306061715726346) (lf 3359103) (lf 1098960780236013590) (lf 351306061715726346)) (node (lf 11363716799950966136882) (lf 8855392010868080934952) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7449731087) (lf 725162012774154252) (lf 7449731087) (lf 7449731087)) (node (lf 68177238007852) (lf 134151559610406) (lf 68177238007852) (lf 68177238007852))) (node (node (lf 50031738740763) (lf 8855274908481676066840) (lf 882795694300626980) (lf 50031738740763)) (node (lf 16711622837) (lf 9150512897748741242926) (lf 16711622837) (lf 16711622837)) (node (lf 134705007206597) (lf 1157560354231730198) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440055) (lf 7748308127873434304524) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29140078338053) (lf 9371783744745506291740) (lf 9002956961756329164850) (lf 29140078338053)) (node (lf 17114325179) (lf 9371864826031473524794) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439131) (lf 1044932980890206258) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 9224470992137856385036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 118761216090308) (lf 9372081013107238862932) (lf 118761216090308) (lf 118761216090308)) (node (lf 778273) (lf 115458116829196) (lf 778273) (lf 778273)) (node (lf 3522857) (lf 8707908115977032499214) (lf 3522857) (lf 3522857)))) (node (node (node (lf 114910844559501) (lf 9297861653864642740240) (lf 7231871359099246788634) (lf 114910844559501)) (node (lf 1499191) (lf 7527109346167288709164) (lf 1499191) (lf 1499191)) (node (lf 5436448785) (lf 1157559254048997388) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063399170220) (lf 13154238532) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 33537051025421) (lf 7526983236581629083676) (lf 9076861023945032040484) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 9372080992216517935150) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441748119) (lf 1157559254988521498) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305946681) (lf 7453223273088327909388) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3624255527) (lf 9371900838335818137628) (lf 8707809066472044118084) (lf 3624255527)) (node (lf 401441) (lf 9372026955618059157562) (lf 401441) (lf 401441)) (node (lf 9224371956933029675162) (lf 1098986072023400516) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578889919) (lf 693632415322816526) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7449468967) (lf 9298113863140357341214) (lf 7449468967) (lf 7449468967)) (node (lf 1053962173398221003) (lf 17247879201) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2105565) (lf 129751902421006) (lf 2105565) (lf 2105565)) (node (lf 3408193) (lf 8559982887014198624278) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 122891) (lf 3375457) (lf 7748434234160559046678) (lf 122891)) (node (lf 11879702701) (lf 9150368779262130241576) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849541) (lf 11946696754) (lf 121509793849541) (lf 121509793849541)) (node (lf 65978214719528) (lf 97866870046746) (lf 65978214719528) (lf 65978214719528))) (node (node (lf 47282624069655) (lf 8855337954478412857360) (lf 9224254827052323602458) (lf 47282624069655)) (node (lf 105015642841239) (lf 9372080991117006307372) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 78072707817486) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 137454523727976) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 52231030431767) (lf 9297933718055750565916) (lf 909818391576526886) (lf 52231030431767)) (node (lf 4094009373) (lf 9298059833138968330294) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 801731996492808225) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140459) (lf 9002812825677532119052) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 128104984289447) (lf 8855193846986918133790) (lf 8707908148962381332554) (lf 128104984289447)) (node (lf 46734412161093) (lf 9372081006510169096264) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 1157562557281550418) (lf 16980353229) (lf 16980353229)) (node (lf 3547567) (lf 7453286324582622838798) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 9002920917566147346454) (lf 112711552966797)) (node (lf 102266796671155) (lf 7896107275837910876200) (lf 102266796671155) (lf 102266796671155)) (node (lf 8707854109071898083468) (lf 1319022) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020816129196200) (lf 129753378816036) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 1261056277933719577) (lf 6862891440528599253016) (lf 7748380198661611896868) (lf 1261056277933719577)) (node (lf 3825639465) (lf 9297996778346138517550) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 1157536164975558678) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 7453124193896525578252) (lf 2023543) (lf 2023543))) (node (node (lf 270367) (lf 8855256896282189807644) (lf 9002893911361545863218) (lf 270367)) (node (lf 4228341807) (lf 9371909859828724056118) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 91268123050022) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727731888189) (lf 8707809035685718540300) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 3892674570) (lf 8043600158137004769310) (lf 1108000964973805650) (lf 3892674570)) (node (lf 5772001352) (lf 9150666037728258162766) (lf 5772001352) (lf 5772001352)) (node (lf 17114587355) (lf 1157560360539963508) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 8560199055398266290190) (lf 3440925) (lf 3440925)))) (node (node (node (lf 113811198713999) (lf 3473791) (lf 6125057707475405668378) (lf 113811198713999)) (node (lf 103915996995749) (lf 9150548923247225389096) (lf 103915996995749) (lf 103915996995749)) (node (lf 122059751022794) (lf 747686058225090572) (lf 122059751022794) (lf 122059751022794)) (node (lf 132507057873069) (lf 111062620389426) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 405355854179819530) (lf 9371864807339775852568) (lf 8560199067492894195748) (lf 405355854179819530)) (node (lf 1531963) (lf 9298113871936450363438) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406084) (lf 1157516374034399258) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 9224047653772882788364) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 28590255415300) (lf 9150485866255372320796) (lf 1062947375977168946) (lf 28590255415300)) (node (lf 17114325167) (lf 9298086856935755857978) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 1157559256599134258) (lf 122610245066955) (lf 122610245066955)) (node (lf 2089087) (lf 7748308128972945932302) (lf 2089087) (lf 2089087))) (node (node (lf 846773498580074636) (lf 8855337962174994251806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1044953874766045380) (lf 9372062999808240975958) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1056857) (lf 134149814779916) (lf 1056857) (lf 1056857)) (node (lf 3522863) (lf 1062927584767868942) (lf 3522863) (lf 3522863)))) (node (node (node (lf 936845490254913676) (lf 7379409277394614468624) (lf 747682207921127450) (lf 936845490254913676)) (node (lf 65424767508503) (lf 9371846803936382615596) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027448525) (lf 1157507577135939598) (lf 14027448525) (lf 14027448525)) (node (lf 69826438094895) (lf 115462277578826) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10478164998020239958028) (lf 8043492070646436053020) (lf 1125990074984284196) (lf 10478164998020239958028)) (node (lf 105015911276699) (lf 9371846808334429126708) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068439) (lf 747687700647411745) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775554793) (lf 738667312084975628) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282306727) (lf 9371909845535072895004) (lf 9224317900536851087428) (lf 12282306727)) (node (lf 1564857) (lf 9150503904843137646664) (lf 1564857) (lf 1564857)) (node (lf 6241869909) (lf 1157540566511796298) (lf 6241869909) (lf 6241869909)) (node (lf 1153061709118423230) (lf 6125057700878335901710) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 91277957943850287122137102) (lf 9298122870339612098590) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128657491869899) (lf 10805673996) (lf 128657491869899) (lf 128657491869899)) (node (lf 1777825) (lf 137448483930126) (lf 1777825) (lf 1777825)) (node (lf 3522881) (lf 9076491721079005593622) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p39399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x164419180c9260f03ec982c7bd0f2e1ec405f47d98c8600a4325878d0f222d243c98b470f1e2d2c1c68385029e076c53a816b042e0c840e782630fb20c243cd8b1d0f824c0434f8b37010a021c469894302864c0e2c880fea60337041788d5ea5fb4bec01486130f1a1e445a4878f16961e4c3c18a750ce219dc1908607080210d431c83c725fa346435a86b7010a021c469894302860b2428d85910dfa03fc92d883c9a3335e468c92ff80120ea297ec78d0f222d243c78b4b0bfa1a7c9648b36a5f71e343c88b490f1e2d2c3c986010bee0e5c1c681df0ce219dc30386450c7210ec1d786b5166e1a7c97a52f998e2071c68952f78f1a1e4c5a386010bde0e5c1c2820708ca2acc33e8b2ea5eb31dc3c68397071a34640ef81c714e94bce1828246a5e300841f452ef9b5a07dc69c52ed889a36f2975c30501d54ba6080812901d94b9e3c7878d0e5a15bc0b852e5872e0e14008800d04014b8e3c685c90c094b86319870aa5bf0d1415b837aa5bb08940b081a6923f4b7418c8315123d4b7648c832112a94b6e3c4850d0b4e179a964c48725914b6695680fea5af0e142f78138a5ab179c3b792a3103d4b4e3f18258a5a3137404652cf894a15d2966c3af011d4b2e10f81e4a5930ebc1eb49d9890216f496089d90c0a0fbc963c52507714b162f785f107354b0e1d7859908751a6e3c9869aa583164c2ca83b8a57f1fdc1bd52bd84ee08da95dc6870d012766240846093572764028804f135527664ec804d15854a96952837aa57305840d85267a4ce1b9295bd2670dc54ad63248608a567091415752b18f3e20aa957c799107d4ab62f387bd109a2082509ca2d069a284a954c57f0b4e4aa2955c1490b4200fc08652a98a1212542f384b910424a9e426880e904f1e7441385e6a54b1fd4951c85910ad438e877854721c54a8642687e2a53f14ac384529d8c8619d294dc4dd04e94a66180829d048d4a5e31b870aa4bf497c3ec52958c8619ca949c225065a05840ef52918c8e10e2947c14b24da17f41cd528d81fe09643df928b90821f92944c161250f0cb413a52858c1a182209ac14702694a0e1d783dea503190c304527f859e022293ec26924f7066c0b45273811249cc047527985b249ca93bc1c3037949d61318244a4e714a4936527184c60222937c14b0a5a031a936c14b018d49ae1a9830ca4d3051c1aa8134a4cf183c009526586464972931c2630485498642c87eca4bf20d43e047738f0a1dca92ec7870b220dec07f87f724b721343de52598f161a3492bc37b106620d43fd52558f0e1e2c32b5253899a129a928c5e71036216440f481990b22062927c82d101b2164406524d84e605aa566c1f502e529c63c9878f0f1a2f1c33d8bc0946f1e3c5388acc945f1e4c3c88a37145e185451a524b8dde33da924c01f248f07d40e0524584c605a25ecc7930f222f62921c441248313841e2523582220382919c44f07d948c63c98791240318e48fdc3c707812f6630c861b17b1316e27583c482e31e3c3c6817118b61cb28fbc00902bd478e0e481ba98b748040b8878f0f1a1cbc16f8c5b23c633aa8f9c7930f1e48ca8f2c4230771316e0b8878f0f1a1cbc91885f70bde48042ba879123fe0b7c2998c5b19ea36dc011849b095612cc91a8d750772108c8fb4c5b85be316c8f24c678c1613ac6df4c5b85be14cc63391fb247e126c25591df23e633940dd81cd0772108c62d4c6798ce48fe259849aa3f747ec6794b298cfe19ec594523d8f221e3c24e849b09c212ac35a823b0f221e3413b82870dce36fa91dc4eb093948e6350823896871e4c3c8878d16922d0c33c8b2a98cf1e4c3c7866f0ce2108421481c319ca319c00b923783ee06f291ac7930f1e36b46ba9233884219ba918c1710f1e1e341c68385060e1cba917c1fd02ed48060b8878f0f1a15ac900872ea45b06440ba522b889a36e2914c7910f1a0e4c1c286e30dca13f415752278c0217f41eb8640a44b0a1466b5223850e08ea910c24f0471486e266808ea4071e443c784cf0d69480616f85330f261e3c1c68385060e480c67a8023243619bc6d69201243f070c0df520199ea008c90081bea43b13341dc52018392480468b521b9b1648662009212a42f182c6dc520385be480a90ac6c715e9484e01383eaa4231b145e24d0d8f221e3c13286b694e31e4c3c78d0d14e1483e20383eaa40707dc8ef81c1004e339a8f2d1df19ed05c63c7878d0c86191c8f2873102e214cc9018cf31b5a4836012920b889a0fb2904c247240f09dc0bb520382e214cc0b68385072e080c01383eb240648160fb8c40a40734340de51fd85de08ea8fcc2770dca36e414382471ab9354e1d784389a1b1e4c3c786510ca62bca0b8cce71b16361c0fb802323da06f417781c30392354c686824702ce09dc0c5817094e329c43268a6ea3cb191c32182df23f2479416f838d070a0c1c8fc802523be0b7c6d681bf23fa070c900c26302d547fe13386b6a3fb477c0df81c91a2d47ee8ef8daca3f3339c8f991f0a3ef31d48fac1cd037d47ce0fb8cf4a3e3009c0e051ef99ea47b601181c095431e443c78aa115ae1a8456c51eb9b1a47a62268db6a3cf19443298be2a3cb477c6c551e3a3be365a8f0c44d0789477e01191dd83ee07028edc1f71b45476630786e4a3af365c0fb8d2ea3ab11e410d86190d19) (ReplayFast.packedGroup 6 0x1ea43cb87990f361ef43d987fb104a047c05e48078f1a1e445a4878f16964b4c3508af91386234c1648793168e2cfc59086150a2e11e40f886010bee0e5c1c6843f03d20e740a78161079e28b4403821b032e1f5e3cf87d6a5a71e343c88b491386234c16493190f262d1c59f8b210c2a145c23c81f10f1e2d2c3c186010bee36bc37e864d10862c8c3cd8803079e4cd41ce843e93874c843c68793168e1e445a48b3f1642185428b81f10f1e2d2c3c18397071a4ccc998808501062be44a1831d05861bf44e1883d03d21e5c0a792d2a6634c843c6879116921e3c9988b4aa6674c64990878d0f262d1c3c88b4903e21e3c5a58a750c9e36bc998c6a126654c66990878d0f262d1c3c88b49167e2c8430a84790f1e2d2c3c1869d0d6e4c6453a82170c9e0c84347882f0f2e212c3a68591010e250a98cd3310f221e3c3c98b3f0d6e190434e932103e21e341cb838d02c207a498c933580521e343c98b470f222d2459f8b210c2a145c23c878305921bf441f87991386050c3d389430072226410e8070938700a43c68793168e1e445a48b3f1642185428b878f16961e0c98d89c30c9a226401e8b22a6631a74990878d0f262d1c3c88b49167e2c8430a851703e21e3c5a586010bee3684327864d14ea2c8c998843f005200f401f88991286270c16482c311a64cce0428af8a6631374990532f8f221e3c35a532d8bfa18041eb49c38f1e1e345a583230b221e4c5a3847d043a05143c88b490f060e6437e883d107e1e5c3cc87bd0f4e208c07e806d0bce032408c804b25ae270a995c6a118894ca603893278f4e4c563cc87b3017d047e049878f0f1a2d2c3c185ef07320e142c883230bce03f41bd811f019204dc4e14b3f83e21e343c98b470f1e2d2c30085f7262a193c3268a7516464c8459f843f005200f401f88991286051410e859106461f643d287970f7a03fa990c78d0f222d2459b878f16961a7c98ec6b518891f66014803d113205143ec531583e230f259fc1f10f1a1e4c5a3878f16960ebc591864d18791f6623e807083e34c543ec864b0f1a1e445a48793168e1e3c5a587830bfa17dc338866f03e22cfc2ec85dd0a26145c28d8b371642234c1d784df0d3a020c4a183230e9a212c3cb930b105e22645a0c21d0d1d2cfe0f887930f1e1f6433793150c961e343c88b4916961e0c2fe85f70bde4c7434e869f0d422cdc57c84df010a021c21088d31286050c2c88323167e1e5c3de884b01f61d2c0648575168215242a58d7e967f1e343c88b490592050c3c185fd0bde1ec441e80bb0df6024c27886bf0a0a2cfa98ed3150c961e343c88b490f262d1c3c78b4b0f0618041cc8397263a250c0a0859106464c6c3a683731096214c3cb879d105e1f0c34780ff08fa00a403f8898a63b4c54325878d0f222d243c1931d0dfa20f442287970f3a212c3db932111a64c960a180bea647087423e868ea6431e3c3c68b4b0f06020c0408b3715f2162498fc31d0e994c7616482c311a6020457c531b8646164437e874d107a4c5e426884a83e31e343c88b4903e228b416384930f1e4c545a5878325f64c5c59b5319810a234a985c60107320e5c98553178f261e4461c84cd244d4c2e01e807ea5f71a7c28985890dfa4a9e25d92a7107918be00483ac83e3480c3c68791169218bc59085170f26062c3c787d90ce2070c98a8b4b03e22be40b0860926161a7c59b8085010e234c4a192fb02b2343a97dc78f0f1a2d2c19185910f222d2416481430fb21e4c3388161017e1ec43cb87bd01fe00a497d530b9b4a18340ba8d44956714cc27084a883e31e343c88b491642145c3c98b4708f21e3c98a864b16961e0c1cb83850d420b0c6d286fd0c72183441f8d451b6e1e64418868f03e2080c559462f8fb24c2c3178608a6171e343ec87930f1e19bc98b93150f222d245a58da50d424c2c57c53178f221e3c30085fd0d6a18241d7862f07a94c563c68793168e1e445a4861516424c4e30993118c0217f41ee530b8f261e3c1cb8393257219c297ec841109d4b0e3cf87b89a3305840d44b1d8c8a181c3c987910f1e180431d863902c24b0c33b47d98c961e343c88b490f1e2d2c3c18d19029e1f6457c816b0d420c74161866504b22c8c3f2858d0f32213c3a647d99a324bd43ec86430c8a181c3c6879116921e4c5a3878f169618041c6838504c60c2458e93010d3e2cdc97e92c30cee0584516863b0c2e4bda97ec78d070a0e341848b1d0f222d243c98b47164218e430a92f79ab20bc46d552f58f221e3c6e0c2730d6d3466321864b0f1a1e445a4878f16961e0c1c6838525ea4bdc57c86b70d420c741618dc11a321994591858d0e9a213c3cc87e504ae08cc1788309163934663c6879116921e3c5a592f525ee2be435086b70f262d1c33b92fd080210d46d286151a314bd632287930f221e3c30085f7072e0e340ef867708764bd4984c4dd0d694bd698492f4a5ef190c32287910f1e17f41c9838d070a4c2c35a930904ea36dc12392f7061a0404045930f801a49b2985c6430c8a1e3c3c68b4b0bee17bc1c68385010a021c469894326160c342bc8b1d16824c36068871319f94c26321878d0f222d243c78b4b07260e341c2869f0d422cdc57c8085010e09d412388d312860c340a182c90a364c22985c78d0f222d2428d82c902861e3c5a589432613)) (q (ReplayFast.packedGroup 6 0x368a590c78f0f1a1e4c5f6860107320e5c1c6807f03d222e454f80330ca231c246ed32f11ba2eaa544c7930f1a2a2253ac39707260e341c28011251d237626788df0d3a04743c8878d0bfa17bc1cb8393070a09cc1338085164200440078503256e0acc08f88dd138606c246ec5fd0c020f5c3c987910f1a1e0c3208af90c9a2e9415e8807148a258453a88dc974b1e4c3c885fd0c020f5c320878d100e2e72590c7930f2218042fe83970726069c590922707bd2c861c98397034e1e4c3c8878d0c822be43268b21173a29a430c8c3896430e4c1cb81a715f21e4c3c886410f1a1e0c5808a4512c223741638a758c2e29d2580c61518712be63c987910c821e345f58a671732186c61c4acf9ac248946a44a898c9a194c54d4a478f221e3c99780870d6d270e3c987910c0217f41cb8393034e0f5c306863891bf13741dc48d38c020e641cb839315f2069a452c6a1063a095c37e87e3109a20f208ec78d0f1e2ec408e805f0f262eb4452864f13862a22452c05f0f1a1e445d7878f176222945d2869f265e36ba452c05f023a344c25588a50c5e35ba452c05f114a04743c8878d175e1e3c5d888d316021a8426e8dae91a70e4c1c6929a914b07e4014805f0f221e3c59091ff1b5d1eb63cf87ac83f30e5c08e878d00be1e3c5d88793175a0e340f48a890c9e4be208ec11d04e6229208ec7910f1a2ebc3c98bad023a291c30b805f0f1e2ec4469869f174a237c6d0874303f22b3c5d1c397070a279e1018965801e081a39dc1fb03ee326c0078d3483f31e443c68baf0f262eb408e8a470c2e2fd4452821b058e1cec014878f1762368c0fc808724ba259246fc78d0f222ebc3c78bb111a61a7c5d288a50e761e4c5d6811d148e086c163802900be0e5c1c9838516ae18ec3058203159e4bbc3a18263010e0ac44b2811f02820d1492e48d38f221e345d78793175a047452386171b4a2d5c60548a582d2047639d878d0f222ebc3c78bb1023a1a8434f8b01174a05840438046823b1cec014814f0f221e345d7878f1762047445288d312ca011c2c8832302c22c0416181412519234e39d805f0f1a1e3c5d88793175a00e4469411d80be1e343c78bb10f262eb408e81611512193c1398dae823b1e4c3c68bad08fa08740a2873b0052053c3c88baf0f1e2ec43c18b01063a0b0c08e88df04b21f8c3f287970f321e943fb87bf00da0dec4f3930312c9279e02587910f1e1e341cc810101064b5c35e89e7022e33da08ec7910f1a2ebc28d82c30f1e2ec418e8793175a11f410e81450e7600a40a787830bde0e641c282590fc61e5c3d287b10fee01b405d837b0096024c08e813b13cd234e544864f249a36ba39dc05f0f221e345d7878f17621e4c5d6873b16022e8c614816111a62a244b2864f1b5e021c34f8ba49853017c1cb838d03ca059a5d1c78d0e7609cc58048d38f1a1cec580805f0f1e2ec43c98bad0c020e641cb8161151201fc46988a496af1e4c3c8860d033a18ea39dc05f0f221e345d7878f17620924350873b0d6e36ba39dc78d0f1e2ec402f8793175a0e5c1c6873a964708cc1c983850c1a182c6a28dbf05622c76143811e8e77193c0f28a8880bf1e443c68baf0f262eb43c78397071a0e1433b8b231852017c33786070c86077c949863b1a1a291c184861725ee2d5a02fcb230f1e1e4c33b8397071a4b4c0ef878d0f222ebc3c78bb10d3e2e946148b230f2619dc3258bad0f060e5c1c2814f02c2291c33782c70436185c3218b1d17ea368c6d5873b032e1f443cc87f910620dec34781f908e211f45678ba3114a017c10353058c2e30e2969cc2916461e3c3c986770f1a1e445d78bad145a0584523866f0c2e181c31d8da498531e3c3c68791175e2ec45808bab2655302e6db878d072e0e141018d4503ee2b3a516c78f0f2628b433b4bab8f221e3c35b4b218f221e345d7878f17621a8434f8b2116012cfe3de884d0f612c8e3c8878d175e1e3c5d88b3f0d422c8c5804b3f8f1e1e4c33b81db0f221e345d78bad072e0e4c5d581b1148e185c6d28b3f0d6d2eae3c787930cee00a4325878d175a1e0c30085ef072e0e14309866f0c8619145d58965007222940a2821d08fa1a3c41b879d0f5601b4025820708ca2b3c0288ba297571e343c78bb10f0617dc2f7838d070a05042c883230e9a214c3ce87c301fa0324186857916ae03445d54b3f8f1e1e4c33b864b0f221e345d78bb1175a1e0c163821b0c2e2cfc01c89650b220c8c98d874d0bba21443478b498f3620ca59fc7910f1a2ebc3c98bad0c2e086c163864b0f062294021847d0d1e20c43cc883f0dfa144c0438ba496471e3c014878d0f222ebc5d8869f16432e94043808512ca237c0a08591064603fc28d82c926092be6007807c94eb146c98d4a2d872e0e340ef49c3872e0e340f048d381ea070c327802f009231c244cc60b0c1a312460d828d001a302a403cc29079230e2401c83510051f661cb81f1872606ba08fc7930f221e3c3c6878316962d1c5a48b3f164211e428b86151386234c0a182c9023e29d410b864f0d1e4c54418411f8f1a1e4c5a3879116922cfc590861503e21e3c5a58397071a4b4c3508af9023e2c8c3268da103c21e4c3c881610c81047e3c687911692270c46982c902862cfc59085170f262d1c23c8807005200fc01e8943113208743ec87a50f4e) (q (ReplayFast.packedGroup 6 0x19dc1dc866f099a181c321864508be18ec2b98b0b08221e5c41788d3082e01fc94988950d4236346db844d246122563c9878d0f0622545a08b0c882f1e3c3c984010cee16343c8878d0f0617f42f78397072600a40ed8417034e202c3cd87c110a229145078a890a06140415686e495132c24043897e941f0c8c07f48d38c0217bc22f87930f1a1e0c1bb8bf317ee1a3c2268bc291530494309839d0f261e443c786010bfa17dc2f78399072e2a2496484cd023a19dc337858d0c0e190c322845f0c7615cc58584110f2e208441788a900fe076c46948a98a1a1e4c3c68783115216bc2f3814506ee1a3c45a48a9977a22a40a28a0e88232c2c2c6878d0f0620244258a45153a105c208802907c64a4c5824b0b8f261e3423a846d17852a763c9878d17ca2c2c23a92930052105a544c4e10f261e3c3c687830c0217dc2f78399072e2f4c1dc8421086a01fc457814508fa0874347882f10661e5c3cd87bd104a283c5e784a50ae615d4321872f0192039c4bb8591064603ea522c6a1263d283e2c192da903b1e443c793090f221e3430085fd07ae2a244038b9d15120e5c1c98bad0bfa18041eb8a89103926363ce81430f6e02fa092c1250d3e2fe240ecc390bbb1e4c3c685dd0c2a2eba2eec7930f1a2eac5cc44b9872e0e4c95c439fa60a29121b7c7930f221e3c31c86070ce104961b7839f0b1212ac3c987910f1a18042fe8beb0972177447285150116023440e8125005210a401f803b02022a7445b8217141e003c4c683d7174a1f643038638941f1e443c687830c0217bc1cc92d708c2283c5e285b7009e179c03687a91049049640e87910f1a1e0c30085f707320e5c1c6843b021a1914064898d1b8201ec1ff8bc5116e03940738a0f16f616dc02783410bce049494dc5d5103d370630085ef08cd26363c9878f0726003c5d292dd0ce120763c687910f262fac3008399072e11c423e8dc1178a22dc214805d00f51f163d988411045177625c87910f1a0dbc1cf85890bba263419187c517f11ea63cd87a88f8b1e443c6898d0f262fac3c186010bfa0e5c1c9838d070a489450783d7251e2e74055851108f22f7c2d992d9005220743e252258bfa0e4c946481d8c0217dc21d87910f1a043c94d80ed07de2f123e2c6010bee10ec1f087910f1a4894507929b178a0fbc5f380cf0b5a339407d84b30f8a15343cf881ca5371e443c686010bfa0e5c1c9838d070a0f5c9478b9d0156489e1dd8bdea44b17bc1cc8385014604da5fcc79109561e3c98e45dd8f221e345238081161e1a8c62244b98f221e340a08143131a2394523808117f21a8c587436f873e1e443c6860107320e5c21a836f0972051403f88b689731e443c6836f09560edc1cf84350bfa0e4c25c85d30bba142428a8bdf11ca489c064922524d91f1e3d087c7024948963c687910f262fac3c186010bfa0e641cb8093015a029c03f83dd023e283c45b8613068e4892913c78d06de1e4425c850917be145447285dd0ba61e4c5f584ab076e0e7c21a84210b121e0c30085fd0bee17bc1cc8397071a04344c68323244e15e4386874b10961e5c417807f07ba22dc3098b40a44f1e443c685fd0bde2f9c91384a70a05489e3c687910f262fac3c186010bfa0e641cb8093015a029c03f83dd023e283c45b8613068e033c912c21d0d1e048c8ffc82d0bab21643e344b986de0e7c210839d0b121e0c8ff9225097237042f344b9873e0e74210836f23fe12ac21a85f707320e342ea9227021a12e2913c7910f1a18042f7922717ce4a6c50785b72553117c5e2529b8bfa0e4c072808b251b028c93652278f221e3430085ef0b5216b45e28a0f00c6118225cc5890f221e343c185f70bde489c5f385750af2124c38684b90e964bf4408522789561e443c687830bde0e641c292a90b5a2f7c5078137014e022a912c5890f221e343c185fd0bee17bc40f882110461e843cb87990f8e1ef4407884b0f6612f425c874b0d46124c3868b0f0ae62f9c38985490a8a12542a08b7b01f6339c5ef898d01c6140c0408a0f012623940918365017547fe3c8878d0b121e0c2fe85ef071a0d8c1918319064226345bd8a9d2556032407380e317ce283c2d68dc10bce4aa440f882117be1e843cb87c7101e048c25c80930926140a6e0c78d0f221e4c5f586010bde11c423e8bc5116e0174230436f89560e7c21a8421073a10042c487910f1e1e0c34f8513097a203c40887970f322084427874d06de1ad43c18d8d18ee006c1f484430896179a1cfc4ab0772016c3c78793023a1e443c686010bde19bc303864508be0e7c34f8bc5145a37046ba844d1acd28b63c987910c0217f4516439f8c0217bc22f878d0bfa35e46db8d8d073e11345c4923107a937063c8878d0c0217f41ce839f07aa2e72638c0bf167e03fa614c7910f1a1b8c2708498981736542758db0951317f430083d70f261e443c786411b82270a46ec7930f1e1e3454488dd17d92fd6178823897631e443c791fe975f186c5334bada5ea06c25d5c6171489291e3c8878f0106020435e405b948e016a590c6c517b92a7e3c8878f0f1a2fbc3628be091bb194454f405b91ba237c3c8878f1b82016a516c3d70c71016e08e805b008628b4590405b8f1e1e343c88bef0f262fb430085fd07320e5c469807d14d6016c02e861707ae2bdc5e386410cfa) (ReplayFast.packedGroup 6 0x1e443c98beb11a6238c164851b00521e3c5f681250bb616442c6898b023a00fc01d8a9b116a0854470c143265122963d988410f4d04963c687910f262fac46988e30592146c3c188e1024a003c40e8613114a1bec37e86bf0d3a105c52248a58f1a1e443c98beb11a6238c164851b028600a43c78bed0f0617f42f7839907260e1441e88450f2e1e743de87b7141e02ec4c58101026e283404b809517ba047c28182af092608cc97d88a511cb2f4c0438b0c903b18042fe8397072606bc1ee8af8882f1e4c3c685fd0bde0e4c1c28507056a2f7404c811e824b23843c687910f262fac46988e30a36050c01487830c0217f42fb85ef07320e1409d8a0d11ca20744fc809717ba1184281850717861afc9018125082e127c2668be5087204741f18b0b1b0e324c96c88dd009e262c01c88b4882f234c3c7878d0f262fb43c88beb17a6022c34f810119ee044465241258f1a1e443c98beb11a6238c164851b028600a43c78bed0f06192c092841717a527e63c687910f262fac46988e30592146c0a180290f1e2fb43c185f70bde32fc05d8a450f621a743cb87bd1096283c3a4898b0e1a04042bc8cb11387152c5f2481d8f1a1e4c2f788e1070a0e6409d8a0d0f222fac46988e30592146c0a1878f17da1e0c53f842313862f7404b8c7f017629143d887b30d3a1e5c3cc881d0ff2262c080803f007632c454d88b5022e08541bd49c38f1a1e4c2f7879117d6234c47182c90a361e0c2fe85030a0e124c35f89c30d3a133c37c92a717a520563ce8814938717bc2fe878d0f26234c47185070d7e140c3c88beb0592146c0a180290f1e2fb43c189c3094e105e05f84170f621a844fc4a7f8f1a1e4c2f78385073204ec50688d311c6016c522809717ba37044e183f8948b1e343c8879317d6234c47182c90a36050c014878f17da334405d869f0d421ec45e989f9961a1e5c04387bd141e262a4e1c78d0f2617bc1c28399027628343c78bed0f222fac2fe8503093e15b45e9869f19ee32940888cd091cb1e343c985ef070a0e6409d8a0d0f1e2fb43c88beb0c0217f42d685b70b662f945e18bdd0a06118424f856d07de2f4c02d869f19ee046465248e18f1a1e443c98beb11a6238c164851b028600a43c78bed0f0618042f783990126003405d87b10f661e5c3cc87bd1046283c4c5810125ae283447085e70b6e119c5e148e18f1a1e4c3008397073201f445a85fd0bde11cc23d847717862e6408e846108460f5a469c78d0f261e445f588a9015202ac08f86e717ba1b1462448b78f1e1e343c98bed0f222fac34f86a117a6021458647eb8f3e1faa457c1fb1a811f9e42c87e691530e5c1c9838d070a4a3a44ac5770e1a1d22419d2ad01f920763c186010bee1ef44258a0f0e9a00a43f1c64b087d1e6e28184ed17b9105e16486f9017e0e7e422836f90521eda12ac2130d1d085e20b83c9039f476c69a405f8f261e443c7878d0f0618042fe839707260e1440e805f07ae073c30986390c820dbc303860d0c16270c33792dd029e080c9858217073e2fac45b8b0f15ea11e40a2821d063a1a3c41788330f2e1e6c3f187fb25be047c15882b50466095416080a911c90e7e2fe860107ae183410b8385072e080c3c68517073e2a8c9028c1a882f35d40fb8d26873f184c3c186a105862c8c4524217870a0e5c10187910f1a2e7457f8acb0d4235140fb8db6839f17f4300805f07ae1e4c3c8878d100e2e645ce839f00be201c2fe860107ae1e343c88b9d103a085c6d286a115fe1e4c3c78397072606c425c81cf0ce1085e02f881d0bfa1e3430083d7100e1e445ce8397072617740d88417035d073e3c681250bfa180402f83d7171a1e445ce881d0bde191422f8b89039e2bfc35091ea839f053c3c6879317321e3c30085f7010e05844b0867714fe05042c883230876085c01481cf24be283a20bc7910f1a2e742ee87930f1e0e341c28c450d421bbc57f8c4902c2098c3078a7f0ce21b94321817906122b2c0d98b5280bf18042fe805f07ba0ed4210841718821e443c686010bde225495444178c0217f402f83dd076a10842f7845f00be18042fe83dd076a105c2108c41112b113461646f79b0611346d144178f261e345c48b011785017e40e87930f221e3430085fd0bde0e5c1c9838500be0ed41db86390c820dbc21084cd0c1a182c22f92dd0a02080c20884170dee225433e8b9907762f7244ac78d17762c143508c671b311bde3c68db71b2e36e435084eb1611105e5658adb07762ba2208c7910f1a2e749138bc480bf04943c987910f1e1e3430085fd0bee17bc1cb838500be2fac5ea92c9099a047433786430c8a117c2b98bc517ce0f8c6c584570cfa324c57a8081801e080a02fc613024a1e4c3c687830c0217f41cc8397072622a4208805f086a4b2403f8bd3179a22bc0a2847d043a1a3c417883110661e5c3cc879b10961ecc41f87fb082e2c1c44a86f701020b2415e88e1023e02b493640818f1a1e0c2fe85ef0df61afc28380930176020447046f78f1a1e0c2fe83930a361bdc470926d0103020405380ad12ee27e408f8323068e0dea44ac78d0f06105c58388d30e9a0dac19186fd12ee146c44a48d38f1a1e0c2ec85910dfa25dc16488958102238220bc6a1058629142ec86fc8823184c1ce881d0f261e443c786010bee17bc1cc83970802)))) (q (q (ReplayFast.packedGroup 6 0x7e43a6814f0c9607a412c406980d601a404980390f261e3430085f70bde0e641c280c9026e283406680cf16ee2f942bc85750e5612e447188b72406133463b8d791b1a10ec204811c87bf01ac03480930f1e1e343c98bed064616443c88beb0f0617dc2f78399070a1a7c28983df019204dc50680cf17ca15e42ba870d09261d2442787990f910f7e3c687910f262fac289878f17da1a7c03583230b22050401c87830c0217dc07d87bf0f861e643ce881110a612f43a6839d0876047402d840f18ed0af60a082c9260d01ae3c9878d00d601a415e8be50ada1e343c980930bfa17bc3cd8c30857b01a4049878d0f2617bc1cc8385057a16a42d68bc3141a018c09d42bd8a6601ac07a80ed01920f84034878f0f1a1e4c5f683230b22050407d87bb0f42206c2a68493057a181c2f78093070a0e6409d87930f221e342fe9225001e238c28186e3082d0af62f7806901260e141cc806b01ea03b409d806307fd017e325805e81970e4c1c282af0c1e0aca035c3e100d2024c3c9878d0bde0e641c28137141a01ac5f280cf0196238c3c687910f262fac164851b0f1e2fb4191859102824c1a065c78d0f260e142f7806901260e6409b8a0d0b5a033c3c78bed064616440a0838d116e03ec67b87bb0f42206c2a8870d0e262ddc5d8830a80d71e3c3c6879317da0c8c2c8814100721e0c30085f701960af447188b701f633dc3e1805b0f3a214c3a6806b0fc50af6065878d0f260e142f7806901260e6409b8a0d0f1e2fb43c88beb0bee025c04a8bdd023e0af41ef8bd3093e15dc323872e87bf0b2428d83230b2205043c8878f0f060e4c1c284ab0d3e33dc07d86bd04ce1ef41ef82b2857b01a43c68793070a17bc0498399026e283404b879117d6146c06585330f1e2fb4191859102820af425c8bd30d3e03ec3df8799093a1f2640884ba81971e343c983850bde01a40498399026e28340668b77057a032a25cc78d0f260e142f7806901260e6409b8a0d0bfa025c04a8bdd023e127c28284138dc218221efc7970d7e20f437c42bd871a0e14323830c81971e343c983850bde01a40498399026e283403482bd0f261e3403480cb0c020e5c1cc803900f622d40888c550056000a15ec0930f261e341cb8393071a0e14007928f11c6207420b80fd8c161822035c3230b221e0c2fb85ef0d3a234c44a40698f1a1e4c01c8397071a03f403481df153501a63c7878d0f262fb42c8814100d21e5c3de8a0f007218041cc8397005e01aa12cc43d11ba04720fcc6a10586096207ec0690f2e1ef43c7878d0f262fb42c8814100721e445f5860107320e5c03f88b507be1a845868a0f005e2a6c0b08af900721e343c98601072e0e6403f88b50f1e2fb42c8814100d21e5c3de8a0f006207e415e8bd30bfa03f494143df8f261e340348797057a2f4c42587bd0f1e2fb419185910f061d243a6864b0e1a1e343c98601072e0e6401c807f116a1e3c5f683230b2205042fb85ef141e03ec01880c903f210fc26e84cd0aee36642a48be4857b1e343c98601072e0e6401c807f116a212c40787bd0f1e2fb4191859102821e445f587830bee1a7c289874d0c96283c25e8031073a10fc0fc41218b22029207ecb570f1a1e4c3008397073200e403f88b500d21e5c40487bd0f1e2fb41918591028217dc2f7932d073a0ebc08e803108ee03f46308413019205c41f08c7d0af2270a052c14101fd01a63c6879302821e445f587b100d2238c28d82c9017501a61cb8393071a0e1494780390f1a1e4c3008399072e01a4035c07f116901a63c687910f262fac25c8bdd0a1a20843e4878f17da16440a080390f0601a41b282bd023e029450685b30bce049c0358c0080d320f43c6879300d22c343c88beb09722f7428683df0fee1e3c5f68323028200e43c1838d070a0dec45b86f90d8a047c0528a0d06822ddc11e83070192048460043df8f261e341b98219042a299c54d878d0f221e4c5f58783116e0f7c37e44b98f1a1e4c0348b0d107a1fdc3c78bed0646050401c879117d61e0c3008399072e029c0568a0d023e0af41a3837b116e021403f8bd3116a144c10c82150dfa299c54d83df8c2612e2034c7f70f921ec43c7878d0f262fb4191814100721e445f587830c020e641cb82c31546238c1ef85d30a1a2f7445480a7015a283408f834706f6049c025807b116a2bfc3c9878d0bfa0e4c1b38069024e2834053926c824320843e4878f0f1a1e4c5f68591028200e43c88beb0f0618041cc83970d8a047c0528a0d0b66179c090804b00d601ec45a43df8f1a1e443c98beb05861e3c5f686a10f0620f437c86bf0dfa1ec455188e315fe1e3c3c6879317da1e445f586a104920e4c1c283df19a21af426789f9023e2ec453a82ae87bf184c3c687910f262fac12480f5007218041cc8397072601fc45a803103f20f7c2ee8011035d0f7e30085fd259a0f7a57fc03918012a8e16181410a3602ea54eccef0dde33e2544c7910f1a183c15286e48fa720d43e94a7f828631c2522c78f0f1a1e4c5f685910b12262c0438bd293f31e343c8879317d617f42f78cd70a0a2c82469c7910f1e132c35a47b386f602f43fc812590821eca01dc7f906f500e63c687910f262fac46988e30592146c014878f17da0e3401d836d06460c844c58a9b02024aac01c811d116a11dc470403b8f1a) (q (ReplayFast.packedGroup 6 0x207630387930f221e3c3c686010bfa0e5c1c28cad153e328c65582070ec200e45bb81f700d232245e2860d1936207434386150d6a32745c492830cdd2dde3c6844d15b5297e30a8a5e96bf17f42f784a901e604a42834b4185be0702591c393070a091c00682b4961f181c3c9878f161219ba586cd391b620a1c6ad4a9b8e2a1c4c06349eb804e14cc1f6405f80be15362fb85ef0af20e341c2830d0f1e15346c88ce705ea2c346c189eb15362bfa4f5cd8b072e0e14101817d0c1e27ac12c4b0d9b160e5c1c2860d0c16080c5878d8e8a9b181c3c9878f004e2abc58680270bee17bc2bc854d03812c862268dac8a9b0e341c2830d072e291417a8cf3089a1a042a6860d0c16080c67c8b0f8ec22bfa586c0270c0e1e4c3c78b0d155e36d2586c027038233f42fb85ef0af236f43c8878d0c0217f42f78397070a117c97686810d0e36ac306860b0406371456b8adb15a61b0436180d715a22a9c4d680b30a0d2c2e17a91ec955f49dc3384a9da4120f7a523c02724ed017e0f5838d070a0c3430387930f1e2a740138a470cde19c420092ab00bd2a762fb85ef0af236446738d8b05ea01a45578b0e948f17dc2f78579071a0e141868601153a2c2c5868a4700d2117c5874a478f261e3c6d68a4714f22dac3278b6e961f1e3c3c68b5916c21c3c5af4b0d8f2629140d982f503ee33cc66f860d155e15342268a8c953b009c1c683970386078458581bf0f261e443c78a4507be0bd40fb8d0d19e6337c67b860d0c1e1ce454e854d17d12c2e6568dbd03ee003c6a64b09804e2a8a583c023037d2c1601381be9603009c1f44aff8f1a031c5778713158129be537867914d92be653b888d923200c44464a8198c2073469c489d8f1a2a4430083e10bee10f43c98a81151a29b433d8a7489730e5c0258385040e0f842fb85ef071a0c342bc84b9113a2adc5ac81fb148d22761f085f70bde15e41cc804b25ae114c52389cf00a62ae225cc3e10bee17bc2bc839900964b5c3c7878d148a07ec229889d15b62b64569871109712abe30085ef08bd2a8e20083e8953f18042f7846495372ae43878abe94eb31d42068dac925729e43888a9480bf0f842fb85ef0af2484c1f48a4700be01a633f867d0071017e3c980690cf22aec495871500bd291e67a854b1b79291667a82f51b7927ae3b08d8e913b1e4c3c689ef13d619ec4d6485797522e9c3278a8290372b0c5c4867b17051ee64d5889c8f5f044402b45518f0a1ebc3dc88591002215c40d882b0ee2154422285e6817f050416280be94731e2c10d86190d1d01ee113807a93f316fc3c049c38b8a14024c3caaf242a2b92248c28702ed0f6e248822f00f90f661ec85fb07b5255e24385950c0924be3c5868c91cf084c34548e58d66166c3ac48e38f1e0b5c357870691bb089c0f248b98736096c0ef48b786461d2a45ac5cd06c21e043bf88a98c164a0244cc51f0b8612043024895827e11b4029884b8bce4a6c09347c58cda0ee207fc1450062163c07f47c382820c7c01780fe8f6f133c25347978592146c05dc5e70f8a02ea063c0c70f2e1e4c3c8878f0f1a18042fe8393070a003c00683d7173e201c31c860b056a22645a547a183e64962063c39907261e5c00685fd018e003c42587930f2217bc1cb83850f6e1e8415a860b0c761f0c0d3850304c6133404647a18f1a1e3c1cc83930f2e00342fe80c711ce212c3c88b4b0f421e443c685fd0bde141c30586e48f6f1e343c7839907261e5c00685fd018e239c007884b0c261e445f785ef070a0abc5a587b701322f8428185070c1648a23dbc51b0592050c3c180bb197232d43db82871052211437d484b8f1e1e343c88bef007218042fe8c390c2a0f745cf483d828a0b2428d932700dd20766528c9b0dde32aa407c2c7032d1fde21180428fcb15b428047979b821e343c787cf11722f1c3cb87e525ca1e3c3c68bc715ee014465147e58f1e1e345e387cf11720e642f78385027628440278c068fc720dc3d5c8290f551e5e3c7878d00721e442fe85ef072e0e1433e8af7041229d40c2801111ce2d2c93387968f9f0e64300839700f91f2610e847d00d91f0e3c8878d0c161b8a3cbc5070f2d1ef626e83b68f431b9c3cb479f8392343a3cdc591141e1e6c3a647978f1e1e3454f879717c10e7e0a182c90a3602ec1cf86fc8f3b1644191874d01f61e6e429879990521f0a3cbc09919ad07e60fc898712ae035c48341f983f2275c0678b708a9b33d43438cee897b0ebc21f43df87be0bd41778d628973035c67e44178f3e1f3a1efccfd05e2338215ed2570d1d096601c87910f1a2dec30b8a3883f303440668a0880d31e34034892e80d70bd40df40698f1e1e3457b8aef261a2b0202fc0d119f9016e13981de807307e402d80390f1a1e4c2fb878f17da1e4430080690d7a137402f843e80d31e4c3c680390bee01a44c5808717a629143c88beb148e238c164851b00b601ac3c78bed0f0618042fe805f087e0e7425e83b7101e0f743cb8613107a1bf20fcc06b1889016e035805b188901ae3c6879300d2262c3c78bed0f222fac34f86a111c901a63c7878d0f262fb419185910f222fac1ef8bd300d201ac471851b057901ae034806b0f1e1e343c98bed064616440a080390f222fac3c186010bee0e5c1c688b7010a2c3407d87bf0f861e643ce87e510a6) (ReplayFast.packedGroup 6 0x73c1788ac1157e2af43878ab90ada364c91c923c8d1b017c10b838d070a0c241cb82030e7a1b141c986110562184c34689ad1ac20bc45528762935b17f42f78761130e1f9457f468d870a0e4c158839704060e34184821700be0f845cf81f70ec232246908ab5023e0bc4144868d196a0fbc3b2c12901e51cf63628cad1a9a2cec6b187650c161f7c39e87930f221e3437384e111ae2ab41428b0e91af19e41e247df9b56181c3c987910f1e1e3430085fd00722bd434386151b6a1f7654e8aca8ecb17f42f78393070a0ac46e289870a0215b45af46c599461b146de473d801a032a362c00d174d085e02f838d070a0c344d682170c1e2d9c39e87650fba0bd43c987910d8a091c0c38181157a2aec30b8a148d8b183c30987930f221b140c082590cf62dcc51a861b26222d3a362c6c511ad1f7630986070f261e443c7878d0c0217f41cb838d19f21d8401c868719e619bc338842108520f5467281df079234349258b9c8ecb183c30987910bfa17bc6dc8a452622091c15181810a0e333412c8a2f09e22c6430b8b688e7b2d9c10b860f135a0e341c2830d0f1a0f7c39e91ef0eca1d84560817d04b11d968f68cf88e7b085c3078b6707be26b41c68385061a017c39e86c511ae060412c876104763582362c0690d8a1d8462446c58c26181c3c8878d0c0217f401c8b7b0d0e18545a983d523e636c436283bc8e7b0f7c6ae8b0d1aba085c3078db917ee0f7c5b3816d135a184c1c68385061a2ea43b28b13042607fc3ef87dd100220d441c87fb2622084c3b287910f1e1e0c588827b0d860dec5bc8b510e7a0f2c4734b11963618545884ba98c261e443c6803916f618549888b5296cf085c5b0c00f19592c663c987910bfa17bc5b986c30d822c645b382a30a0d2b965728a1b0c2e2b8a589c7930f222dcc361823a953b2d8433748d78f26047c33d8b18842f26b4309838d070a0c343c98791072e0e4c1018a9d042e091c13b8be5179e26b45898a9d042e0e341c2830d048e09dc5f285ef07320a9c09b86e100be1e4c5d481f717aa32d433d8b6713a213b404b8d2f11ae129404282449753350430987d9262209145d48a2e97cb291417a8cdf17bb07dc0bb4217935a0e5c1c282030c260e3418687930f220e4c1ef8217179f2af455d8617035e285210bc3df042e09dc5e781f7047634825e7c23b1ab9085e58983df135a2a74309838d070a0c3402f87930f221e3c3c685f70bde1b9c5e78b5b17aa19ec5ba870f16d60fbc2bb849f26220ec410b8b4e97ab184c3c8878d0c0217f401c8b7b156a1a1c30a92ef16a62d8621083d496b701a43c9878d16b619ec5b04bcf8f1a1e4437384e119ea2e9c27e91d71647152424e4a9d870a0e341868cfd1b7a353459d8a9d23bd2c4e4d686130c2126b65e7800f13592c3613b823a935b26b43058dab19de073c58549ad870a2f3c1c6830d16460e5c1c28203179e0e34186805f07c20e4c15883df135a1a345528b9f162635046908761023e0a240068cb4956b00e406386070f261e3c337811d0c9a4bba552c38507260ac430387930f1e1e345608abf15762a943878ab907de19bc55a864d16192c4e5cf81f724463572346c38507260ac43c68763173e1a346a0876100d22d823b1c7930f221e3455b8ac1157a2aec55286c30cf236e2346c38507260ac43c98783173e07dc0f68d5d050e047c58c8b130ec611c4346924f08b126b64d68d4c979f0e341c2830d0f1a0e5c6568ca3040e326c641860d0c160bd46448cab03ee1d845604bc3a47634ba5a0c4ed09392c3e0068cd895872b3c143828d197126b66e292231ac5017e02f8c2c882317f42f78393070a003428382b5130d017e30085ef072e0e14013805f0c16183c101845f161e26b45e1931115862f3437b844d168210425e6c0270f1e1e3456d8ad90e1e0fb25e1c397070a183c10186010bde117c006860b071a0c249888ac3174e2ebc2268aaa975f18042f7845f0dee2eb66ac82f1156d26b6305860f0f261e440e787d92622310403489ad0cf629345df861b1705293e5268a4f0c2a28f2534c7910f1a177453444118c1e350430593110fb21e3c12282470dc210445d48a2f0e2229444de8bab8776290a5d4c19104c6345a5d3cd41199a35745d2c2f1171b0a1411d4b3b9b7a07dc6a64b0f872e0e1410187931946326c644881d83ee113456a8687161e327202fc81d001e017a58ac7610d052b4e2788289164d2b0e6d592ed1555261e3c8878d130d2aae3c9879115ae2b5430a8ac2937b1e3c5308bd9172510462ee8410935b1e443c685dd17891f1e5dd867b1769017e02f881d0f221e3430085fd0bde0e5c1c9838504062e34308861308be003428382b50f8e26b44c3c987137a1b0c3608aaa937b1e343c88987023e1b1457449ad87260e1400682b50bde17f4283878f0f1a48ac66b8aa715b62b645688acf0e1e026c5918ad301d226b23e3c393070a003415a85ef0bfa141c3c68b9f162a2c8c3e381f700d21d8465a84f117751f1e06487930f1e1e0c5fb8d41199a07b40f9828d09e2047c59d8b3d164e1d8c387844316721a34074882d0f8e26f258ac78d071a0e141848b1503ee01a43b08d2105e22d8258acd411aba333414382f109e22c525cfcdb903ee35225c6c7910f1a18042f78dbd1a9a37140fb845f25da2b5c56d86c302ed))) (q (ReplayFast.packedGroup 6 0x224c02f804b0f221e343c186010bfa17bc1cb8393070a1404158861108ce082430988af130e35246b08d9b1b72115c5688aa715b62b5c27184e704f20a0450a86fb0e1a20fc3b7884110b92a7e303878f0f1a0e341c28309060e15c43964a319462185c5ae4a8b8f261e3c5da8bb90c9e2a2a46bc4410789224e44984e111ae0f1250fc4571a81235e02f84571881224e02f88d7115e012c1c28397041217bc30084670f221e341cc86e704ee0a9c09d8b0f112526be1c6838502e20c32449c04b073218041cb8ad1135e013c03e8892903b115c40e48d780be012c303878f0f1a18042f78397070a235c6a4820108ce36e422b8a150e5e0c140b84a158f1e017c0fa8ad90f1a2b6c6e28711249110462088a15143e185450b48d78bfa17bc280805f00960e5c1c28201115e261c13b8a9f13c248bc46b4aa58f261e3c56a864f15b12a7e4c382770bde180402f804b08ce1e4c3c68ad115c62ba433c81771a8122be0fa88ae94d307d40bb48d789d634ba3f2c79111ae1f9252fc1c9037d28d630387930f1e0e5c1c681e103be10a433749e189d6365a46bc79111ae2f6452f49bd93c22b1c02688a0903b113c6c547e591ae2e4430b8a3e8d1b1a3465647dd8f261e3c01c8be30e222daa3e3c53309391b8639c871a8d8b1e4c3c6881a88231e4c3c887dc842f26f43f24187978a2b5c33d8bbe81971e4c3c687c715a1017e3c686070f1e017c3978397070a085c307820301960c140b88c890c16183c208878d0c0e1e3c397830502e2350469a86c504ee0a9c3708b0d030d1b163c687910bfa17bc51a86e688231e34303878f0e5e0c140b88cdf0046350439685330ad6482c69540cb872e0e1410b860f0406182c3c686070f1e017c397872d0f2217f42f7838d060e15c42b78411001a032c28186e6882318042f7845f0f26322464d8ca3103a324a10bc05f042e1b140078410943b2c9c3618bb6937b13ac2788cc091af1e4c53447df9b061bdc39ec02707d910463c686070f1e1cbc182872d0a6632ac6518c8300461cf4649856b08211cf63c686070f1e1cb4299920a8d8b085c3c686070f1e017c39685330e5e0e341c283070ade003c6558411a476325a10bc05f042e181c3c6878f0e5e1cb429987df08220c140b88cdf1a92483439e8d2a88230e5c1c282030f2618042f78393071a0ac4183857108be0034362811f16521044553922b1b1d1f7e6a08db925ce48ec6cb473d8ad62f0a362cac3196a2b3c1448d20842f1e34303878f00be1cb4299872f072e0e4c1c28201191232ac0b892e70ae20c1464b8c93153e0ac46458ca3050e12740fb8b770d822d0a0c3c79326221f6457285dd0cf629a202fc05f0bfa17bc10b81870e7a183430787df04ee0a8c0c08507153a4c4446b8a1d154a1b142ee870f0ec21f944de4aa59b4e33143b084f10d9928762f785fd0a0e368c6dc8d970bba13ac50e48d78bde17f428387931b7a36ac6e28cd90bba13c446b8a6994ba2f645c747df8e7a003c3ef46c58d8a17743b087e59b3613b466b45dd8f221e3401c85dd14d218645ce46c58d8a1d8424e8d9a8fbf1cf4307821700be181c3c686010bfa17bc1cb8385195a328c1038cab08ce1d841ff856d192e1404275898700d22eea39ec397070a080c10b818700be1cf43058c070fb24c443f28277054e1b8454e8aff0fbe2ab45528ae595ca2c3e0bb8b0d996a13b46974ae58f261e445724aa58f261e346628aa51b252ab63058da3155a365a3efccd90fbe13b46cf4aff8c16073c59d91d7155a07dc0348cb5156b13b41e24aad8c164c443ec8ccd09da1b1450ec9bd0e1e12723f2c6070f221e342fe85ef0dce090c00685030ada0ffc3f284a6942b185c30c8ac68fcb018c04380ec8fbf1e4c3c88dbd167636ac3ef88d70fbb2bc450e861b15891cf61cb83850406085c02f83930e7a0ad400686070f1a18042fe85ef195a328c6448cab08ce07dc3b083ff0ada325c28084eb15d11cf61cb83850406085c02f87930f1a17f42f7873d0fba003428387e5142a261c66b8a9d1b362a962768ae911ae2b8a54ec56d095128565cf806903ee32d44d6c4f107891f962f785fd0a0e1e3c6a08db9199a13c4146811f167a1c3c59c856d093a365a3eec6070c0217f42f78ca3191232ac23381f7130e1f941ff473d8bfa17bc6568b3b1b8a261c00685068d1b0e141c982b1194632246558c8b0ec22c720c3c38d070a0c243c683930d1a183c5b0873d030e0acc0068ca31956322c3ee876105e22b0239ec05f042e0e341c283090d1a2d84307873d142a003c1cb8385040e26b46554a15871a0e14184868d16c21cf400787dd8c0217bc2338c8b05e22d6a39ec00f19451b163c8878d00722f7c30b8a628d1b0e341c28309042e017c3c9878d0c0217bc1cb82030d8a1cf434680cb001a32242338c8b03ee0bc45608abb0cf22ada346c05f042e0e341c28309072e080c362873d0d1a182c3b187930f222a743ee8abd1576185c3ec8a148fbb181c3c9878f15360bc43ee871115e62bb433c868715b2356c1f7866e8fbb181c3c987910f1e1e3430085fd00722bd434386150fba356a54ec78d0f221a34373805f042e0e341c28309072e080c362873d0c161d8c3c9878f0bfa17bc0fb8c891a420bc45ea867b16ea1c3c5b5856d146b003428147638f221e3c3c68d591a6a) (q (ReplayFast.packedGroup 6 0x1fe0a6807e80f3053403c407d829a01f2086c1490219278602f92288277051c09d4137828e04da34cc7930d311a5e3c986968d2b1e4c34a48598f164752400c64523e51d763c7875c8e171e4438547818f1a1e02384c7910e111c1e3c887068273051c09c477f8f1a1dfa3bec78d0ef91dee3c6877a8eb71e3c3ad47598f1e1d623abc78f0ead0f6e0a683da8fff0ccc95547f99a6234cc0ca837b0ff21f4642087d08fe71cdc399424b88161fca0f7c1c9046e092c1278237049208ec17782e905c20b7c83f913103de126436584ab0dda1ae20f7cd3f1a7613a427284ef203248ec29985350eca3e640f7837b0fe61ffc32d880110aa1d223f9c401080a101c3f987f586f6179c95887fe8fe7348c46f8d428fdb14cc234c10101e10a2e1458e5f0922438414392230372118a145c4690516456c867819102e607d47d28175051a1f8600690228517009c1459151219607240de922d03ea0a347d0800d203d0a2e01387e10516161e0e481bc8517009c6838d09037a07040e281cb02ee0a2c13e837b0fea1ffc42c88010fda20ac17b8547093a126c90984e909ca161c20285e68fc3009c0f981f521a207240df89e104fa0a340b781590fc23e8c00690208fc30c4c275849d0a7e151c17b87f30fda200442c88630fc2095c377861f0d921e2c3b849e1a45a398a4d7c7f506f5224e1bd88010ffd11a614384691c760a1c9118893036605da449d22305de0b7c1438469004e06f40fa8f8b20da224c2998765201a13bc05088d1821e03ca449c49d09de003480647e58202023c07887df89561f6e299849a88d3009c231c175046e0554001420b88d217b42314205840a0e0410547af803a1eba3b1c0212465047e2f7860108ce36e4651881d023d177608f8069130d153641688590fb5047e08f87910f1a224a208c7910f1a00e45e2861517110e7e04380ea873320742268c9283e307c41e242598ec21c720f8c06902ed02b60c880ac83031ce46d240cb8ec200e2056c24f02b1017e0c0818300be15341cf861303e1017e0c081830196017c02586070c0217bc23380ad103a287c52789af048e09dc57240ad80be17bc300804b08ce0e5c06581810c0e0e4c12c8a4f073202b430981ae8733181c3c7878d060a1cba12cc05f115e17bc300804b08ce1e3c1c2839704122b643c68adb0c0e1e4c1c68259061a2adc1cc87110ce229b45528db487330e341c28259061a09140c081f10c2602b40b08a3484b3032c02f86070f1e1e3439692e70ec62a7a0f8c39703e2060208fc7910f1a0964908811e84b31b043638b2a8303017c02586010bde0e5c1c683850302183423382070bba15341848259158610444f08bad1b5509660c0860d00be1f940c085ef0c02017c02584670196181c12c8a4f1586207450a4259871a0e142ee854d061206042f7860100be012c233860f0f220e6496b83df16b609646dc8d5d162628c402989d30c2e264a2eec1810bde180402f804b08ce1834303878f0f1a2b0c2ee872d0ec614cc40e8a150fbd17760c08ac3072e0e1402f804b040e17bc30084670c1e18343c685dd0822368c4f08da71b561d8456d45dd8302183402f85dd0fcb07ec6d145dd8302032c56185ef0c02017c02584670c1e181c1cc838d070a177450a881d00a601a45278a451b724b5c1868b19145e18644e24181958e06041cf854d8196181c3c7878d071a0e14397872d0ade0c1a1cfc05f115e17bc300804b08ce0e5c1c282010196181c3c7878d07260e34184854d149e207456d8ad9156e0e7c388860b1b8a0ac450e454d871a0e14184805f115e17bc300804b08ce0e5c10087930f221e341ef8ab715762af456089e115ca19e4361921683032b1c065805f0096181c3c7878d0c0217bc233854d149e02b42b7872c815b17bc300805f0096119c3c68397070a0804457881d15b61e3c56c839f0c1602b40c0439f954e34d20c0cd8f179a3712056c5ef0c02017c02584670f222b5c3c18393070a1afc50e87e503020ad45718ad1012608f40568aa1073e23422a6c05f115e17bc300804b08ce0e5c1c28201071a15343b1830d048e09dc5718ae580be22bc0bb8a1e95c71e3c3c68adb15b22adc38881771a99153602f80cb0c0e1e3c3c6881d0a9a1cb49738a9f8a662a7c695454d80be22bc2a64acf84ee0b7c1234ac7872e0e1402f804b040222bc9898410958718349884aad8dde1b2a50ac793142a2ab430d861717052ab63c98791177e18645c24aa780be2074065860725ce36ac6c1870f153f00841f64a4f8ada0ffa50ecaa70fcb1e443c68adb0d862b5a3b1c0cb0c0e1e3c3c6856b0e5906063c8878d15b61b0456b40cb8ec6183c0658011042d032e02f87630bde012c2fe860f0a020e5c1c28207030617bc300805f0096119c065860d13c217f41ee87e48197183c30687930f221e345da8bbb176e032c6dc8da30d86185c59381811495278622b8da2912728745dd483f93c236e23b1c05f0096181c3c8878f0f1a18042f78397070a224c41f860b08ce082445787630e5e2a7c40e9311078a2aac2708d35240e1b9a3b1c05f107e22bc0258385072e0824449860b071a0c2452793110fb210446d58763175d293e1c6838511260c2402f88af00960e5c10485ef0c02119c30385f707be15dc55b83ff103910463c88410942b1e4c3c88a4e907f) (ReplayFast.packedGroup 6 0x484c20083b88a9b0f3c40188208a6b15542b0860489d3384c74d828d2459139626584a4895b01cc0204479820211a4076808b011e0bf4181814709c911460138002888b092411b433f89121a5a163c30508d10afe0c582be83272f540c942bf8d0e1882145c2df08d109fe0768149020e181213ec7070c8107fe2a383ec83272c3c0c941cb8956126a0c9c27f03fe064c0e5870d17b209f213fc1930e1a07fc0e5827d09d613a213ec02721ae101c16383ea83e70f1c1d341cb832607fc013870d039206f40df925503ee07cc0f682df03960fac32d85330a8e1cdc18c87310ebe13ac366828704fa05bc17b815b24c200246b889ae839707240138193037a07dc0ff84071ced064e0ff80270e1a064c8618cff1a0642f42038ba708a211142a683eb200614d42778499095a12cc40f8827255e214c0e586870cf21b34364827f0df9072e32c865503961d220c9c1ff17aa07243258027032634ec88c8613080e0afc14581bc857f0724582428b867e00240af815b0752196418982bf041e11e492c41ff83fe0a2c27584e917b3009c5d6c44d07d113a60fb8027037a19445d6868085170a2c38684eb093a0b1e27583c5089e3e2c29f8d150a6a0034806828d013e05dc36686cb02ea126428a81f3058e13a2145c4930c96009c1f0870d039206f40df81f703e607b42758bd905162e1474d4bd98a7e184c1e183c5078e11bc225861f0cb2196c4978319105a4a8c930877105ee0a1c36641ff83fe430c5eac4eb23c107fe27591e10392009c0df81bd067e192c0c9861303fd2f3e0fd81bc8a9b009c1f48453001a3dfa0ffc49d179e0fa432c8b430886084c497854d03fd2f3e30f83e3078e0efa5e2c44d077d1fce0e480270fe52f0e701800d1bd12efe1468176976f009c0de4bb58f9a0dea5d7c49900060e8c1e14bad87c612725d4c24f02bd2e9e20383e8973f1484383485990b21d2498b882e973b00247254b91878e2e3e25583b697131b2c30d8174970b06440e4922d02b206fc13b8b7b84922de616f82408fe71fcc5bbc53307d52dce0e4815e96d307d40de4b6787920f0a5b0c6cb0d921e141a48aff0ee11fce0df865b05be1fca5afc54724262d7624d8b5388022d4625583b8969f062c0b34b43889e0fa259ec3b516770f1c1e14b3985f60912593c2fd164d2cae135927a9653122c03e4b2786060e6a58ec52f01192c6e137816a96330b7c0df4b1388660ee2588c35902752c3e00780111bf2384c586c44f13592b4627582829587092411c4abd84ce2a9a550c1bf02be1fe616f87f8912b084c01d46f189560eca272c2d507350ec6002815a8327064c89584e5218213ac1d8853f20f915461778ae487630ec488692f3154e09dc1328aad225d0ec601383b1242614d41f480c91a6e1c342278f97001a405c144823b0d9a1b2c04f82e90de21bcc274c55126490ec62008499093a12ac1f183bf078e0f241d8911689cb44ac55e8ac309ca009c275853f20ea13a424c853f0956225484086ef0d9609dc931489584ca1aec39b8ae30cb51a26259849889d314fc200840720ee0ee4255849707c62a82272cac3004e34fc83f854705de14fc1f583ed01c2070427284ef09d222520e2c689038a196244ac40b06962252561c0c909d62b448878ac3154e09dc13286cb0dde44c2568c4eb093212ac5689019051208dc36582490dda1bbc35c913095a3009c56883e9089e00347cc4aff904e2182572c239037e0924571c1c302d52b5e080804695a312741f183c4958f0734206865a957b064c8614aa7860a0912550c3bf0fe30fa41e3861f88020ed20f7c40d07d1064e89681ef004e1c340e48aa104ee06f40df925509d614fc5538abd0326056424e83c507860f8c30c865883270d1415b83130fe20bdc3779261135e064c109861e9587443c979907e957b347c9798cdc8fe30c4c17b87f12516095a553d10b25e641ea550c1c903de009c0df82df225613ac36586ef221e44c454fc26704891fe612482448a7f151c24e41ef83de44b2141c44f078909ee080808e84972d2441041ef804e07240de81ef04f60a0c0e48027037e08d41708159041e1fe4275849d0a7e2a7c12586c8953f4954386877110c634ec449424ba4aa185c37786f1049619620f7c1c9004e1c340f781bc8aa316d42a848b9865a22e2507c14125b11e5e0a187968f3705043cd48e78f0e4c6a45bc14124b922d63c688b48f3b05043ce484d82824992420c05f246102fe28a80be906b1e2c473482b8f0e22da12ac78b04a920a60a08a0e904b1e4497048238f224a5a37ec7890df91bee3c486fa81f7050407d476f8f0a1dba3b8c7850ee11dae3c2876a8edb1e143b646f98f121be23a3c7870e8d01c60a2807080db0514036468f8f161a3a05ec14301791d263c387488e9b1e1c3a647458f0e1d123a5c7870e951a2e3c5868a900b20a440247cd90521f32405c8351015204642088108fd321043f4400b909a002a404c84d10111fbe42687ee8bcf20ac2f34821904a179a40fc8230bcd1ff641085e68ff7207c2f3437b8ffa0dea3cac7fb06f5002e3ca800a824704fc091406f828a01ba093c13f024d28e623c8a3893f31e344fc48e58f1e2392538c791253d01ee0a6807a94db0c9c96547c9828a1f22522c78b264528d629292c894630b4c96e4a2f85a64a2250ec06914e1))))) (q (q (q (ReplayFast.packedGroup 6 0x2e82403cd97107e1262362c7910f1e1ad425586f3004e061c30085ef08be1b144038d75080e0e9a403c7910f1e4c22362c6130c0217f40de81eb0d891da669b8a3a8de71bcc6c78d8b0822361c0c386870072187436083c28de7061c365c05f0f221e341dec4e90dc5071636083bc830f0e5c1c281c50c0217bc22f8c4113ce061a32cc05f0f221e343724655915e328a30dc2890d950f2e35f876e838b017c3c8878d0bfa17bc0e286e50dc60f2c05a8517a406140a1e5cc3d07961e340e2805f0f221b8c2708d8d23c236da1e5c6010bde29cc22f861b0c2a0f1c1e48c2d08221e4c3c78397071a0f2c28b83e3178229343508653160634dc54645178f262e841da8d5a8797100469d43218476357a0e2cbfb079618543798a730a2e0f1c3098807007216ac2088783080234ec6c38bf31b1619540e286590ed2160c19087f49a77009c1f4844d18812fee30085ef08be185401c8a730b56145c69d87930f1e1e0c5fd8d8f1b7248ac1e58bc10b061a04413834d10c21dba539c41114e6361c90c8d3e900f0ed44034a73878e184c6a18401076a29cc6aec407004e0fb46adc44d1ae935366c884071af9350e90983c7082218042fb8d4308720edc2558d4d1b1a234c24d8d7e9a9b12ac02f87910f1a1bbc6c786e309c2133424b8d7e9a870f1c30983b514e520ce0a0831f006a20ca69fc3c708220f2469f4c3d882230f269fc3b51add34ee386841100be4ad269bc16103c134d60c881729a6709dc12482429a6300241d54d2f838606ea695c1c71a1d1b2637786c897470f241e0441197461042693c05f0c11348e00e80029a4312cc24b4af1a62e1ff20c3caf10f261e443c681869a3f151424e4d178cf22bca68ad26d011933fe1f7857295772adc3c9878d15762b02600c00902b52aee33c8aba95eb36ac3b08da695570bc411d480189660eb239fc213106a20b441b88392546224c413873f0ee1104602f860915ea0e5c3c8879300be104431d83931002069c5558d411b16009c0c5878d0c8630040b58cff23f205d267fc38d070a098c1844c019b7a070c5188c0116320912600cd5d179b0bc40df4af59556104440087910f26017c31d800f00be1e443c685fd0bde05fc00886e50a0e047a555c411155611344204aaf83f607dc6444aab9002104455587910f26017c31c83c7155e34ac007839907812abe3c8879300be18ec1cb839302da069a537c7930f1a29ba555c7910f26017c31d818b16ae2aaa208c801082230b2555ccdf1a5510462088c4090bf2d2442f44118c0217f42f7880108be1044362c3dd0d8926363d3812526491cee4c6837a8823200430085ef08be0f1c226841115562f345578daa88231cec30085ef1002117c50e844d078e104457a8c4d0e1e1cf257ac05f25012abe01387930f1e190c5574af180d21e4c3c8878d15e219e457a4a739b060f246b34a6f952229bc5394a9180d21e4c3c68a8d0cf62a42565c0091a0528b6322842907f520065168cff0bfa180440083d50c8a1e4c3c7866f080210a44038c010d8a34246ba46c58f261e343628069158a19e45654a2d9002017c51643b1838e0ec267fc80119fd343e00c81bc8fb3003c3ec4d09800e0ea2683c0071a070f241d44cff8882201c1e04cfd8c8a0fea67cc1451042207c3d4812500de0dcc9924cf7821a0cbc04643338666079267ac6870cb133ce22981fb1889323e6468c8f0c0933be2b784a699d70f1c31e4c45804e3112673c6ed0d9533960c5816299c3487c0b34cc5998a330c1cd4cdf83ee05ca66ec74919b34c5c95f4cd789de1262622cc45037933461d683eb198312ac29984a698fb07d463e4cbf80a201ba65cc6370d7132d6143817499630a340ba4cad89561292652c3b909561aaa64ec56f09512d3e0e18b4e992f01cc0d74c6d865a087c1cd4be98e6a1cbc2cb8be898d731b4635839a992733ac674839a991712cc3554c83837a31fe0e18b6102cd31f65b0802724ee059a63bc40d080e3c1a638c25f1671319e114869698c30a1c62ac175031611140b4454fa4a2153a624c27702e91d0e3a185830fe930c6299828a970b13ac1e149ada54a1dc2391c265048509ae0d2826b02d101ee245807a879b1c8c35d4193935a0f340c98027180e009c5c290bf03ee05dc0e08277050e0b7c6184c4587d219443404c31848e432a4d6c3cd0326009c0e481bd03ee07ec60389ad001e004460d8f5e935b3e54006844d135a405260dc44d1359305e26684a4980f11341f68533095213848f04bf99c3a0bbc7244b0f880e0eb21e6cb0f07992fbe399872f06b627e25f5c7350e5a0cac3ae4be986621d725f3c2d10e0d2f7e2008b76970b003c0088f85161a401a3f8c44f0fe20f021e6c3cd1c812d860c5817290b3003470147f3a00e00347c244e989c20f0a205c4c9094d0f36013870d03920f34004840707d6196c32c83a9075a057c0ad857f063a1a8c42c43cd8d7e2f7c1e687f31ced0f361e6802708160034274440b839206f40fa8df5245a2e141438dec879b392c01383cd07d610162999252879b101420584010e1a2acc7288c171bd6003470284f1135a0f0c22583c7079a0ecc5b084cb0dde395a559c44f0ec62acc1e24be5899a0eda5efc1931d211fce0e48027243a10041f586590fe614cc3428607094e0ebc25f84cb0c7a18e416d87069007) (ReplayFast.packedGroup 6 0x7ce62680b500be1f742b686091aaa0fcc690849716a23542065c38d070a0c24626805f0f221e3c3c681f30dc60e7c35b824901962fd46b040cb80be1e343c886e3016a0e5c1c9838501961d8401c80c7023a193c19082b10406177428bc3f10c110c8605a841100be1e341cb838d0c120fcc5b88a9705e207845ab8d5883e71e443c78321073e1ad435b84ab049231340f985ef05e2145a2f7c5fd0bde3544469850083e7313402f87930f22145c1788d6101961d846ac89d703e618e228bcc4d04b208e46b0439f989a36fc98082588643017c3c8878d0dca09dc1cf930106410e7e3c8805f0f1a1b941c6838506121e3c2fb85ef072e0e4c35a86b70956145c10189e1055e02cc37b839f0aee0f7c55c46f793c2017c61491d68a2f1e4402f878d0dca0ab42fe85ef0a2d061e05a83f107ea061a362c1cd1a1d1a362dc834f25a919661a787708cab1cac075465391fa0254460460191e2025c45e44b992c627940668b54873315bc076421794ee246c06689a4839f23ac4d380d1134504764eb811c830f1e4c3c7818715062a543268a92830f070c3c9878f23ce215a065c687019505ee0df86530e35047e1428236816b02d4616811f03d6291a08fc217001a047c25c8c2d030e0e6402f87930f2218042f7845f02f648040e7417b8f261e3c0bd8ad88973061c616805f0f261e4437b863b031611345434399882236845908840842f047c05a81c3185a009c25c81bc82f72c043268ad4823f0e341cb8411016a078461686010bfa003c5ab818707ba326c6d0844f1602100420383b51ad502d620886010bde1f3c10b80b5030e118408f816716ae05ec64d8da1103a1b146d1411f816a061c00882170f9e017c3c987910f1a17f42f7879f0c7605fc0bd811f0dca141a08fc6010bde11843c8878d0dce05c42ee811e816b1f3c05a865482e3104451d40b582ce0e5c1c981af016a138402f87910f1a1b8c3c9805f0f2218e410b80b509c205c441f8399108102d632c8167031602d232cc7cf0cab061c4c344b9955e195205ac217072e18042f7846102ce1e443c68393035e02d425c865918921b9a32ccc49072e0e141008c2d023e07dc44e44b9882234e46448a1f151505c63008397042e01f43e7841100be182425284a90c9228d42b7804502e22a0205ac6010bfa1e4c02f879102ce0e5c1c981af0c720f5c10b801302d617bc05580b50a02098c30085ef08c230b420885f7099a0ee4045843d020212e40b88c89143e2c2225cc4b90d1902d605a8658842f1f3c02f87930f22003c0c3898702ce1f6410b8b3b0c71261e02f87930f220e5c1c9879f034e18ea44ec9872456210210bc00d09c22bac10b86010bfa1e4c02f879102ce1f6431c8c1707ad1f3e1cb83850f9e003c10187cf113a059c006800f031618042f7845f14de2a1e6a08ccd02ea09dc14686591b71227602f87930f220e5c1c987cf001e061c0d3863b18711f3e30085ef08c230b42088397070a2a1c1038ca3103a1f3c44e8b0900892bf60e4815a95d7017c3c8878d0dc52aee1789248954b1e4c3c7803915e61c3c5754a9996de03344c24a8d8a961cf242bc7930f1e215a543c6010bde0e5c1c28465040e29ba542c00902b929f62a3849a903f4abc40f4a7b8f261e3c0638679153129d625983aa8f3f10443cf8da080ab007c02a4a3b947636c2539c01f037928ee0e48d1a942b031c3c9878f1a2e2b624ebc0390c9a031a0c0c039018e1a1c0c044ef89de12724afc67b0381228692086e2900f007491a4783887e0404076476b803e07023b4c70f13ad1bd65ad8aba8de7108c1fd46cb899e1292362c1fb1549194622783c08c3f113c97843bd88820f020c3c3bd0d8a1bcc0c384110c0217dc2f7845f0ca210f430987930c0217f430f83dd100d187e1cb838d082207943c8878f0f0631d453a8bf71602073408e844308962a1c30f8a848ca318042f7845f077a194437986c5030e184c3c987910f1e17f401483dd076a10044038bf71602110c227844b0dea1b2c5cd864f0e8229f401f803d12be22843e487a524b620a2365c6ef0d9636e237ac7930f221e3c3c18039172e2e5430fc7390e821bbc37a8aff0ed50ef630986010bfa0f741de86510de6187c3b448078d0e11345c14769804e47a41f446518de61b141de81870c2610443c986010bfa17dc21c83d50ca235e42038b7d0d0e36da328c6010bee104421c85fd0c260f543b48651004e1e3c3c68d5d0a6606fc16f8a9b0e623532328c7930f1e19423b4c4110f261e443c78397071a2df45c08b7f100e1a8430b8a7b0ed22bf2362c187078617f430086130d8a0f5420883bd1b5e1bcc0c3805f0f221e342f784e10dc636c437786231642062c22f8a148d8b10440c3861300be1e443c683c309c22a3430085fd099a0f741db43bd877a1b144698a3b14e6104402f87910f1a1384546c6e3181529ce3c8878f167a0ebc35a4a3b877a1b1446983b7095610446ca805f1852302c24c46c5877a061c2088d6f0f221e3c35a84ab25ea34c468943bd830e184c20887930f1e18042fe85f70d8a0ef4469843907aa201c328c6510ca62e5a403c7930f1e2df43278b80877b1e440c3805f0f1a0ef40c386f30d8a1e443c788070d6922be2758498900f12ac30987930f1e18042fe85ef08be201c343844d17822e0c32983d5075e)) (q (ReplayFast.packedGroup 6 0x1f3e1a8816b117a05a2208c47f082212a43e784a6897f12fc1db4b7f898613dc2514b3b8c4e16f41fe41878a66061c59d8b7f004e2ec25f9c19d0c792ec60068b4119792e0e30185f908722dd25bfcb7d167705340a48b7f07de010c5c18b3a973747ec1da4b8396fe0fbc0a4814d008600345bf8441030e0f142768b9a96ff2dfc0a6814917621fdc5c14bb180322ffa5c1cc2517620fec2008bbc96ff05340a38b8300ce07ac5d88b7f0292008c00c8ced18de03ac5c082df1a5d2f8e16f82389707007c5d883fb080205340a48b3b0fee2e0c5bf8c99177b00046814bb1829a05241f9808100862cea040c14d028e0e541c1808100cd2e6e00c8c5696ff061c29980fd173603f40c384930bfe17c40a3814b1742007c5d8800d16fd2ec60a48147029615c40758bb1047a02225d8c38b07060c225d0c501016d2cee00c8b3a9737127427584ed19a92e561c5839503c22e025c1c5ff0be2180c2fc801f191d17760a4814707160e0c41f41878bba051c0a4802300322e0c5c081c3172a33a407582df030d2e56011856d181d2e0e1c8838b072a0e0c635856d18b12e060a6814900812dfe0118c8096fb009c00f8c9096eb05340a4804296e31bfc35b4b5b804e006463447bb8e72196a2eec0271855061e1c8838b072a0e0c00c801f0ada31ac64a8187029a051c0a4806707de010a07dc0fb024617543dd436386c60d942ee80a496af0c8c3a44b518bfe17c43078506967f1bfc31f4b3b803e3142433c1db02d5079e442809510cd078e0f1838903cd2c9e16581689643115c5d14b03843a11f449748a58592146c05e88a500dd2bd6026834b024d2bbe16486f895db173409d40b38166091c09cd26906aa04e427d8aec81670d64059813915db17042544aeb8a92126a56ac42307692b060ec81d3061d2afe0e881d7061d2ae619888e4955f1d3c3974aa584e605a254dc60d0c791f163e286bc952f183c3044a9589da1262549c4ab011501e60ce860d07b601e4247863c95230674306816707b6074431e8a8f891e01f2545c485151316f42334a87820203aa541c42903b60112540ca8108ae113c8a54a819f4e11347cf4a7b833a0b5c0b44a6f8b7e1ca43be4a4787720ff41da85250b7a164c240831091a716ec46943a988120ea251dcaf10e9128de2a2849a943f05ac1698166943b14742834a15891a1a624f3c5990621278613785ee93b3059c196816893af1b9437589a78a421c2a4c3c54507d9259627c84a892af0f241d5491b8ad612a2469c51f072523062ca843a917b0b3445040b386b202cc2e3813a9173114c1f648a1844a0c9c187489d833a183431f4899833a059a42bc149029649c2420c01f000520fe18480ea904705240a5808a903b120c11186988fbb181c3ecc6750ce2122434c47cf8a3a170c188479f880e2c023c9c3550b8203a409b4791850a05d23c7c64707f91e365f386d725011bde29087088bc317642ef85e10e220d0c66e46f589fa1292350c2db10450ade19e82b7257d0b0e16186a10df1189e2108cfc8c0b0cd4336875a8bfb17dc30486270d3117de32f86968bdf042404445dd967e02f229ac52f0e15125e2b583fc88f310d41da44118b2a166425343f5808e010c113807c87e313241efc08f01160b549364039807231b21cfc03908f109fe01c827e873700e429a439780722c9a1c9c03912ad0e3601c8898870b00e445c432180722762188c0390c090c3e01c839a83e70c3c1be831083e313ac1df40b583ee124201cc0b50072191c693418783d606ea0c0c44107f505c654c8a06823b033c4aa40cb802a000a01cc0391879017e02f8abe818f0bc40e0406985e247b202fcac10e1e2ae201ccc4100be182462680cb153602d41c6838500d21c3c01c811d0c9e0fc4063830916b606ea063cc4d01962a6c03487390e1e00e432780b5023a0fc40638411072e0e340c08d0d02e106066268411072e0e340c08b5702e3078454881ba818f3134208805f0f261e441cb838d070a080c53786f503c20c2468681811a8a18ec0fb8b6080d331340658a9b016a0e5c1c28069018e080c1c983f11a5e28da063c069189a032c54d8533072e0e140638c4d01962a6c02f87930f221e3c3c6838d070a1b94544827706122afc5ba81790d0e18ec11d8d58818f031c4b28aa4818f313406387610d0e2bd45ab8171037501a662680c70ec2032c54d87930f1e0e341c281f70cf607ec0348b750612061c544800f1955061e02f87910f1a22846a440cb989a02d402f87930f221e3c3c68397070a032c30481f306421b8c3728a8909c209dc10181871a1a07c41c983f515da19ec5f14393943a28520f8cc4d0e7207c46a24187872e0e1406583211512080c3c8805f0f1a1b9413b860908220e340f0818714de07245ee8d0486433134065805f0c1207cc3b08411072e0e3419081e102e2061c1c98739176236fa1c9c78f14f62a3a190cc4d03e61d8405a87930f1e0e5c1c28d0d1b7e1ce41908be307ea28744f38a14864302d43c78397070a1a1c33d867915ea2d5c1018ad907ea2bb20f9c0b508221e341cb838d070a00e4063811d0c9e0fc41f98bbd152e01a40f08aef1a1a080c5ab8180819731340658739018e1d841c683850612017c3c8878d0dc20bc41ef8d610dc613840f986870cf235643c9805f0f2218e41e384e1077d) (q (ReplayFast.packedGroup 6 0x1ab454c85910e910a460a6889b043208745198c9b16d5034e02f814d028e04f40a488c901a6033418b88870522174c2ef85d90a2a143c28c851b13e627ec4ee8a050d3e1b440fc86fb0ece224c10c821d133a144c50147678bfe051c16282c1133a26cc35886a08df717fc1c8814710c621543b786bf0e0e1a7435686fa8da317c41c186d10f011a7e0a38149067a0d0c4df82e38da607e2148c14701a603340a68887062e232409e81490522267410c82c50d3e07e43b68a030f1611f4171833d137e1b4c502861711c20b1410c814702920e2c1ca8029005e073c99281e90f6a053c3e9880e85c70b14171469f91920b140a68147019a221c18b813d0f0a0d0c1714291828e034c066814d110e232402f813d02920e2c2fc82910d3e0d9415d82c9058226fc50289b31936280c23e86d303f21d9c35f86d913f616c43b78861104e2bfc4adc6af0eb91d9e0a38149019a1b4c0fc814d110e11f418b85ff072204f4471870917ce2bfc50387310c261a746e1874910a2214c5a488270ece2c0a369c5f107061b4c3c0469f85d61a7a421c3950706080a34fc0d3019a05340a388870c060e5434f821d0d2e280a37dc749140d1a7e09e80d3019a0a4418b803b024a4c9446445138c060e5431a869a8523051c3c587891406326c50240d382920e2c2fc814b052226143ae80d301231abc356809085c7086439d40d38bf20e2c0a48291130a1d7434e814711fe0d040a688731192180c1ca89830592146c289869b1302087423e80d30d3e0c5418982e3123a24cc37d89130c2e1bf46ab884304ca1ea40f48741805201c237dc38b072a34da34fc149029a21cc10e851b05921e2434e85f1027a0e0c44988470e822bba069c149029a21cc1ca86030522261446489830592146c289869b130208743c485f907161d6c3ae869d028e23fc069834100be04f439a81f90c8e16e4172889310c6211c3b886fd0d0e19e41f68d848a2705244c187890bf20e2c3ad875d0d3a051c47f8341029a21cc09e8603072a184c37e8697108e260410e8893062a0c4c48e893305861cd43038d370c750b0e2f883830e3e03f43c04291828e052447f8341029a21cc464860306320a444c182c90a360b0c34f86130a261cdc398851b05921e1c2f8813d0706224c42386fa8d3f1cdc164851b05861cc43c38149029a21cc2f8813d0c060e541c1869b13020874449837b108e0dbc34f86fb8df61d0635f87808d3f21540a483950c061a6c4c0873700be051c2fc861512b61d043a3874b0d3e16344b984b9075e4a44399474182920e54301869b130218544ad814d10e611f428d82c90f0e051c47f813d0c9a12e43a085e7135b045405e47418bfe05243018589250625ca161c78702920534439814711fe017c2f8813d0c060e541c18db305861df40fc85b90e82184c34d8981043a1a1c4d64741828e052447f85b90f0e0534439813d0eda260410e847d11261fd442387410df91db630183950d2d0b0e3c38149029a21cc09e86030d7e0b0c30986fb108e224c289c215043a2474633898085871afc02f8db30f0e05240a688730bfe051c09e86030bf20e5434d8da913021a1c10e86150c2e1934327889312b6244c25c891d10c6211c3b686f90a260b0c0fc869d12e624cc51783af09be091c36f84a885231cdc14889af8e6226ba66ac6b112e526be02f8c4a852317c41c1878106321e1c0a3814911fe0d040a68873119204f430183950d7e1b4c49e809505761a5c4c0821d05de26bc3f38290999b1c3465ec5f107061dfa655c14d028e21f410e89d09947051c0a489d3019e254a08ec1470292047245fc1470292052c45f80cf118d017e38685f107061dfc02f4b65930603345024aff819a164450348c9828e05240a588c9019a230a495c7890592146c40f86fa80bf17e41c5870d0eb605340a381490c0607e46478c891136017c57f8215043a24ac6338b6a95ff05244a785f907161c343ad8b6f0b220c8c0a389cf0b720d3c0a588d5029a226c3c2813d0c060e5457f837b1126218c3b986bf16ca2dac34d8ca316da18c45a6847b0a321fd2651c149129e17e41c5870d0eb62dbc2c88147139e16e40a588d5029a226c3c2813d0a36209c23d847303892d9609e88931072052c46a814d113617fc1c8847d16061fd4309851b0e122db257fc147139e16e41a7814b11aa053444d87850bfe0e4409e82c505760b241608a33162e2db457d8c9b16d611f46518709189a1afc36c8b630ee62d942848afe9947184c31b892f169a20dc28c88269937180c1ca86330d35017e2fc838b0e1a1d6c0a3814903f2323c644894f16de0c8c4e785b9069e053444d87850c060e5434b8b6b0cf6087423e805f029623540a6889b028e273c09e83950706080c103804b176a2c5c0bc8a33058a1e5603787a90f292ed604a82bb176a049a647c14702921c5438881709913051c0a4870f023b04744ea4c8185960ad25e2c3b7078e2f1263ac35f041231be307878098db0be41224b69803e2da2634c1fb0d01144e289869f0df1313616b86b10e1501fe113807e89af14a426f44d189a2135c1884c4988420ff2620c023000507fe01281fe987b190c39a4c3987fa11fc1ff4c2d8c861d3c3994c298b2a10f2605c01923e92fee241869897ef17343be4beb848a0b2c1234bb188460fe245ec64717d5) (ReplayFast.packedGroup 6 0x1fd495182bb05921dbc47889030d7e2f9a25ec149007602fc06b814701a217e41c5875d120a0c642c18197029a21a43b6890108fa08743c5805f0be204f430183830efe0b9439987fd1042191c98b87a90e96193447b874108790b960a48147029622ec287851b11fa1b4448142c3832e052401d80bf01ae05340a380d110d21db4480847d043a1e2c0a588bb00be04f434e82c3120a160c18c874910a6209c28a850f0a3623ec47e89030d621b4447781f905821782161c197029200ec05f80d7029a051c06888690eda240423e821d0f16052c45d813d071617e43ad82c30d5e1acc48188fb0c120b2428d857f0e3e209c0fc834305ca0dea161c5f907161d6c0cb8149007602fc06b814d028e0344434876d120208743c5814b1176017c09e8603072a0e0c477831305820b0c0fc87350686191c1bd88930f56218c3b8867b11da081c02587c9005210f40f288f70066073a161c5f907161d6c148c71f0c11065e01d80bf01ae05240a380d10be20e0c2d385ab0b5223f40fc819711f1045e09e873a817f05340a38603072a02fc43e811708fa1a5c4e84117828e02fc01d88bf029223cc08b8ca30592146c1488585027a0b0c0fc85ab06cf0c742f342c3828e02fc148803b117e045c651851b029223cc2c2813d0586179c164831da5864c92161c03b028e02fc2d385a9139a27242f88383032f1e043bf86db032e07a63238608832f17c4301845e822f0a440a380bf007605240f48197022e169c2d589cd0da207e2148c147017e017c0a48603072a1e2c3c2878717fa27440fc89d505861a6a0cbc147017e0524479803b117e17fc1c885150a1e14644e589cd138a1b440fc819719560a441b387090e16313436c86ad136226d408e831d05820d2445b4367832e32ac0a389d103d2053443e83950706184c31b8993058a01c43d387ab0fa220dc0ca892f02da19ec10189a88523051c0a6887d029223cc30185f9005200c425e89c6832f180c1ca819683d3051c0a6887d0c060e5423e847b13a227140cbc6310d35045e01d8147029202fc4798585117e04f441387fd0bce214c3ea925b2586045c4e88c9b132604861629324822f00ec0a38149017e23cc2c2814d10fa22fc02f85ff07220e2c2fc8685043a0a4434e875d0e161c1c08e86130c1620ac326864f138e073c0cb89cb022e051c0a488f3064607a4014812083d30e2c30185f9072a07a421f8161075e18f20cbc147029223cc1c583950d4620a44d8802903d2053c0b08993058a065a148c147029223cc1c585f916ae27543ae86af022f26c41609324817f00ec0a4838b0bf2052c08b875d017e024465140bf8bf20e2c08b875b017e1cd432386070eba1a740a681490076033c435876d12a211f40a381f90f0a16b445f86030592146c32c853b0c2a25141b381490076033c3b689510b5a051c05f81f90f0a0534435847d117e146c06a805f027a209c430895f052114ee09e8d810dfa14ec40f46598dda05340a4886b12a211f409e86030bf2184c31c86fd108a209c1b3c5810afe251c6a9894a822f26bc05fc1490076033c3018395017e1a5c4a840bf8076033c0a48659124202fc0a6886b0b5a22fc2f8838b0bf20e0c3c0877f022e1afc651851b06ce160c4aa875d0e3e1a743048aef0db61b7441d894d126a175404d8af48cb302fc01d85ad019e22fc2f88149071617e41ca83830f021dfc35f81171946146c1b3858312aa1d7438f869d0c122bbc36d8c750dba20ec4a6804b126a175404d812686cf00ec45f851b059205340a480cf10d611f410e878b017e16b409e838b0bf20e5449587f5104e185c422890b0df21a743ae811d123e0c7469b8930822f17c41c18781029a0524067886b08fa08743c585ad117e0e440a3813d071617e41ca814b0da61b4449a80b7129a025415d8cc70a1e332c3438cc50dfe1d7466787430239034e2f387ad00dd02fe0a681490076033c43588bf028e0d9c1a7811702260d1c0fc89350eda1b4c4a88ca308fa229201dc0d30c060e5401d80be852316e432c403b8296034c46a803b16da146c16482910292253c0a6889b028e273c09e821d08fa1e5c07c80f711c11e5e0a588d5029a226c0a389cf0237045c08988a481f3046c23e821d0fea0dec07c87ab06de1f2408880bc8237087408d4513843a146c16483230a26046e08d81150f65144e191859108fa087428d82c90fea044c3cb403b8522034c0a588d50292253c0a6889b028e273c02f85ff072204f41c585f912b600ec16282bb058228cc58b8afb19361b4c5b581f908fa16e4289875d0e0e1a8454c86bf169a164428c868c8a27052c46a8149129e051c4e7813d0d3a1ac43578b631532162c28a8a3a8523034c30183950f1602fe34b8b6a8077034c4b9895b0522052c46a8149129e053444d8147139e017c2ff8391027a0e2c2fc839506f64afc01d87ab06de1f4c98b87d1169a203c51980bf16c6144c3ae870b1532184c31885911056065c5b5814f08fa193c0388a79005207a2407c0d312e6256c148814d1136017c64d880f08fa2daa4b9c147139e05241a7834703f21b4c58b495b8292034c4a78147139e0e2c2fc831b06462bec4ad8a98901f052c46a8149129e051c4e785ff027a0dec95f836f262e1f4c5a686a10a262d8c2c58515135a1fd23e9c36f0d3f146499245138d3a)))) (q (q (ReplayFast.packedGroup 6 0xb1416489130e8218cc5fd40f7832e17c40a3814907061c34066c711014b1dfc0fc405f832e029402f80cd05d603da066c14d028e065c05280cd110e00ec0a4878b0f0e1ecc50386670cd22794024803117e1017e0a68147032e02940668887007617c40a48383042a08740e787b30cbe19a402f87330efd017e0a68147032e02940668887043a1ecc01d8149042a073c33589e50cd22bfc0b883170c96017c41588530f3203fa07bc147032e02940668317119204f40a4838b0bf203dc2e985d90a1e145428d851913f627cc3a089dd0da21d9c0fc88930df61c3464786ad0eb103de0a38197014a0334464803b0c96052407b82bb05920b044df874113661b4c0fc811702e22bfc3988c8f10562124951811b0b6227ec36c877c82371dbc35f877c822f00ec1c585f90d5e03e661e875881ef065c0528317022e2322052c14b11aa0d8c3a0851b0f120c6c07b814d1136051c4e78197027a02945b5821d08fa046c07c40a5828e273c0cb803b0be205243018395070602941a781f90d321dfc1b5c8a90f0102960a588d506c61d0428d831b014a03dc0a6889b007604f4301839506d6184c34c44658b221d321b5c7890c96239c37e8b6f108e19a4449821514f10d8e0528c43032e25cc18d80a501ee053444d814b11aa051c4e7803b0c9604f40a48c2d197a07e43c2836316d6087407c88930bb2145442a8b630e9a1ab45b74363828e05240cb803b185a32f43cb81f88637029407b814d1136052c46a8147139e065c01d864b027a05241ba82bb05920b0439d874115f61b4c0fc85b906361abc358817116c6164428a874d0f36214c0178031104e29e425c847d0cd62daa18dc14b11aa0b243a082bb0e760b145198373007617fc1c8838b0bf220943c68b6b0eb211940b840a58296235401d85ff071617e434e831b16de1d6405282bb05921cec3c68740814b053444d80a514f2085407b814b11aa065c09e83630bbe176428d87c30e821e644b9837a86c7053444d80a514f200bc10a814b11aa0d8c2ed88e086c7053444d814b11aa029453c802f01ee29fa18dc14d1136029453c802f042a052c46a8147139e065c2c8831b0e82146c164884d02260d8a18dc69d029a226c0528a79042a11945b5878701ee052c46a81970bfe0e4409e870b12e620943188a33169a0b143e9837a814b1a7407b814d1136052c46a8147139e065c01d85ff07220dac0b887870b220c6c1b98219043a28cc5b588250cd61d045aa851b08ee00c40528a0f0f7e045420ac12501790c6e1b581710b22053444d8147139e00ec32585f10c0611945b5866b16aa11dc01885130f52202c03684150096013c18d4513829a226c01d836b02e211945b5866b16aa03dc3e080fe88cb16443c380f7029a226c0a588d5028e273c0cb803b0c9617fc1c8813d0292144c23e87410e1625cc3098a45106e20e45a487ab11261db415d8a330e761a843698b4d03f214642dc882086d703dc0a6889b007619a43368b6b16aa00c42c7836b0f8202921b5c14d113611f410e803b0c9617c430187a910162d243e484150d16012c229831b87c211945ac40f7832e00ec1b5836d063e03dc18d832314f22bec5b7866916d6053444d847d0296235401d864b0bfe01c447087ab0a2a146c41b8b630e821a3c3098c4c90531d3423b8af0857b087423e82bc903f05240a68873129e065c01d8215043a247433487b29013199c644424b88fa092c522476988ee00c43fe8809082902460cb880f007630b434e864b028e05240a58cbd03f202440a3814911e60d3c2d6811d1912160c3b48744901f00ec616869d032e192c0a3814901a2035c65e81f90e2a16ac1a187d1120a0c643a3876990924a8c3b786bf0ed11f460a581490121095e0a38149032e00ec6168cbd03f223fc1a088c90d3a04f41738c8f05e61abc49982c1257e4a8412b47b3828e05244c080cd14051df60a38149032e17c41c1877d0ed207e23cbc7490ed11db6162807101ee224a3b4cc4b188e1d8461f47498c060e5437f86988e83065c3a08b6c82e3065c0a3814902e11d0e1a1876e8e83051c0a48b648e77065c0a38149162e26d406789348e3f00ec32187350be20e0c63792808d9b0ff433dc401075919662008b9a8c9f0874345464d848e182425482a316a117863b086cc8a770bc428bc019037d12f6322842907f90b0e12288e5094d00ee01d8197828e05240778c0e817f1bfc31d409988a62c0202fc05f0e261c44504405f8ed2273a01dc147029200ec05f80d701a21db4480814b117617c41c182c30c0e017c3c086db01fa1b7405b88fd11e202646658cc70d0e330a02fc1970d3a0b0c3038149007602fc06b814d028e0344434876d120208743c5814b1176017c09e838b0bf207e439a83430eb636cc6dd89050d0e160c18c87491b52215430688931a960b1415d8174832f0b0c3038197029200ec05f80d7029a051c06888690eda240423e821d0f16052c45d805f0bfe0e441c585f90eba12f4482873303f2160c18c8db31b760d0c343853b1b52146c305870712050b0e0cb8149007602fc06b814d028e0344434876d120211f410e878b029622ec02f838b0c0617e4161875d120a160c18c84bd03f21cc41a18db31b76193433c88f711f214ec28a851911f623d41d78517087114ee0a3814b029222ec2ff813d0ff6) (q (ReplayFast.packedGroup 6 0x199c40e81cf023a26a418f874b069a336207cc19700be051c0a481f9042216ac4798585012222fc28d87890076192c09e838b0bf2209c429882b01f20472108c38b0bf21c343ac8c888243051c0a6887d027a184c31a8120823711ec1b340f780be051c0a488f30b0a053443e8091032e22fc164851b0f1200ec325813d01ee046c30980cd0243092c4e840cd8be20e0c066411b828e053443e8603072a046c34c89d0823704f408ac47d06cd03de0a3805f007617c41c185a7139a1e043bf86db2501036630183950d31033631492810efd024602f81970076192c2ff8391029a051c09e814902960244067858501a221f446389d301b203dc350870b104a271430980cd13a214643c58a45106e1f4c41382bb0b560b8c39d40f781b2017c0cb8091019e051c06889d30c060e5407b8cab0c661a6207bc69d0122065c02f80d1019e051c4e987d1023a0c8c2c2803b0c961d344288b4910924a8c0a48c2d197a07e464485ab01b2053443e85ff072203dc1b2876f0d7e1c243098633019a1a3c4e840f78d3a02440cb805f01a2033c0a389d30fa2047419185850076192c3a68855029230b465e81f90f0a036409e889301ee0d2439d40f78f0a051c09e83950706224c1a689a902f2080a06cc05f032e0244067814701a2274c01d8149132603646168cbd0fa207e46448c4a81b3065c02f809101a2051c067814d10fa08644e9803b0c9617fc1c881490e0e1c2c30580cd01b201c40178031039e271c332860881b3051c0a6887d072217fc38580cd0c26052c4638219058a1e9c3d58125106e1a3c4e886310d3e2712066c47d08f6274431889c48123017c0cb803b0c9617fc1c8814d02920454048870b019a036445f886b023603dc23e847b12a218c44a240f7829a0524435890b043203dc037411b829a0524435814711e6012c0278949022f17c4301846681ef05340a4886b1216086416283910bfe1c2c30987a70f56049441b868f12a218c434f894481b30e442ff805f01221c2c30980f70d7e065c0a681470292052c06b88691176045c47482c504320364480863111ea30fc28c847b02361f540ca812102e32634037412182da051c0a483950706012c0fe820911d9046e0a4814d028e21a423d85f10c061eac037804b08ae119c47c40d9828e052c0a4819700be035c45d814d10d200ec3258a45105a20dc95180d905ca07e438a874281b30dbc09040cd832e017c08a83910bfe024438586130076192c06686a101b205340a3813d029222fc43588f312a225142d6878b043a11f45228519106e1eac402882700e20f3c2c0857f000e0eb206cc3910bfe017c048870b0c26065c01d864b029a051c0a4814b01b2035c43488bb120223d410e847d148a146441b87ab100a01c41e78119800e000a08bc05f032e051c0a485ab0b4e07e436888fc822b051c0a48ca301ae240a07bc05f0bfe0e440488706819b017c2ff8391029203344a980911049033602f81970bfe0e440a3814901ae240c407882480bf065c2ff8391029a052402f894f10e603dc10c821d12261ecc0668741104a18cc3a48708819b00ec02f80f7032e05244a7814d10e608743d98215123a197c10c8913042224a41b9814711fe052c46183910706146c06680bd0126025404b893d12f205e420982b4819b017c07b881f02e205240a68873042a247401d8197129e08743d9866b12c616341b6864b0f624c5c066874a81ff044408c80ba81ef051c0a4805f06c603fc07b814900be253c0cb814711fe0d040a588c3029a21cc09e838b0bf2045438682e70eb232f40fc878504ae0c5a08ac0ff01ee052402f894f028e23fc1a0814d10e600ec2ff8391027a01bc3d58115022e1d04383811b11c630b44998bfd06260dea08bc149029a017c43980f700de1eac07f894f028e23fc1a0814b118600ec2ff85f1072204f41c18789059222941bd8093012a025c18a893d12f2247415982b50a0a198c32641158292053402f887301ee01bc3d192a30f56253c0a388ff0682052c46181970d7e045c3a088a5012a025c08a893d12f21dbc36f81f8822f03fc0a4805f129e051c47f8341007604f408d83cb06f60c54189891d1266198c18d8116879705240cb803b028e1e145fe81f90c860c6e36786088237052c0a4805f11860aec160893d12661b4c08b40ff81ee052402f894f032e051c47f8341029a21cc07f85d102360c6c0fc84b900de1e8c28792a30795143e08d814900be253c0b883190f0e051c47f83410296230c01d864b0bfe0e4409e87a50f564c5c1bd874705921a7438387408973051c0a4805f06c723fc0a68873072a0e0c025804d040e24a218dc149028e017c47f814d10e617c41c1831b009a24a4421871f0efd0c6e02f814902e203fc0a385d1129e0c643c380f711fe0d040a588c3029a21cc09e8bb5127a1b4c18bc74105921e5208dc14900be253c17a819681ff05c407f80cd8e1a17c41c181470292065c0b8805f019a253a07fc14900be253c18c878701ee051c47f83410296230c0cb803b0c9617fc1c8813d0e96212442988552546224c15d82c9058224f43a089330da607e42dc876f104e1afc28a8cd50e0d03de0a4805f129e051c47f83410296230c0a68873032e00ec325813d072a178c2ed847708fa11cc25c87b312d619ac3338171123e03dc3a588551126) (ReplayFast.packedGroup 6 0x164c2cc83fc884f0094001441589ee130c2524413817202321e7c0ab01190f2e1e2837b88821f1c1ff437387922e121b7c56b035210441ff436d896622ba0dac191001234d4001815b836a056a1b5c547004a0faa08fc24f023d0d9e3af871c86cb12ac25284e116cd0d8e2999212869f0024587434d804e0d0e0048002863f13b45b3431d880e0eb41d38001174e0eec5d74319879234c218bc2f124410c560048c4085d7109c18842e78aee00b2172c4ed0d110b8e24d862f059314cc20083fc858b00843f842c380461542125c78b04950af611185fc856f04fc34642b58b1e20ca03cca9100f1095e18982b68433291c1fd421586461e6a07bc21d01ed029610980a484230b34593420188422cea0fcc7870f3902fe30580be835b191462441ab835a0e3c0d541cf87a612fa0e2c21f0bed06a63238496832f1644415405f86ae017a09ec527189904861b08bf6823b0d84576411b8a561a8208ac2dd0a69044e1ab8a6e81ff167c30240f9866a166c3ad40f788fa01b43f1864e81b315f42f4857a81ab13c41e140d3854e090a068c5970eb1033e10f8200819b076c0b340a58cfa24ba048cfd9089a3efa038c60708320ed424083fa80bf1ca401dc5bf0efd00b60a38149032e01c40fc805f005a035c068803b199a02442d388fd014a4a0465e40a58be20e0c36d87808123065c01682eb028e05240cb809100be00b4068814b01ae22ec164851b029a21a43c4803b0c9617fc09e8603019e034c0e78315014a160c2c0857f120a23dc47d8667019a2402052c8550c96051c09e81490bce1d2c052890481a705240a6814710d204f406985e708ee11f447b866b1201034e0a3814901a9033e048819700be00b406881470296052406b88bb059205344348789007604f406981cf019e03562c18581120a19b447b40cf832e05240a3805f005a035c09e80910f1203440a68869029622ec16480d3039e01c40fc851b0076192c2f88391072a0e0c0678905014a20845a486630cd2240410e824b01ee1fd430988e906261e0447781610c12183c0d440d3862a085444940cf8122065c02f802d01a2051c0a5814901ae22ec164851b029a21a43c4803b0c9604f418c874b1126214c10e8215104e24040e784770cd623da038c091032e017c01680d1028e052c0a480d711760b2428d814d10d21e2401d864b027a1c542d5834300e224142c183190e96214c42a8827112611dc23e821511ee240433581ce80e300b41a1805f0122065c06881470296052406b88bb0592053443487890076192c2ff813d0c0601c42c0857f11ee23ec333866d1202073c18a80cd857a184c30a928311e901c601d819700be00b406880d7014a0d0c2d587150ebe02440a3814b029222ec164851b0f120e4409e838b07061fec2f392a325861dbc35f86c30d8223c447e80cd017a024c03840cd828e052c0a488bb0bfe17c42828093017902960a4814d028e21a423b847d11ee199c4804071856630f4161402d81221e2402f8197007605340a3813d029222fc28d82c9005a30b403880cf0b0a21f465e81f90b56046c02f81470292065c01d802d185a01c40678cbd03f216ac0a6887d0b0a1a7404888bf0a361e24325813d014a11dc3b4882707c621140e28aee814b017c0cb8071019e051c0a4803b005a30b465e81f90b56053443e8585012222fc164851b0f12271c0908147029a21f409e811513a101c60a38149032e00ec0168c2d197a07e402f88f30b5a0534435869d012222fc164851b0f12192c09e8071014a2544066836d042a24643358669128e20a408e40cd829204f445f814d10d6051c47985ad014a25441a780d308ee03e44048946814b087423e80d280e3065c01d802d185a017c29e85390f6e3672016c091032e017c45f82c90a361e2401d814d027a052406685ad019e21ac0528951043a11f4016891901a6160c2c0811d0cda251a016c19700be03340678149029a21ac052895108fa087406a8091117e0b2428d80d9022202f43da87a900e200b400140d9829a0524435847d043a20f2052c05f032e033406785ad012222fc28d8789007604f410880a50bce4b0c45f82c90a364c92052c05f032e03340678149014a242c0a6886b08f6251431a80d8814b00ec0cb805f019e08440a6814910d616b404888bf0592146c3c485f1028e04f41c180ff08ee251c333811d02261c3438780a48227033c0a4814d10d604f445f85ad042203fc23b89470cce0474335891f0432192c07c874b0226105442742118292160c2c0811d0cce251a07fc21901a703fc06940f9829a0524435864b027a176c23b89470cd6199c48f811d112621543a540cd8122065c02f88bf0592146c01d814d028e052443e88f30b0a033407c847708fa271c4e881218cd6073c18f802f14fd03360a380cd1326053443e809100be065c01d85f10706048423b847d138e27443bf865d0cce1cca090c8bf028e053443e814911e61614164851b0f12192c2f8813d071617e41c1831d10aa20e42f38543105604743ac80f713a20dac06c40f78c2e2912066c147029a21f40cb803b0292180c1ca80f7195608540e7866b138e11dc07c80cd0d3103de02f8147029223cc2c2814d10fa02440cb88bf0592146c3c4803b0c9604f407b81f90b56046c4e28121042203e423b847d08e6271c4e889c90cd6))) (q (ReplayFast.packedGroup 6 0x223e301839d0bfe0f5c1e4868710362b1433f8b9890ff2f3c60247b993561ee4447805310fd1ee60a681470f7127764ee838b072a07842148c2a93cf17fc2f881470716180c1c1802d04fe0c1a4f2c02d04fe0c324eec1c3080227741f08b7d037e0b7c5bb802c93bb070c0a6814713ba019c0f58bb693bb110458449d58c3e2f6465049d38186135404549d189a6136418849cf818a02324e6c2db139708940d749c986ae0c324e3c19b04b605a24dfc5271639269e08a870b0a4e0232450c4dd0d711d760b488a102d5160615285810a1d16b630785ac8eaf098c0b2459b8eae1d742aa859b094d058e0bf81628def1bdc287813d04ca269c25246f78e121bdc497c52709490cae195830c90bf1e044fc85c50951178e2918529094914868ec898d0a42178a2f2c1610d75175e17a82f120c10dde198875886d317941bb83690bae19e4497885f0ee126d6303866e8b47168c3ae4333844a0cca4d9c23d094e021c07844c7898e129a085cb8106220bac085457f859615fa2cec4eb050e2e245c2429985320974121410d811202342ce810c936326c44d985470a9245ca4d9d17f0a9645aa4d8d09f2126151484849af935e41cc833854520c926be871854b0a924372069c26301a526b639c86a693531bd427e82a701a6267604280b6932719ac633498d854a183c3754985848e32041224297852e097411f498381d60d641234981a23a1ce488b49798b4604323f5c7eb10c525ce13282430f9e09124b5c19d02d107160ce860d113207140c449638d761ad429582d70e111216021848500ba0fd24afc6730cde256e19a859b0eb1255e2c9851d0b760c424a5c94b076d255658e86b892a7006c20483ea92a31234337494f86aa0c224a6c30906aa03b24a5c3b911a6129a4a4c3b7076a14744f3494784ce09ea4a2c2df123d24f645c81b8926b018c07945a19872168421f4933820217da2bbc4810aed092e0a2824a8753001c1d442bd891a0af215bc785056d0dbe323836e842b1e1c10a40a588e20292100c64504011cfe3c3873e92630b7c079492b85aa09d2494c0570a66234616f88d08827027c209823692430404044491f8ae211a248ec44f15692466222816a9227089419a81e492170c9c18349038e9e1cb2429c28510a523fe2468c6687ef100422083f691eb0bbc11c48f391723102472c28509da12744728b8c8827092420948ef8c1a07a2476d26d0be60432435c44d07812116422886a91d31d3c94e486b878221ac0b948e787020c1a3b6c6470ed91a7e323869e83730a14001823b037205da472c0d70141238e22286ba91c307dc46acac311932d840b448c78f0a1e1c38c48c38c7e08b434b48b989da22e424c48bf8c8a03f245dc6ff0d691e7611c879d0e3522e61d18628916f13b48f048a58a8e0094414c49b10520faa44dc1db2499221e115807c90fb1d3c616872f0fba0e044fc487384ca219a435c18b19d521560fa8fce90a71114433484786c21e02422c6850d011efe3a787bf1859210e3a786ba907b0a1c53448338316033475f482b88123c3a414c3a5000520962ba802c9047006475f482183f6070240fc2f123e1207639b86748617151491f42e7870617e41c5830b05cd203e01088b8901707dc0e48023037920262e2877e8f470a243d14805850a0a2489347f5822202823f8c24902bd1f5e00386c28fab191c1ff45778bea17b4243857707f11f4e00d8ee2882f1dcc093841710c51f4637f86b88f9349dc9264107820e0fd23e3c1f719051b8e37f86e28f871bfc0b586b901f303e435b47c185d60c442ad83f88f7f1cb43dac3570f011ece2cf843e8f4f0a1462a47a585ae1bda3d1cfff050a420a3cec73704921aea3cdc48f00851e6617786a0886f10bc21b479783f61eba3cac57109791e361c081e08efb07d469a476d8ae20ff23b4c1fd25751d9e17791de8ebf0024691474d801221023a5c2890bc104de1aa813687cf13b40018ab507ce12723a4c7370d551d1e2f5813a8e8713b429f4741889e07fa39dc027080e0fac5d78495063906de0db82388e3f12cc53e47118032008c772470f800a1b7a37ec19107611bee00386df8032000a36dc40f07591b4e2a482f30dc106560ca87d710711b4625989568d87005c00146c199ca05d2357c4f105120282356c1af02c51a860fd876a8d3f15c41ff4181880206041e0468d88ae0f12345c2f5160d19b60e485848cd3427c17791428ccf115c331c1fb2575197e255864e86f70dec55a465d88ae2ad2327d1fb0765193615286e88c67008c710463189da235c379462989da0f0a30dc30f258a17fc2814437886e0c4230bc1911be91856080808a8c0b137c41145fd8bea16641fa45f780822ca402345e7865a07822f1c2d70e15177e16a852324d9176e07a80de8bb30f246fa4581864a091a197c32f065a16041c4832f065a01f402045ad854a06222d5c011152a3d8a2d3c73905ea1c6a2c7c7390d5516360c8815c8217042c023458580460bbc0df436b880e0daa2c1c43907e91606023848b008115fe1a8830e85d71074175457d8dde186a2bdc72506561d622a8cc411bcd150e2038bac8a7b3dc42268f768a7311347e0453582960524044451b81d615e2289c1dd03aa0c3a287c2a5048513de0fb8bbe897f235c51644b983ee34d224bc2f523bd11de1428bdc88e7) (q (ReplayFast.packedGroup 6 0x44406e409587160e0c1848147029203ac40d8579081e17e41c580950eb20e0c184802d0a661f5c6bb8ce31af6254c3708d6d0c8a19d4467c1c30b091f5e3eb8c0e881f0e2c1c18309005a061c6a78119081d02561c583830612051c0a480eb012920760038005249a342a04ac0951037206c62c80cf19c5206e0a681491036010c63d481b829a052434581c300922ffa207cd4f019e318a04ac38b07060c240168187012a04646a740958af200b42998953012a338c67d840f0e6e1c6a207c02d030e487c2078cf10d37191433a409592a615e401685330d3635ec40d80950e36191440e481b8052206a34dc57912a600a41c58395119e191434d8953005a14cc0a681490cea1cdc38d89a3038e2be24d1d24d1a39233e014838b072a07942078585038e4934688440f881e073453b40958a6a051c0a58d6d039a08ec4d18095119d254e17782f119f5197e32f849a86c70d8c0764535822e14d462b8117029a05240678b8112a632ea502c00511eb071c0af4535822e291c08b8a05195e14d4124885711ea32da502c1170a6a281416f8a6f158632da537c11713aa061c42b8a6f196520960a38149104a03b2523ccb3000a14d41248a4702bd29be0a3814901d60b7c4d540cb800a032a523c117038e32ca501c4ab075927762b689d492a71fdc1034807822e338c6468807197507be00d81ee912306440ac41178022254c4488207022e00b416f8b8118be49240068c5092a70034448802916b6254c08b802d05be27744d58c8493bb254c008889100522d6c08b802d05be26ac9248d009357071c0df4953822e051c0a480ed022e280c0164891822e00b41c1838b028e0524076830d0c8e180c00683ff0be2119a447ca2114a2014c4d04117801a045c008888f12a630642b68383071615ac186824704ee22424a9c1170022051c0a5895309c202dc15389ab1a5a13ac6a349ab8296051c08b895309c202dc1538277135627742758ca893bb052c0a384e1016e26f613b8a68935729a464a495393ba0f12448ca691809223e08b85f1028e05242fc888f0aea4bac2b9488f9856003444781870a6648ca447c2070a661184646888f12a63142447c14d0292486402448258ada15c422f41cb8292052c0e5808a822f045c60f40cf9702033c5ba472b8fee19561038b808c0b0e2c1c1856b005a20fc1834445893e02da08bc605022e051c0a4814b0caa09dc22285348ccb081c024465593ca02da302c23307160e0c01689d5060d11860a4814b099a022a104c4210769045e0068011112208240a38149022e03ac16f8460822f08cc1c8838b072a0b9c3058117035e2094447814d02920e2c1ca81670a361fdc31381e488c326f411c4209846617fc2f881470296181432a85ff0be2051c0a48603072a004400680eb01da199439587250ae203f4103846107ba2e0430482090fba26ac61483b48ccb08cc22f46559122199411985ff0c0619544f349dd93ba3012104c395070608224f3c3dd0f79277622b8c3e912308cc2ff85f1028e052c3024665846617fc2f8814702961994302c605174119962ff85f10c060e541c1889107aa004400689ab08ce082610486651809224611986558c160b9e17381e9104918161c8838300220ac22eec53301d9146e2ff85f90c09117e2ee82e78be20b9a103c89113ce183c4ee814d02920e2c30183950706291c103845f033a283c2d6851b0caa4a040f28697008618ec5f986d9146a129222fc395070617c4301845f148e081c2ff83dd14de19944d583b5080230ac04c8c3e94df3014523c00f1121279e448800f13cd28ee2b980ec941307ec58a49e793ce22440088c051412113c6154a0f833a18340c44a098be2180c23085ff0a0e0e0c1c882b3183e30245698c46935726ac6124a0783862c12502c147029203aa501c38b07060fba4eac147029203b2448c9dd140a076c2f8860308be02045be83950706080c0e1814d0292280c4ea8a071a7a3284639844f03ea2242503c9d5072a0e0c101814d029211345e78c8718a207dc448c92300622242501ca031b1128161c5839503ca05340a48043080217c4301845f0102070c5028d890c3e3282502c9d5140734a464881fd14e515e62f8838b0bf20e0c2bc49fb85be2c124f9c289155520962f8838b0bf20e0c412483f828e05241c58383073220fa2bcc30d0af200b24f3c85713b9195630485f1028e05241c585f9072a190c0f289e70caa15d228dc5f1028e05241c585f907060c2428d802c93bb27741ca838b16ea077a4f2c49f0115277613e8395071607840ef8435184920961838824937b092429a488f84ea14d23dcc2ef100d09f620080cf04fa34245ff4665829a051c3dc43f38dde26f213ec9ab019e0e741c5839503ca1994335881b03be0fcc2ff83910c06182430583d704f9206e1ca838b0d37077c55283f382c214d21f7c857060d033e4ee81db073a2e0c1f9881b111e05240a588570116279c24f83ef0c1202041c180cf0722051c1c1814b002602dc158860b0dba1a6a447c39d10ff17fc0a485f9029614d4045827309bd206e00789dd073a076c5c183f310fd1a6e61f89ab072a180c34d839d0bfe0f5c61d888f1036115c64c49ab879230d21f9c5ff0be2051c1c5860307060fcc32389e490ff0e744ee81db1706070c30185f108ce0ffc0c3887f187d) (ReplayFast.packedGroup 6 0x38c9344143857205bc14940bb8286162c05d4195947218640ca44178b72014c33f8416898b00343e040a5814a014c1a585f888fb0d1c2db8126817b0aec28c80bc86f313141dc437596061f8c23e417199f20dd41bc817088cb0c8c232481d828216445788196903708b431a8a14900f0f4c1db47d78e0a045a28dc51b1dc2073483547cf8b6e212a3e0c2dd0a5e49b23c7c35502750476051811c8ebb1664243811680ff122c03f472b8a5e0b74383471b8d8e1dba289c78b112903ee2d9809b01f511f623e85128e271aec08d46c38e1606ac0d7822524991a8e19283530215199611c849b0d461c6a0a4c627035a052410446558e2606fa329c48107b9186e0a483fc8c0b108c0f3460383ee47c2300c0071b9917fe1468e6a8bf347fc09345f1879239722eec1910792392a2acc55907f911b62d4846d07c611622bfc1c71e1d14d60e490b28a37071c0e48eea8a2708740374505899a0e32268c56f25e626cc5534461935213f404a80e90951117e0768329061110f601380191e1110de2e085c70951104674e8e3d049e398a1f7c3d107690e6e265838c85a70e1c169810c872f429c1789086872b0f241d343938042113c4c3438d871a12921c8c325021500ae0158972871b00ac4a5438b805625221c2c02b13a10e0e015895686df00ac2bf432180561d72188c02b086d0c3e01587c085d700ac1b742e780560baa159c02b0a250abe01584d0854f00ac55f427d80562b0210cc02b11a5085e01587ce840f00ac20841e78056086201cc02b0071072e015839a835300ac1cb418780560e4a0a6c02b0719052e0158384829300ac190414780564b8a08bc02b0621042e015830e81bf008400140cf971e126204ac2a7048d01fe01e807e805b190c54b402b8056061c4ea802d0292053406787f70129033e32a80958056008c04a4097889a2a32015c02b000500be21086450cdd00ae0168149029a1cac01580cf005a0e441c583950706118442b802f18d6037c1da8097005a0edc255853519ae31e206fc383072200b4230838b072a00bc63580350a6900be01684610a6a045c2ff85f1185e081c281802f09da072c0f340978c16037a015c0cf02162ffc0168535022e17fc2f88391029a051c0a483830296118442b809705661414015409790ae00b42308535022e17fc2f88391029a051c0a48383029606a4173860f055e025a0d4c2070351025e281802b8396079c04b860100562192103c14b02920224124885704ee08dc60f41a982960524044808b027a06a20f3c14d029224ec0158896839714d40a681470292052c04d86530056079a0d4c149005a118408b8391028e0e2c1ca838301da03ac02f861b0dcd042e0168bff08c200bc61740df81be117a017c535022e17fc2f884ed0a0600ba06fc6030bf207a4940843c819f304c0028bfe806b0f1c314403189562a52017c14d028e0524442802b11f900b601a802f005a09f42ff85f10c0617e4018810b087d00c601a802f085200b4018800717fd00c6016802f080200c204ac01918b100d6017802d0bf2180c067843a805b00bc30185f901be025400180350a6600b41c583830396319440d81a8839700bc2148b950396215c6a741cb806a14cc016838b070608cc0d4c825060d0256011809519c5037e32a843a812b177401a408187fe490c2544035805e00d46328b81040e10a46b681c3039635a420081490296022c2678d770f7635ec3028857172900d601a81cb1ad217e4301802f005210ec21f86450ad6246c27088d707fd00d62fc8603005e00a421d81cb1ad227743eb89a3100d00ce26782670d7500be01988eb012a00d43b6802f07160e541c18029010214cc01683ef03bd020601980df1a9e00cc0408095006a1db467182ef100d037e0198081191a025401a876d19c6007443d4081806600d404a80810a6900be0198095006a1db46718535005e04446468081810206a42208ab51ad100d601a8033029a0524103804918ca206c6b280df084e338a017c033029a0524024802f18c9037e04a8035028e05249754035840e00cc3328c651a9e35940a6814702920e2c1c1803501be338c18382ef111a085a06fc0331aca199463280350036037c6bb881d0005037e04a869d0a3615bc58c802c806b00cc04a81cd1ada23a401a883f0a3500d600d8d4f07160e0c671830705de00b429983eb006a037a019c033000e1b0c5ff8665829a052433246c38066001c0a6814912a602543028033000e00245ba887f18b900ce04a80330eda14d41c8838b072a0e0c361878f035214cc5a08c928d871b0c4344881a3be07dc16f920890d302540198b750eda310462c4033829a0524103804916b6000a018c14902962a4c1d6402f806205340a38149006623dc0178880806705340a38149006a00cc43445798a8a0faa04ac579012a23ae5ba8c64812b15e404a801910f7206c00144ef8a8a13ba018c14d028e05244d288eb006221ea40dc0051035268e00c800f1a4a07040fb8d728af31bec2bc8095028e05244d18841019e314452381c1030e008c0768c58948f003c63981f718bd268e0a6814912a7002402189528bbb051c0a485dc92a7215c62e481b90ae342a2bcc09505be051c0a480eb16ea215c2bc87d70012206c36f8c5890370bd43878c7a8faf338c17a8d7a8af3347417a8cda881f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38ec0078de90746391c17582831c710e8e00482f30d4239020c2c0090142380a099c00901b638d4300810104f6022405c81330022380c93987c1059e04d472284f10512027a09ac0110c1e13e424f86e88267002406d860104f612ac71d8011152a380a06dc0db02660b9409a4133802206140078de50266383c4b5889924fa098c0e181d1054e381c30f85851c0104ce5908e1281b7061406d813302c6060e0088e068267036c0998011001e37940c18e0f0792194470582eb07b238620c1c6f712d504ce06d80111c19036e0498185000204cc0b182410746003c0c18df105d637fc1788aab038209dc14481eb1bfa06fc11c82fb141e070c12492731bea237407a8b671bce026c06d4183801e061400081831bfe0bc411c81bf0492070c43388dd1bee379c2a5920e8307003c00081831bee101c5d68df88747003c6f94241801e37b2099c135030a090409981630f72092444b88cf1cbe0bac25e8e6d1cca1ce435584ab074613a425148cf9296233c731494b889e0614000889903b62e9c7324897830a04cc0b180010a66225c9198e5e912f0bac44b48cf889e2e8a44bce6d0ada387c17a86a11ccd1ee6099818502c625ac7318b211ccd058e131816289f312a427c889682671ee4099896b026a0004467894b05ee2c84742494b80020bdc74048cf85d6233c74f82f1000207040fd8e9a919f2d9c2708b21095214cc75682f10dc11ee6099896b030a219c09a869d00023a641e480d51d4a183c3288e8305d63a9c4a582f104ee2d9c0e084e103d61ba417d89a68267061402586f7026623744678087094a129c27085330f71060e066818325011ee65b387b91c4d26fe214869a92972aac75348dd8202233e2fb87ef8332059a099c6f704d2024c0c281c303b60a9c32687ef02663a7c753800105ee2d9c74584e1153904ce0808399193a04cc44b47ef8c9a00043f785851c620bdc1758e228def09a40c28899038607440ed82a70c9a187c37b87ef8b0a38a237bc5851c620bac7118e2b080e026230fc26902020d74507835986a20d64075435d8d460d740754241830a187c73082410492012c0c286f71d1e076c06681990bee04041618e248def000417b8e7f129608e2120c61f1cc200044338e8f05ee39fc4a582408c3f098c287896b1d2a3a341f9c4f116cd04d60c281350c3e49341398b2b07e6004470686f70056398237bc093119e3894080927287e7187c139818516560fcc0089273020249340e18001179e1bda3bdc2c31c011d5e5b38e268def384c4798e2a8c3f187c4b58e9d026a3a4c18f80111c29187e09a8e9307e6012c0c2800104d2098c73480111c2a23cc7168101063e3a7444c807903860744021864d08023abc0d48469123e14cc1f58e8687e704d41f9800f1bf50fce1f98184862737cc1898de487e72cac1398011001e49cc6f28df302020c4e4798de6826b00440078135052637ea09ac185026a0c4c433816307e6133c35c43f39d4639a41ec861f07e63aba0b1c9c724ea090c1a882a702c50f66178824086270614008826904e6098c734813507b23a74189808709561bdc023840107291bde00081c303b619347518eaf05ee0fce1758e8687b322640ce860d0c7e18ec0ed88fe86273854189808b0bc649b219fc289046d0c4e000833e826b003c008818500021f0409a826304e639a470a831301160cfe07a81011c5a044417780da8627003c09e80871132183403c804303a2076c51a833f17e504d63e089e1073a25ac4df808d01120f6426781011c5a38543858e9d02220dfc4e383c9026a39a418382ef138906160038011062606146ef829384e6133c35c87c101190616003800f1b8e004418987571bb20f241ce83d90ef637444e3826324ea1bdc121850f24e60ca41498351030a058c6f0827d11ba0fca3bdc69d000e003c6e3801106261d5c6ec83c91b92000406a8de10c1e1dec6f182f115562d9c0e0827709c207ac25286e905f6130c385477b85d64a046ea82f71bb51d5e003896b1132183413181c31ba219346f181e925023754391cddd19e6376a326c00117990c4e0038dc91bae0c7c6ec896b04e60b946ef42fb8c1e066c14d818885ef101c5a1424180022b92110c10b054e05f60d1816682f305e4110817d0ead08860bc835f138e08843bf88090ef617ac152864d11321c8c385422186be49d417b8221248905e61af89c7043e042c13e82a714da00e4120817913b10bde17d810b138e080a010c44f00422a8c1dc4257862608d412b87ef05ed25e619480e712f10dbe192836e935316f423f81168dc714ac38343af8c161b8a157c647055e0ebc2b283fc934b129c252855309ea045a4d1c4ed1645255e2e38a9c85a30b4436b895692e71ae43de808d04860b74054926e92af18ac5384953945a10a4242494b85be0bbc1788e25123e3a5a4a4c1f71a1d23de11e8bee91d70a6c15482a691af0b640d74897801e040444b849f11a703b43c780f0912f040441f827a912b1cdc353488d89c232b41d5488587120e3c13a461f880e187a43fc4410d3d05ee178817a90f701d402148698aae102a432c4cd19dd215e2678cee909733dc045483f8bbe022a412c5230115121608084848fc7113c7d7471b9762108c2208b9a88c3118405989a88cff10343dd45f98b621c6a2acc6470ab116e60578b108527) (ReplayFast.packedGroup 6 0x83c3fd8849254617543b78bbb14022ba40298126841f2b9c4ff8be111ba2ee20cac21d032901b63fd821510a225a4493887111fa25643d48053041e11ec03642b9865a0b5c085833b0d3a144c1ea89f117962f245988971027e1e1c232821b05720c8c66c45138bf20ae4367876f12ee2b845eb8bd30646050c3f481410a251b3e42d885d262e1fa40a18925032e2b7a2fccb3713762aa446e8b2487ab0cb416b810b06761a7413981df005200f41ea8939042a2cd21eac09b0572220c47d89f713ea0874426431b87aa2954513899901360c6a1eac3710ede216c43093170f9a1fec5308a2b1342223c528809b08f90dc65318a6b14a6299c48b85090f0e0d1e238881c8637296c4cc8a1911ba292215bc8430e9e1ad4089832d05ae190c337870104e203a4085877710861d3c35a82d70c861cbc089832d02160c0c3ff808a84e3106c21281170aca1dd437b40e982260e043a786b50e02190c337884301d210c421581170eea1cbc37b85691209013647c886d009a248a074c74f0d6a190c074831b0e5d03ee28487fc81d3190c30480e901f6044c112821f03aa1d3c35a87010d7e190c337864b0d3a1c3436786d70daa1bdc1ea88f30aba039c4d480c9087611ac1388bcb17262f844be8511056d09c609f81f9122225644b4893b12e225ec493897f057214442db83470cfa1cfa074c0fb022607543a786b50e02190c337864b0e1a4a0436786d50dee0f54479855d01d2039c4d4843b13fa27a447e8a0113b627fc4f8846b0f1616d40c3c511103903ee3a786b50c8619bc27088f30636044c3a786b519de0324112821f0e02190c35f866f0c961a7438686f710fa15742b480e7022e26a40c3846b01f61b5c30440fb8f96142407d88f106e217e413848f18a1204fc2d9809b0ffa2c7c1dd8b2c81f7142407d8271027e16cc3fe8b2d156223745a5427184e223c207dc0fb06e217e61a485f910b64c5c3fd89e3077627b23fdc5890e890dc650881f9120d03ee284813f0b660d1c3fe8123082e17542c580fb06e21fea3e5c9b70b6626e404d834702461f2c3e687e910c217e452d814315c126e649c81f9166926de47d81f913ed1ff63c385890ff923ce08981d50e9e1ad432184a50c1223cc36786f692df0e0448249518be617ec21d494b84521a621eac3d5090e2542482c267121523ce2ca85750bda10ea3fec7fd262e1d12285c1450a16252a474c5e90b2a1efa1a2c09b01490a3e15c816f068a0a3a473c35f0071065615c816f03291f5e321874f045206a408587330e5e1de43bb855d0fae17ec34887088faf1f5c34c487d8c861d3c39786f70b2a170407485748d2716542dd811687ab14ac1ea43918dee30b43bc8390882f25bc4c78905125a25041a4841684e326e44db89c10b5e11bc3c3881c8227210c13382710d26210c133827111d2190c3a7867109121ad44798595022e1c1429787010c12044c397887d11cd25f62c5858912f921f6073808a8227190c089887c91e7190c3a786b50dee30b41ab831b0f011a4e47486430e9e19c424486b510860b5c2f58a790dee1de44798693021529e647486430e9e19c424486b50ad216fc39786090c4a239e473869894ef38dc73981911c95282622b8a0894e7158c08b4a7182060be4075483f907e1292537ceb7039a3e22536c421258e0822523c4210c4e080450a49938912264a511c01f03f6031a50ac3b9076a12041c24181879206046814a1384e6023a4f0c48f076927762b38bb093ab040402049d1803e161a4e6c4870a560f5a4e2c74f0ce11c5638a8682934f17ac2f98cfe929711ec3fe4903927225c4363897691e71dd4384838f0d3123761a58416919f083c65f45b18b5e16c452942dd8a5e0b7438448b994260d241a28a22912f39540c88e9a8cc3167c330875a843308642dd842d071520262f685fb0a051ee600d83ea8f1f106408b42af8c8e1bcc56a91e509020aba2f0c5e124e91bde32189028db7157c2f685e9149e0fe4322843e8ca309cc9268aa5139a1ae230fc6e90dca0d5c40445e184c6085e10b824289f30a9497944e986fe0e1c12e830887b3001c36d43a3879222345b342f788b60fea0c2c5c70f1d04d624283fa82670674552411184ce090a070c267048a0b7c92440dd84ce143a06dc0090002036c30080e107b200440078e031bd204cc07a8101010e386c08884a70a660372099c00901b603840088e03026638d41248135067e391209ac00901b6038430083d9001e0cbc099801109d209d416a808b05ae38d46f481850c1e04d470d800900020e8c72382eb250238e417b8e3e89d3133c41f86ca87b3002406d8e3b002222e4701418584ee061214ac32f04e9061606d800901c2092409982371c6904ce070800901b6099c721829504ee0a8c1528e031c8a13c409981851c7638e41758e470bc2390214ac0db0012000412382df001e37a40e081fb1c81061606d80091c06003c5868de8826713c434440e181b6002430080e10a1e39140088e0309e2003c6f48243026609dc70d8111030904ce080824300220a5493940e181b600240998e1b1c6a0004008800f1c0637a447981111c760f6427084a90a6613a472382f301c113a600480db0266386c0088e0311e638ec1ec84e1001e37a4254853300020bac9198e3887b3036c0048e350266386c0088e0311e6)) (q (ReplayFast.packedGroup 6 0x12ec2e98511113e2b1457a89de80b72ecc4fa8b3300b622aa037c0930c96029c1aa810b041a1a3c485823300de2b741478b3280df12ec28a851111b101b6049869d00da029c1aa81390216012c106806f12da26244c5895d10ea25d446285b50a2216240b8406f8d1e20b441b882f25461eac98b806f0ff6026c0c3406f80de21ba04dc98f12820d242da86790ee101b634e806d0136061c43b898900a224b204dc7450ff617444ba8967124a029447d406d909221442ea8b4900da026610d868e80db25b449f890110ea016e027847c809b1d3c35a884305ae044c321866f00a622ec15b808b00fe182430680e90c26192c34e870d00b601b423585ed083610bc3df8729041e013404c89030ff621445a492cf03520834347898b127e1b1c4bd40998e9e190c337805311760adc089807f00da106c2f687bf00b6192c34e809a809b1d3c321866f0d6a014c38288bb056e02f4089807f0562019c3df86090c1a1004325869d01ee0264026809b83f203249674099a266448404c8f9a809b019c04d91ab1fca113c026409b81363f1c00d8bac81ef08547aa8f131d96026e0fe8457124501b6089874f0c8619bc07b820f00a622ec15b86b50e0a045c2b285bf0136169442182d7017a022c03f805b0f0e182430680e90c56049405d84010c961a7438687bd087600a410a814312061fec2c4806d10a24c5c1388b491472142c43a41439d562f6474440f78e9e190c33786b500a61c1445d82b710860b5c08981170c1218ac37b83910ef207540a1874f0c8619bc35a80530e0a22ec15b80bd1086044c196869f04ce0c1a04dc8b50b821bda02dc8430e9e1ad416b81130116190c02988bb0c121834074862b0cde1c1415b80bd024a02ec32581870136045c2d2805a8137192c3a786430cde1ad4029870511760adc05e88430226049405d86090c560b5c30680e90116061c30985ed08361efc158872901ee2f6c5798b4514162fb404d86c711b903de0a380f700a319f40288374830f2e1c5968ad9114e06545e0405b80a61d3c35a86430c1218ac02d8b9707762f6a02dc74f0c861ad402988bb0c1218ac3378705056e02f409280bb0c26192c0a387bd00b5051e45183bb1161016e10d813f105a203402d80f795ce0eec564405b88e219f4028845901ee0f8402d41458e6616fc397413f88e21a3a092c64301f718b430440bd88fe26a40a386f681771d3c35a80530e0a22ec30986430cde210c089832d05ae192c34e870d01f61824306862b01d20adc0a2872f0dee022c10786930b7611ac2458507012604fc05383550216083405e812514b229ac5218a2b122a23343c28511057629442da80ba824b1fec232890e817b213c428812516921a3c52088cb017a28a20a2c6130c961c3445a88e70b8a270c08b850719de11ac24580930ffe04fe09f85d1028a20bc98b874514a216dc4d04145828a16dc4458a45149905164cf8255132104fe09f890d147a222c5268a4914a21644288824a827f051409f8a65144202944d04145933228640528a56827f04fc3fd87fd109214442ea8995142e2bd444440fb80a61d3c35a864301f618ac30440fb8e9e1ad402987051176190c337811310860b5c15b80fb08361a7c08b8565072225bc61640fb8e9e210c32186b505ae014c45d8a9b01d2184c33781130c961a7438682b1043a11ac245818711ce04fc07d8a4b133628fc52a8a610b6e0c8a07dc0fb0b5e16cc4cb40fb828a03ec5d58a50828b289c4cc8a1914920d1452b413f827e051443c4187843a11ac15c805305621d3c42186430d6a0b5c45d8a9b01d2184c33781130c961a74386872f0116083c45c833b0b620c6c16e8787068e1b1c4848a25030e289a1a3c37114b50cee5258a63147e29545308a5d06d216d4191c5110ff9087602982b10f7a0ae43a786430cde22ec15b88430d6a0b5c54d80e90e0a184c089864b0d3a1c3408b85a50b7e15a439787ff011622e418d843b00520acc01e830100ce0c8c525899b14362974540821d01490c8e16e8215122e1b1c48442dd94d61b1c51542b980a61d3c321866f11760adc42186b505ae044c37b8c2d0f7e0d5c2f682b302850ade32188e88563014c3a786430cde22d4252887c81d323dc5f783510561022e1a9803880b700a421d40538e9e190c337884302260cb435a82d700a61c2416e89630bd603a404584290f020e0402d408b82261ef44a8803f011509c649b86c712c1087614488e2841f039c3ff40e98e9e190c39786f70d6a210c16b80530e1217ec2f989630f4a19bc08980e907020754482857102871ef421d40e98e9e190c39786f70bd617cc42186b505ae06a40748429259d03a64218113065a016a029c74f0c8619bc4218113065a1ad4380827101d2014c093c31100b5014e421874f0d6a0b5c0898643152e19bc380827101d23464196810b0eee1cbc18187ff0dee16544d483550d460dbc19d86bf0c961a7438685a50b760adc18d82b9041e087402980930f81014e28484170282162c0a1812714222bdc5f680530f1611c43e741278f0a1dbc43087cd104e112423881271415050e5968bc715b21dbc3f58142843b14243fd8849254617543f3876f043a0c8c09f809b024e1ff40a1844915b50c8e3c38907141a0d1c4f7421d8f0e2cbc4a18347168d083e19682d702160cec34e87c10126) (q (ReplayFast.packedGroup 6 0x1ece7118603216d1eb601a83b48f5714243d24745812a0b7c3a247a98c3e091a3d2c7a31ff50d9e16f83668b53423408f8ffa874b009c2bc8003074a28da2a7cbbd175901b60c881c902e605d40f6889100da06fa29ac535246e42da25bc9eb095112d62268ba288df1134422434f880e0d3c97f879f242612d425b846f0b52153a3d1c44d03ee21123c3c7871c5d1e762768d1e8f1f0f1c3de478b8af22d4c51b47878e06168c3c2c7030a0a38923b7c0270ede484a3c0c1c9246d1de6699815c8ee3006c00147038e0638823b7c1c90cab195432d4715889a07dc01381c10e2a0fb23aed22d1c4d1d6e1788b048ea3070c8fb4745a3e207dc715473f83ee113458a458d84921632394c27724591c9e013840700123342381c7031c35064e7119063032613ac393868920dd1c9e37a804c8e070d347114193832641aa380c1c9004e48da374c4dd00990e2e139924d09ba1f1215ec60f0dd2061c0088809057a0e2a37bc435167913fe3dd873908023292148c60b0f7a137407e83d307a20ee445d81950b3e198408b829109fe0eba37ac4ab115d168e2d188ae8daf0e1c93946d584920cfa1d5c4ab07551b3e507808b11311b0e1e183c717c91ad60e491f68d531b9439389c88d470674922469988022eb2349c3c701a91a3e1fe8c390f6519f61228351048502460488457089e468233bc0270af1117e22f80f28cd30e041c483088c9b0c941844639838e2522315c1f7235518960e481c71e35152e2a2854b210d180630082f105de42d2300d16305ea422a2fcc2df0d410ac637b85c90561176e25986a88bab2fd489a45d39d1a064471d455f934a157c253409b86a6026c18645d188820fe2272c5330f39132e2418626829b132c0a684e487670bcc11c414d829a0eca068c645005e06b406886728b9b19144af438388b60e0a19ac6730cde034619a80d08b8b453c39c91488b7f1ae42df86b4866303fc3ad833102d516fe198875a8b770cb40f245b7899a128a04cc0991e7e071c8734099839a02622dac1c916d116ce2ed808e8aab107c3c74425884a0fea205c555081516c62108a15145916961e384788b472e445c2459b8a8a126c2a284ab1005072e08b81cb09f612a22cbca030de9164622b83c08b0f0bd42c3458b83922a822c4c0071b91161e2a4871c8af7001c6e3415b82b605ca2bac4b307b114e6123832504850c6e2af831a884b109420d81168a4719a417a82f1210914866e980051c6d147e00f80231edd145600f80231ed105f60be810a8a2706640cd810a868b17ec2f683448a171d4435b45098c522e4454a415782ae08e2281c1670a03070c326401d803a3ae2260c1c902b112ee39b8c8a89432a14699817486cb09dc121431986ca0c6223ec59b06622ce212bc26704ad11ee9248acf14d111ce2758b2288d709846364465848e26cc1224021899a00820dbc009000606dc8fb44498ae203ca21dc5230d2501ee01e807a882f0b3c936440f85e23e9217dcfe1089e469a15ec51f0a05068630381a10e0618ec44c82fb057a227209bca070081038e033800d026e038c02143d598720ff42128116872311cc292838388ba045a1bac4c109ea12821b8c2f50d410da60fd89d086bb108c1d9434b804e007c7cf4349800a374219bc3370b450d1e211876c868b0c4433b433d810a09a493783b68677230c31c40f7867603dc7c9433b83ea07ec88c4323907e023a18dc553022d00ee37f83af0dd20d6c01d43079d82071c7c24217842e49d205fc6ff0c1602fc31f848d07ad0b761c0835c85770074207428f89aa2552059c0b304850146147805085730b6c36142b7854a1482158c6430f7d0a3e04987a2828b05140b541138bda044a138c0270b0d095e26e897284ab09a44e7424b85fe260a10ec60d17e5086e4d381fc842b15b4929420f803e2f3a106c0090c01080e13388a083fb16544d441f98a4a1d720efc5970af5065e2e68846832b1bfc35a83310fa1061e37485c50dc905c623c843503b60334433881b252a05120a3c48f110d05160b383b9076a2ae440d86768167003425280b31339050e40483828283006c2bc413f876e10e209cca6f038e072476241278a723f7a089c5fb10120aac28040f783ee3ed205ec51d104902ee76e82851e41029e26a804c814b1d3c35b409b8712080a04cc1c91df101be442927280db0cf412b405b801206e2029d04d050e407a028cfef050e3ffa026c74f0c861ad4089804d04520144304862517f50146089804d10860cb43a786b505ae08a408587d70c86182431286990bea17b42fd87090eee1b5437b832d04e612940ef8a2d0ae901363a788430c861ad402988bb0cde1c1402681450e661cbc4fc838102260cb4093404f8b8a1ed2026c0530e9e22ec321804d009e1bdc2e287be809f01343a786b510860b5c089832d0c8619bc029870511760adc05e808b00fe182430680e90c56049405d86130c961a7438686930b761ca4107846b0a02141c2498cef012601b402d818700a2162c02780a700de12ec40b88130f5a2d2404c88b3119e2bca037c5150a22236a028cb8b17a22cd4456819515bd013e0a0869d0b16013c10d813f106e205425d851115920144451404f94162e5c4598af317da0d2c02785110f0a1f3a02dc0930c9616440cb8849109e21442ea87e710222d24037809900b6) (ReplayFast.packedGroup 6 0x2843b68423046214c43e2800d0b92432486b84772009172671a893d1c050a2e00f828b038114c603280a1046237a44a2924884630194050876d08461a7c2208231001a14c455a8e088b6340bc23b91868a631db400687c508021e543238acb0a6224f47088e13039207dc0db8177046a06ea298ce671c0e398c27b87e68a432ad480d42318eda10742118795046237bc2da8e7484631a7c2b884670686172c00f80f31bf237dc16f81f723c5078e00481ab908237b2062d2ff0c5e0f1c2558530814302843fe8e1a8143019432380a108461bcc22080c50c9e0ffa062c64700ca028421183fd0aca1ff42d88de70b6a38a2050c7fd014238840068e01018a13b43ab40c58c8e380471584f70b9102863fe87a50ffa21046f3406580ca03140d5876d0ae21f140f18421001a08c470184ed050a0284087851b926208ea118cef321a207dc118445b839a25220f1c1e3087f083429041e380ca03140d5876d0ae21f140f186df1dea24f40068ece83c7100477990c9000e340c866843f1002434a0d5c7fd00ca386a062c0650ffa191c06281ab1d6e3b840fa869f0eda02bc22084211de63bf42488f0101fa3bec95d8efe835701946f481ab0d3e11042b881e284631b1486741e3803201b20d5c7fd00ca3da40628a470a362da2062c065018a3adc77a801f041a000a062c0190006001c290406d83ea0704468880280cb05b403687cf0c4a1a7c3b685710f8a117422d842103c615541c2880700ca018c02e81ab0d2a03cc11882df0352031404682490e1e08e46e84809850a06e40aac23702aa05d23e7c6250eda15c43e7870f1ba51f3e20080091a061f3c6ec843f0c5e12cc6ef47cf80320d0a3e2c5710d3e0c1449a443f8c8e10fc30446258ffa1c3c6e545c981fa38ba036c7fd0e1e17243b680af10121084312880b0e1a1f143e78c53189e3b140368ec28f9f16d46ed47c58c8e03f43e287ce8c4b3aec3128b6890131c3c40480031017007c6e34809801214822e4c70f0ffa3ad423d8ee50b92191c07e883d1ddd17263be8ee8815f15c434f8647015e0c1440485c90e6920269798305162203ca401c01f03ea015a057c57125e60c1405780f28ffb1ff40a9880311ca380a401c00d0ffa054c6208de905de000492347fd82a61ff471a464f89a6193a1bdc4ed06f51ff60a988811c810f2e27583ca8ff7110455a460583ee18122acc1f50ab229a23e5c4bb0ce118165ee8559959e07020a9c2eb0f96054c62080090c8e181473843ff8c8e15641fd83ff0aca0b9a2acc45d07060b9c2ac415382a61fa601187d68b6712ac24a85b282a71f2c32387e90c621fa40b681531882002453b8cdf1ced054e3238c410012054c07e8e7a82a700240118cb102a648dc73b47e98f961fa432387fb08461bcc17b844108ba0e1432747fb8fd2003462080091c111fa63f487cb0fd7108c32386f307fa159450a47e99882002472e847b1bdd197e21081ad0c4e14cc220865e8fcf03f473547cb8f961f9c5238ddb101637723f3c3150a4231023ebc2ef02ad1f3e2d18eca8f9b071c0028aa08ed3115c3b4456b8ad6494a3e5c00518811f1641e85b51ea51ed60a992368f0f3f2c37e8ec08e7f054c5b443918722186e56a84230c361bca1c8cad523ca1bcc03883908d1f45443be8fa0887f191c61c83ff0c160ac4347843f0e661cb42f487b48d071a0c85c46c79c560a36711828d006a1e1445b8bd51c3a183c0088ffe8d07183c83f428d9c3612e40598e268327388c70d834d0a0a3882059c7871c4600d4305860d0166420c83f8bd520f102ce01a860b1c5e1e1c05981930b4642920c9ce2303ee11345ee86830d8e4782059ce23006a182c0c980b30f9641c48338bd520d902ce306860b01660d3483b909d21321cfc84f40b3a0be41c483687c517ba478413b828d09c202cc7f641939c4600d4305878703261f2e1a6909d21322f5484941938f0e00d430590710326419a3e2d05f20e241b405a90608f67071c55047878f0e388a3d2c0091c411e1e71584b7889a478427084b68ebb13c4556470185e2055a35dc18b0b5900d638080351c46380445b8e2a806b1aec01a8e251c46003c0108de68e8b009c148470385e2009c0ab46c389e21b0a380c01100691aee35d8e2082af000c0ab81be8d77388c01a867d804e198606d80028baf0c341bf838106a606c42d64393889a1cf21b3c249047d0a462268986806b38743c282911c4600d41b3849301b20e4c2eb819103e606ac718854514660bc470f45d79c46418483982f10c0641b21c9d0af0a8a2d047fb800d07250d9e94083670f8a12e47154393a15e0e4c7ba45a9848e14e414c89c913ad0cae26e8267153e19f419586ba8a6b10d41dc43cd89ba099c1e68a9e86cf41a4854870121550a463c38785006a1c0c7118e1b1c4e095c1488e310eba151413b8299048e0d9c4eb42918e1a4a046088c0d1c52009c036403585221e143a28e230f0e1c0c01a85351c4638c42d482f124421eca2d4c7a3211914d601a819581fa237c26e81950cc222ea148c7850e8a388c3c38703006a124c4d79061006a41cc2eb82910cca41ba148d2130802237a01ad2810f8a00d414880270a6a1e8c2d44291858a1e8c0068f76806b0a443de80350f491f16836906b0f7f07dc3d5c44d18891d163c287030f0e388c3d587451c45)))) (q (q (ReplayFast.packedGroup 6 0x7d446a4889800e1142402c7a71ebd014e40280532029220e00480071de120ae63b882a910329dc66f90d690fb072434547b98812001c1d68cc10f7121e60e6923690ef009c0118e2290eb009c00c8f3890e30bd48ee486f90de2c548c192bb231521be8c292bb231921b6043833290c30b0c711485d84d2042a42dc0071ba9215e66f8b4f041d214606d8840909f138460b484d8ada0202424c4e10945211e2b687b68dc71b8c31d4843845617da41fc81b1cb920de85e80051e0d20be796857d1e51209e3fa8e4a904b39740048e34903b2e74719457b8af637ba3e7c7cf1bd1193e3278de88b131624704481b800e374240bce7d000e378a40ace21000e372a408ce7b000e3782404d11b000e3c4a3fac00701b6373a0aac28702a91f1617892228e5305a44e5816a8d37023c199c169066605aa2e9c26902d1167e63b83e88b1b0a243fa426b84e609ac267828f1a29160e0d189328077182c01d41058be60412195c14f0ba5080e101832a81a3108406842dd86fe0b72169c2d905a5110e00084428663167c19843d58c8a0f522abc4210d350de620f8378882f02a420b453f8c8627120a1c49f02850fc6296928c815f1f14057405b829e016a074c2cb01d1041608283f0898f155c26343e78bda160a11ac05b1c75035e95d900a80b708d41f380d700b50b46136926e846b0f9c11a805b80b60b4440880090963141472e42d180b60b44730405b89621634004805b0a0a12e473b405b80b6141473944b185a2016c74684b91d2112be37e9150869f003470642d1869e0f9c11a83e7069e035e02d80d7001a0b4470742358322000411a43e788a20f9c225c003088706440ad434f80b60d3c731819119be399a1a7c811000214fc1a7806508860644225817504ee1d0c97986c6889718147424443873a016c0328e8109da30dc61982031d3a2ad424c844b088612c4257854d0c51163602d80650b1a1144740453f80b614fc39480092272064466f913c8e53114440a453f901214fc39492f28a7f0d3c40a84ed00ca14fc3634815869e2024032831f1cdd1636032800300461632404c05b10120024739480988a20f9a1a7c80909720d3c709480980b6035c0068e0e8eaf003480d45ff801a40722c6c6c70b1a2a9a1f3c05b00ca3a021a7c00d01ad0b4614281548517182c237405b8516035c032805b09a2219442b83e7069e003442b8865069a0b44704434f80ca035c02d828b09a2219442b83e70192124c3868e5d18423074734834f1cca399c3218bdd081603f42ff43e79cbe39bc743824f036d016e06b806500b62024013800d07ce3834231c28508c50f9e0138757050a05541f347578eae000a404c00d1011104e018841290132024705478f8f1e0f023c0c00d1c15016e06b828b00ca016c7308aa704920c1473f8e9103ee28145db8dd703860b1e54380cf80b2275202dc0d70516016c4088001019e0b1c1e9c5a31cd50b1e30592811cce1e0473240cfa5e609dc002800d102a13b45ee8ddd02020b1c06787b50aba0f4c1e88116902b00043abc7571c25016e02d800900021d5c73b405b81ae0a2c032805b10211c96006902c80b720541a6805b1c1604a40018019036e3754124824f02022a1c74380ed05be1c949118b711d1120562288e6e90231144408481384960acc256810a90230a2c0328e5f25e609dc5ee8e848f6b15a409880ec85170a2c3da80651022141403286c70f6a0a2c40880091cde1cb473b48118002200c73f8e911017113432c8bac9007002473847fd801a40e2205c00d1c0d072e20581ca8fcf0034709472d804a301a027c72d009e1cca37bc6f709d63a223ebc0010ead1ed603286c70046035c14587b503fe00343a18e128f6b1d5c74247a389d613b481a4763801239ba3abc7b519bd0a2e0328c410d8d035e06b828b0eae00043b18df50c2e08d206bc06501ae1b1c3ab87630f461f3c00081010b7237dc0e492371bf116e623c84350b7108d60ab817302ea08d40d988908f9f00246f747a38ec6193c3ab47638eae0eee0fa83ba8eaf2104032873f88a237c234ac6170762371a2e4c43508f204042dcc3d107e9054e1e38152830b04042b78c9d073211a405881848ab312ac30a428b8ab237b403280d70d8e17242ac8e5f069207d43b18533051515662e4806501ae1b1c2ac92f3060a16e4327c0051b8d16e61638a870ad216e2312c27b124210d426b45c988a2019406b86c710823e7c979827717ba3f0a2acc06501ae1b1c4de92f2884f182c3d140d781ae156421380090a0a37ba213c0650ab2109c6f8455981ae348c0048065156614c62828e6e85a3047c73c40d781ae0b446f943cd80021f5a168c0d71882002400080651be237bc2a3820796ba0faa101c203079a04443de82d10c1107fe22681fe81af081c62080651cfe1d8c0fa844f0002015c06b81c087771cfc0b942078e820194620820700020bbc4108e84840f019462080010ab2397a0a9c60b167d02861dd8a7480cb0bac032406d87a62b52032c0651c7601940368153014214c42b8876d001a108c34f82071ce2016c7064531814215c434f876d040e0194118cdd70c723a420a9c06d00ca02842b8869f0eda081c3e28e6081430bac0a980651c4901b617580651be601940a9806d0e9a424c0a485b5214501b634f85710882007c036406580ca) (q (ReplayFast.packedGroup 6 0xabc71d40df877a037c1f0828d03fe38ea06fc433077a009c22683e100d20324006820b01be08141458c151c7637a471981fb08a210fc07081011c86248c3448b01246e138c273840305690a2e1de8433001a0a2c06fc0db01be37a2145c44d1c6a38cc0fb8ba3092238f41458e44886701a471b43bd88e60ef471c8e3b0bae003c70d84331c650ef623980691c72003471d83bd0a2a37a470d80111c6601947238549247e038472145158a2a38d46f48e1b05de208228bc51500050ef628a8f8320c61e6486483bd00ca004485e44739c7201a428b84730c35195e06d80128c3738ec2ebce030cba37a22dbc6450c1111ce71d8473015e08cc71b800f0ed2380c27686891c66390c27b81f71c8a182c37f92070f5111ce0078e351c6611dc70143bda1b63e0c22b81fb08e60ef404a4517890201a400685170b6e004471d8e331bd2007c0708e43247e30c48ee45b79f06004423d90bc8a2f145c22b86a1078a38ec16f84eb012a391228bc43f0dbe3ada240c00d0022233c7238de9144638d2239cb1521b101a60348e40880b050c28385c701d90f463069280877b0b7c41042af916e380a14ac4cd0d320ee20e7c39b099a09ec30a82d5052901a6034811b889a046a034c0691c71046e32c8b0081af006477b40699c82291c0348e3e80db0e0c3ea406980da22d403480d7039e23bc08d41cf80da035c034839b039e0abc8f28ad509560f1c1e8849b0a660ef45d843d1801e12020e7c4731b9a07342c28e3d19ea10043b68e1a80db38fc0e780d700d210141e8864701fa145c03683ff0c35145e71d851708ae07ec62d86c51e010f4608d8ad5078e0f442db8591001e108c2408f9107ea1b4c0808f688b6f2b541e390eb0c520044807411b8236145e0078de88237288c0fd811a890343bc5118f84880b073c06b8069080a191c28b84230de60ff42998565001e119c71d84810de2126a28bc405001e145c7c38efb0b4f073410745178d0e22ec09c8cf50b0a10043b68f68880b11cc202800f0b4e0bc437085330e3511ce00785a705e2288c75b81390a2d10160078472839f035c034856b001e073c20290f914463e220e7cbe5039e0f4418d9252880b15ac23985a705e2101437045a7a1e6199c7c84473a206288c7c6430f803207345e642038e0a0cea06bc0d71c69067e39c865682371b14781406981ae01a4861819f21a101a608d80d700d242ec10190c70c8e15ac07e88b3217d080e5118f7f001a400c2828509217d01a652381f700ca046c06b820300d243e43b386c520e6121478140698236035c10181f708ee0c3c23980691fd911ce178800d0a2a477222dcbe5039e0f441bc8117063613ec2db430f81ae046c1018477090a0c3c43c8ece861f003451188d08407080c867422380323b82101c06521aa07dc24b86c520c23bcc0368ad5078e0f442c883c11f021104187411b87c21da408d90c3033f019487f82f1171a4924806800d1f15046e71980651c8e0f843b4847714462f0a06bc47301ae080c0cf800f0c1e0a942eb9285048e14e4282864705be1aa418683530b5a046c1db84ab044641b48748aeb21fd088e3508de8833f11cc06b820304660f843b4860b01fa14140f48645033e41b487490fb21fe43d42a485a6833f11cc06b820307c208cc3b4860b03d2141407e8645033e116c8f284ab0fb61c6a0cfd0bf20ce125c87740d788e60a6410a846b0fe6003c06b82a5048e0bfc085819f0b5a088c54d83c71c8216446f447f3815e291c239823307c21da4242819508b643ec87f90f51dfe00640e681bf0ff213fa22dc60b1c8638fc3f990c708b63c0a3f9c7390b0e09dc5ee8e328b0f090c45c87a888e7230c28288c504ae1fcc007860d03d2233423988ad11423da47c888a30b0d233687490671f0a0dc487747f3918a14143f98257119a233e0328e32919b168c456d071220a440445685490dc2291c87b47f3a1d242fc83390ed00ca43bc1b884f70fe5231628280af118a003c00888cd11b2168c7c7865d2021233687490ef119a43b2462c8c3090a02bc5238505119e231446cc5a321f923162d188c490f300648018879201523467bf8eb702722522462d0c511a243da242c42300da2b543fb848507a20c3e462830e91a3116c78048cfa1d242fc87790ed09ee401c00688cd94123e12461c23307c2230c3b44473a0da43f423990fe91970f1c56a48c588ba277230fc6ff0c3d230e28280d69143115c62d40d7801e291c00880d721ca228487840d79c76035c72047f7884604043fb89e107e9035e6f4845703f62ad406b48bb88ae31a22ebc60f03d20a9429c85d7048d05362108379029922e612486ed0d4d22d626e91e49167168c86248ada20a0bd4838484990920f12440c4c30abd05360a686268ed338e471988811c6a1da471e48a19f0e197480447699c8222843b48e37063e2162450c8ad0ed31da430280191b9a00348f280311c051da66f48769148e38fa440ce39114238cc71d8e3d042a15b425484e116ce2202450c8a11c7122c626691e49143228471948ad9bd2115c5d18e36884b19141c184249157189c53686530411229e0e18b6891473e443b08f8e9143390470d843380ca125c72341078866041a44fc2df150d05560aa8e7a88a7009c407845303f624a4350488f8e023a5a0aac15500051a6e139869a9117) (ReplayFast.packedGroup 6 0x48a0aec0310012008405781ad00220a94121824704920b7c3a680dd02ba008c7ac40dd89da0a94121824900121a240ae802301ba3de20d6c02100621d340578009035a31047bd41ad801213ac323849d0a6606b44778df4835b0f2468183f703e104f63a68031806204f47d78803108104f60188def0062008409e82a5048e17e473b413d806239ec275868d1ced00c637980311be604f41628e7e827b00c46f981491d220da4747403180620d2432780111bca232c31440358dee091a018c02106ba004411184f9006a00c415282bd0f1e143c29a80870b7204f2018c6f11c1600c429a403580420d7411184f9054a004430780050c9206b41e692850e4600d412187a9027a1f0430a44f98042004427c8193079b00040d6891d0a8e482c709422386ba088c45f88aa84470f84010835d079a0a94002850104461fdc15e8ad50c6e091c29c926b0b59088e00882a50c1e16ac11180dd0b5116ae22b81fb156a1a0470786871c2114060028ddd06d2376a1aec63106ba00042808e890ba23ac21aec00506ba3aac32e85aa86bb13ac5c288af0d1a0f1c255835d1bb918c6002863110f214042d548798a023a2445b8eaa8c6318c42d584eb0d1a21960088e128c63191c318865d1bb9211e0e3868a8def0b7c52f46f38de61bda3a4c0111ebd1bde4208df28de7210400886bb8a1237922abc84108a23f1a280c4eb0995048e8ff812289971a341418e848383170409d415d838205740f586ba85db17042b941cf805e132c2ab40218042037a027c4a9094e013c255874880d71b7c78a4021804201ac176864f0f9e073c3fb8df3069337c40088de5116e37e2176c06b00420bb441283490fee073c0088e5f1cc2381c45b8e6685db01ac004802105da1bcc21f8011030a040473e888d00de140449946f380420bb403581cf0736001443286f685db01ac176880300121bcc32e8e7685db0b14176478f800a00043718de305223772176c02100d60bb4002822308ae1e3c37b80110fee06b473f46f79bc60c5c6ef42ed85da1ecc01686f10dee39fa176c0050446115c00081fb02ae0b7c02b89d1021e2a1c6ed42239d0a1fdc6ee41ab85da4962035c1ab08a201ac11180211082211c6f84223908200841118df11be622ec6ff86571b8e0bc411c824902021f940088878917723bc3b684011bde340c6fa4223908237c442082231be522d63fb8ec0844701ac4208021044637fc3fd86570c52232c6e347fb80223792111c8ef0ae21a7c32382228e7f382c737831f1d011bce0088e088b57004470b422b845627522b5c0111ec901ae03588410e7d06b6742865d1c1501ae03582eb1082060a09cc3171c3101ae09c8021108215ac0358fd11fd2195c76481ad049209ec25585aa8ad737ec12781b70c8e3ebc1e683cb1f710f363238a96835b2fd47f441399082008409c81ad049e1c3c5fa87f71d9906b67f486570fee3b2209cc5710eda06b4211813917521b7c76441839bf601ae18b8dfe80430f343798e1f1bda20941a4800100d6397c0c180211cc1060e48e818280d7108c2b5806b243a3982035c7fb0c8e01ac73647fb80221e961bd8e068de70f3462088411ed915ae0e4856a8d07132c1ee456b829239921e6c3cd116a001400087a503261a0c6e5856b0e0238c22b5c6470ad61bcc3fd8e24879b0f3445a48b98842487245ac8410aa11a0e0088e008723181c1c845d78bb208320c9c16d006a388c0c9828d0d06175c5688f76916737c46fc8de5183637f2456c1010ada03c41aac0ed06aa186a451c615125609ea168c4dd0f7a09ec1688614911b133c1914879a4e60dfc30d48238ada0ad408080ed12ae234a36bc1e10bce1b5a037c38f00dd208629683dc8ff3009c41145b395d616cc59147f38386083a3edc479086a0404021848f07e91f5613d852912411ece210876c8b43191c2b8876d0b4203c23ccc5710d3e03b42e588d28f2f071c0e48ed88e9704a4075471b801a0ef2378c0051ba9029613680a48dc700146eb46db90ee06fa32dc1c90cb5150e8dd91bf0a8645f20f7c44d03dd1aa691085c31e6d1a660e38f4680db013426a84db084a159403645578aae252c017467b886a237a32cc30d06530ca493940979cfe025c748465785e2170a0a0c4090281189e09885728c370c2419286d68baf0a3485245d185223aaa2e1c0191355145e00c87b28a2b1b8c31e448187923a02239cba31d19035e01380d685ef13c43a5414d883a0bda068c14d01a110ce305863c867708d485f42018be617ac2b940d18c4e080406884cb08cd088e61c84670bd6279a06fc0df1c81083644683c281bf083425b80de841b38e4111843301be01a419d865700020bac106800f1c8e20740fb81c1246e0b7c17a81c3058e386a19dc33b01be10cc201851688cb129c50e84a8880715b425484e1094e12ac1d683d7878a10042e8433b8676000c0118e1a877b15b425384a90a3a141c2e186da8677037c2b684330952129c28e84ab09920e0c33d83f88447088c71c80df00d2003419d80110f9e11ec40e433b801a000441287cf05d607ec0638e46844738e406f8481001a088c15a85168447037c00680110676088c001433b8ada2134232864505be1a8446842b58ada040407680b115390abe22b87968517259417342238046088a0ffc3d70675037e72083bd01be))) (q (ReplayFast.packedGroup 6 0x15461a48df089cf0d247cf442b82e206c463e83ef8f1637fa14bc02f02e200340a4800d03620a5a1dac2ff047d0a5e131816d02d6070c3948b19052d0e2e21583ee853f467463e8fd4805f291c017829f001a0e2c17888e1111637e21c5c17103622a041c583c1078e0ed42008bad1cbd0e2e7d38c7d22950a7e0068dff18fa3a2a0f8c4dd249a1ef455288df04e60e2c07f8712805f05740498263005649140b581c303b209f43ac829f047e0b7c0f886db041218d4017424d849a178427385408a97142476c4541a2a61424811424d8bc20034126854105e2222c6fb454186923f82280c509207513e65d2904689cf3a9c5d28e1088fb06c40df4461804e007c7e0437185e22aec8ee8fce85030d246f6424d86923e920e6c35d01be0734140824c86631e9c17882c32446152c7fe428182da192c1988371001a0a04230847d09971e9c1a7447d85e2168c47087a70a96415a230ce6108631424703428188fa139a126c64b039a05b4198846106e237fc1268fa105e20b0c60588b51ee5093627c8ded18aa0a0413c8c610e720bc437088d50472231c38c854103ee07b41268773193e4a921b2c30f1b8d07360b6864b066211841b2800d0bc2132c273800d0bc207343d38431090a0c3c76b41cd8a023c640e6894922a914062429155092e421a265c64b001a17840b683310996140473482f111c215445c68c0b1db5154621187ad20ad140600685e10a1214042d1854b98aa0a0413c873905e21b8446387190472238446a85410ee609340f688631992224a280c00d0a02151e76881cd12924092280c485204a125c7f844cb8bc2132c3d38e1889971424814436582da192c198846109963f541b28fa1061e0b0c76084851ee5132e325816d06620d946ff84cb09f33ea417888e11fc5132e0b6864b066211841b28dff09961b4c28084f91eed1406242830f1d8e13e617888e089973e9c0fb84970d8a3db42428eba86630cc40d644618c96118426585470aa2139c2a5864b0a8e132c2a8846109ce13e43d39157228a1ce42808ac704d23c640b4855985b224822a8c16d06e1151e23084cb0bc2139c2a3854b88620f322a3c46109961784273815d09f2151c3d391448a8f2e94280d1570e722b1c78c810124e6092419e85590d5513e680f903920960bc401387390dc214cc56381bf1dae070c080846902d603b4192894e89cf45643d3904e89971184265859b09b3142470544cb88c211f225fc33324e511f62848e1888c311840068df288cb00347ea446188c200342cd8df088c300346ff41f184c60bfc0f8443185860fde3d38ff487cf092449043cda2ae451484382f50a961b820d6d24d154a06b411288d686e3098c0b581690e52089416682d906fe0e1c0f2823f12420c321b2c263248a062c1b2817486d305d4370827716f10d761a480de866313743de8aa511be09cc31b83310d790d260fa8c7f16d10d062c18166862b229c0b542038bf6080a15ec39d1055014e1198052855f1b8c71d41078bea041a111c883106d07c60ae83208363007c3fc41ad84e64b420d2c15b217d05760d285d280f301e40184021829e00820adc00f0061050e000815a81cf0bc42a2866481bb17a41f340d185e21992049c43109b20ee202fc1f5103d015e1c28807022d00c606f8021804200c404982a5048e118402f814301ce015a049c0d10ff600c4068815d0286037404988b281bb15b425484a70022147406e84048327301c7da414381a205743e7855081cf050c073832282bb141401840d1802200c401080d109a206b40c9850f054a017c12385df02b9064e0c981b1003e301c8208a092085064e2b684a9094e147420284cd01bb04041de40d1835a008401880d108c20a9412382df0d42384a068c031035a03440c980dd03e200443af8223109e1a3206ec0d1004200c40d681f12532217c00880dd1c15034601881ad05d6219400880d10012348c15740d181a20abe7ff8a0920010346068822386e240da068c8b101a21e5c10741f1802206c6559903c835b00840188093035a143c152805f0bbe091c0ae8021006206b402f84e1054a091c16f86a109960a94123850f0492183c2c082eb0f520c3416b838106a616b40c581b1098222fc75041ad8e9a06b401881f109c213c425284a90a66088c266918e8447115c0fd880f13a20f0469591a51e7216948b841f1835a1a340f8828322d907c61628e84835b1d3400f8093006206b4426856d0c8a129c2328437099a03cc16f86a114be461a0d6c01f004200c40f884e109e2129448d8223055e06b48c74223899a42720f8c01f05d61a340f890991162034477690b1000a162a0f8c1ad23220bd42e18f2b14be12fc8c341ad916203440d680051bb906b62c591cf108e3d420aec05701ce279202fc2a5048e12a402f898c827b001428b41238a66020206ec1fb101e1dac29982df094e091439887350d66190c23e4057894e143c4b2808711a500c6018800908a204f402b8df0819303543a44057827a37cc018802102ba1d34091860f054a1ea4152824705be1bb412182490022176c6f280dd0e1e032427684990956015a091c03100421d340d6856b062a13ac45784ab0d12048c1a141ad80120b9454a8343188212ac091c01900af379c6e389471bf501560fd8457003e1a3434084e700aa015c4e88a450682) (q (ReplayFast.packedGroup 6 0x238204dc27d02f9024e30a833d04f5017e90e816b0ffe486a017c505005d01561c58056805f017c523805f00aa00bc04982970f4e026a049c05500be00bc049820881671e9c1a4834f1009026e0498e60812f00640138ed48127178402ac055148e017a02ac09301be017c02a8097013619ec059409b8136047c23c800d078e036473082f104764884142904a81b3467443591c0816702cc06c8703232a1bf4799411f816603642b586571e7903662578f18816746e437e8f44813707343ed887701361c04347409b81b23f5204bc0550126026c04b40ad801a412204dc00d1cc23a4423b8e0c812f015406f823102da0814049805501be017c3ed80b310ee07cc105809703ee026c8a287012339026e2268a8d156e0bbc8ac40558126037c02f80550136047c056825703062aac14286570355047e23c8535086a19ec00683c70956134c109811f15d6388c080879b07b9047e8d7914f023e410a109ca37001a09320c1cf3b0dfa468a056c59b0e1e378a04dc05501be017c04d88df080219ec0c781828137015404980df00be026c10980ad04ae0bc43544213842615140d882068427063c1298212813714d43ed84ab01362d7c3634257a28e1bf478b42538dfa3b3204dce2315d63f243be91a280ab017c06f809b00aa11e400683c706c618a4705424d8c523862065c6df1e75026e06f805f01360152056cfc901963cea04dc5350fb612ac056409380be291c04980df013608c412682530886142430287e684a705b41298639112e0ec2129cf351e9e1d147a4424d8362084c37e877d1d7e1e2c7664213831e3f6431c8ec2839b10ac0e383070efa3cf20d5c00d1da906560068ede831b003482941838362060c37e8ebf0af23b320c1cfbf0af23f7204dc09300be037c0b6809b0fb6060c43b818d1f9e3f544388f72831b1df492491b905ea428204dc53509a610d423c83dd0ca617b424780430202021c122809b01c5060e02f87db08f637c45af8de681b31df416291948127017c523809301be01541184097a3320b147e740558a12184c02a87e70c7237543a28de280ab14240d880970c7207dc8ee8de31b8e2c2c02a40979d0a0b146fc409380be060c23c83c7086a14d41c5809300ae0f0c1e084e10882025c2d581c315ae011c02280d90212021c02c85cf1392091204bc7db0166025c74b41838a6a12ac23c83c70c5202b42e482710f0102b60598a7d15d63a2a02fc05f029e0734126405f81be06340d5818306ce017c05684dd23ca0eec0068e990dfa152a056c2130159060e0d5818d01be060c1958afd0fae3a420c1c1c90b6a1604006818309ba1ef446f848708020f7432d852b0e6e1af41248891032906ae06f818d03563a64109c4b91d4106ae26085b508c2064430b800d032b1424707418d831a037c74785090426063e00f8370831b063402f80df031e16d40c187bd032a0f1c2068629170a003470b41838a12060c0068e07027304e470a4183830637b20c6c05f01be0634747818f83923a5c3458e25090a08c20c6c18d0a123844006829e831b072412b85b508c206340c7850908161a2c0d5800d1c0212146e486391c2506ae0e4868b0b6a184c6018dfb1bce067c3dd84ff090a11d41298dc70c7206ac2e1440b8b7237fa1b3d1b322a615ac8de40ada392456c18b91c481333f741788fa280bf026402f80df015a3a3c1958afd0002223c73040ad80be02b426e87bd11be121c1ee85f30a5616fa056c09900be037c1b381c90b6a160427c840b1d023a1c0568e5e8817009c52f879d05e2102a27cce6d1d5e02b474f409980be037c04c8e8f09830cac230c14302ea297c13b8b7b0981026604c83679d06009c753879d130e113c109c5d11bed02660e482131d02110c37b8098842707240138a5f246e0b7c74d8099a45a224413b836680bf037c1098099032a1ef41e388df0802017c2308e8f01be084c04c81950f7a0f1c46f840100be174c230c4611d2e1dbc73f44618b4a2e1473588750e023ac202fc40d07820bec2308fcd22a6017c8cb446188c22e148d2440d8b6a37b4128cdff0f8a37f204cc21301be094404c8251001a1034280915309f246f2206c5a51d263a5c18b8e6084a309442d4421384ae160c06f82130133103404c8e8f1bae3a4c74b867f1cfd103620685d38a1217460068e10881b10342848780881b14242dc876f081a17360068dc88b73003470c4213853e084c06f45838b06037a230c4610cee0bec1f445838b0616a42d581c91d1d16ae73f8e9704e21a2c05945a98426465c1628fcc8b070944280c00d0b4a14041b1c58304e3009c080827105be06fc0e18ad713aa100402c83628b4b00340e484d9004e06fc16f82710b072d7c059427188d22a1c960862684a3084c23083711f823f7c1488fe0842716d410981f70f5637c2109c613039216d46fd8dff180637c40cf87bb09fe09c423a821304a609443d045819bea37fc6f6856b88861c02215cb690f0d0eee1dd842b0c2e0ec4762442b96d21df434c43bb8b6a1a521b8c3bb00050a7e23d8df6852f40e408d90488413082472f8e8b05e22384742420984120a5c178879d11c2384a14bcead116e3862104c2090f3a1d148124209a05222dc8b3402f805e0a5c0f8842114da08241dc86830b990a5e14b800d02e206c4215829f06920dc47d0442b8856) (ReplayFast.packedGroup 6 0x4567ec800d20a1044e552818b003602ce3d38cdf04aa02ca06cd23f09660f8c1ca405384ae014a056c26901822482029c01b00a500be028802f01b2044c0568647001a0472056c01b022a04941e480ad233609c48df40ad850e03545ee80ac824b46dc05a91b4822b003408a4113803639ec1438bdd230216748bc40d9805e08c400d820b005f00bc02881130c8e003406c811d823a0a141bd8bdd1d21047670987671c1e380443f8ba281b3191c00d80d922f20dec81841138226003408a84731d222f7422682852071045600d8115127a384a08ac1f717ba0a1439f87ab1c21044e00d800d1cee03665ee82851c1100be00d802f03de044c32380d9031605a40b3824904d20a9c5f1877717d1044e62a80d9031605bc0b381c306920b0c6878eb481b30d2466f80bb85863dda017c11300a200bc0c5816902ce092413482a70eee2f8c5f48607257a275a017c051022602ec0ba827702e605b401780d90202045416f8239049205a4394827b0112030493c4115950e11a4299849b093a12ac2708615022a047437340d982e607d406c8ba3058614f2089c1130316059c0e18c5502de06c40de411382e607d410440bb803602cc0c5816902ce02ec092826902260a9a092c16d01ed044e3bb824902ee09dc4eb860717c62fa205dc18b02ce070c00d816d01ee343c6e940b382da03dc0b9405180a22a941398113017601445528273249a006c05981250c8e182431686b90d6e13541ff8912824b2a940c58cb500362a940c5812503fe46fc14b919a83ff2a940d1827302ba0a3c0ff81a904a649b4126808c84a704a43a58a87066509360ae927924e6248419941ff90ee1f240fb862b114a42e2092ccb5231e45c43df918a8177014455282730176044e3a781250d6d02ee028801b01662a940c5924d03862da465a8cdf1fc902ce55281a304e6057430587d10dfe1354285810b0eee0ebc372811303fd02866308e1680a70d2412940518166028402882570176014c006904910a606e40038f40817702ec37d88e105be0bbc14b824d127a00346308edd0f2a3ffa14bc44d004e11441e083a11759014612b80510f4e02b4029c16d17ba00340294271804e02d42a1405180a202ee3d38c61001a4162028c23302da1bec47082df05de0a5c1388647001a31541e580bb123e014214bc1f70f561244752427191c20bbc16f86fb0499095e00d800d18c21e9c81a40a1816622a4050424d9c4609343d3903f1daa1fb491f424d8e961d940808533247e3cda050c60b03d2093405087a70fcd028630581f7014211bc16187a70236388c81c88e11e6604a444f40a183ee182c23781f70f4e21143e38001001a40fc0508688849b182c0f4801b049a1e9c12ac00d2061093600d800d03ee08ec3d585b084771e9c81540b38166191c07e82310c8e03f400d823b04a6093412a8287115e246425981c303b63f8c4a48ec884ab3f9447082c305be3dec08d891f1d95094e6308fb88477215c41e864701fa3aaa118c01b03de0d241618c611ef507be32385710eda1a7c61c84670b9617a43c140b3803607bc05988a918fa08c411d824d9fa602d47e7423b804e08ec1b687c71fc908ee7f180b51fcd08c60b680f709223ee2059c64301fa0d247de8fc71f8a02cc457421386923f0c08d883319bd07be00d81ef0417082c0138c7d0f8e3ed47f18fe506da3f3a105c34918c23f1a0f7c01b0aa207bc63e84271fc507be63e84271f6a3f3c7ef84b30639079e0ae82a70681051e1a48fc481673ef42598fac8037141400d402f83ee215200dc02f0036051c11a805b0a12216200dc0b3028e00bc2f0801b001a06b43f58e610a1240745af8ff080371784059801b1e3217840599155023700643e3401b83ce291c2f080b302361424768901d204a006c40541e7805e1784059811b03ce191c2a0837b0a8d079e08d85e1016615042848ed1203a07bc812411b801a051a02bc1010f6a035c1c28b130c2a0edc02b8820816700bc0598147001a046c11a40b3816600bc3f58147016600bc0d6800d10ee0b0c3d38e2310163fea0d6c00d02021ed406b83850125035e216887a816700bc02d816d016606b406f40b3805e016c059806503ce0abc06b800283cf051c00680b3023700bc02d8e03050a13b420940b3828e0034059802f028e046c105800d03ce009c26c41e78a12079c26c420b8ae2191c3b6869f1872107c22e806307060e14079825505be0c0c5618320840f009c00c8f3283cf202c709411b823600bc0e6c05b01bd046e0a3811b001a07341fb8147001a05b402991fc839b168c16187a71ffd046e017811b0c8e291c0f3818301fa107c20c8385076e2084425411b90c2046c0bec2c31c55051e017805b01be17840a3802f00b6037c0be816d039a0d1c1a48df10026009c6f98101040e14cc23480ed05be028c1f3823883e7074415381a902562a1a041c083016d07360b6802f00b6037c0e681ad83e606b20e6c213039a082c6f94213805e016c06f8213029208c2109c02f00b6037c0be82130463073410442138eda10640c184670d3d082e2d18dfc841306c43e38df8828f07346f64049810e051c02441f389ba1ef45528273197105f60be802f00b6037c2f08280839b00bc02d835c830717a42b28775117905f6017805b01be047e1a482c31bcd03667ba8fd905de))))) (q (q (q (ReplayFast.packedGroup 6 0x38c20bec02f235e00bc8a7802f05860d243d3923f1c463f240fa904282f71b4c24d8e23024f14cc05dc101129a11a2059c26f03ae05aa022c1930036039c05d812702f6076c43380cd0492098c022913705e202cc8bc4045943e009c0b68bf5069215e47ce8401192e01120bdc01b02f645ec8bb82130bc244da0bdc01b005e0d24013816d0a8a15e40bd826302d205ac0e181bf05be08fc166872882f710040bd80d103da44ec13486e102d2156429141278176006c0738127046245dc4338263226e0bc4429924902fa40b2118c01b22f60d247d78213226e098c0b581c303561a2c849421380360d247d782f10f4e0b0c370902d212607d629992e8824f02ec0c980270036039c0fa81db10ce098c2bc840115ae049a0fac1930176151400d80e703ea098c922816b0316070c51b868b095609ec84d8369212d07d60c980bb0a8a0574013801b005e039c1a48579080207b40bdd13f02f646220f6c0d122763e7437082df0a462a1c56b812f054d02ee00d802f0bc20d247dd91430f4e02ea0c9c0e7003600bc8b9816d06923eb40c9816902d6070c3458e23124206ac0e888d6835709ec490810102ba0a9c09792730186137c2c980ec8327092413185d482fb00347d740e78bc205f40738193229a222478f4193805e0d240c9914503da45520c9c4b3152a064c013830b02323c8a0c9c5ff1f3d05f6073817d03261bec7a14193805e05f407381930df60e947ab41959fd2003482d41938df63cda0bec0e702fa0d243d386fb1d82003476b41778f4e1ff40bb417d805e12cc0be8027146e31f43d38119032a3b320bec02f0df63cec55d87a703563afa073c02f0036039c8c9913f22f645bc2a282f11682222c819800d1f6d039e017801b01ce450c89a9137031a00343ce901a81f7006c89a9137001a406c45b913c81cf00bc00d80fb1e4a3c9c0738f3081f700bc00d834901f605f4017801b22fe2e94392417d803600bc1a480fb003205f4073801b005e205c001417d803600bc8b98ba504a503ee7dd8fad01ce3eba05dc00d206d0176476927280a30144516805d1505013e11281e512260e1c5b881ae805f00bc175802f009e13441318877048609dc93a82df03e902d62678a12809f00bc0b6804f016a08ec940861102fa327427084fd16ce05d473140b5805e006c109802f032602ea027c23b02fa013c11881ed1ccd013e017856f0692190c07e80fb016a013c12488c902ea07dc0068df882fb21dc3e3817d1ccd084e10987a7046212dc89e42138692084c0138c0704aa3ed2109c21304a7003481540b5816a07b475440b5a35202d48d6423b817600340ba81ef9cce07b472f41758f4e05d40f68e1282fb21dc3e3817c8327006c00681931cca44d43df913c83271e9c11d84b72061049e43b87c7227a0b0c84c40bb805e02ec6778c9d030a12ac27081b103260d241e287c7024e0f647634193805e006c1a481931f5902ee43b83490f8e02ec7d340fb899e1edc9268aa504e6179435c872101f500be2f0802e8167180c8b5402f805e02cc73041ed804e1f1a059c5e104a607bc0f6802f02da009c63e88a502321f1c12b8fa7211a02cc78e425782ba095c8468f1d0202219c0ed84ad04de09e608581a904e304bc54342579eda3aec0ed834084a707bc0f6802f004e1f1c39d915e8463452c66f818b0236033478b420ba28e082618f85fe83df07bc01782090c8e00343d24209805e397a0ffc2e50bfd07be017828083db07b40f7826324ea0b7c1218277004e07d60df81c30d8107be017801b1cb907b60f7802f003617840f641ef805e178400d818c83db44d4323800d06f6406a0c6c3491f3905de1a48fbc82eb1e9c7054125803e0064759411d803e006475e41158362000a089c2a702cd036616981ae8167219c0ed80cd020209a425681ae80a709f40b34051945a2a0c54584bc805f00bc02880b300a6036416183490f4e09243258c61047208dc37d82df05c20ba413c811317460f2408a818b019a3b740068eca822b05cc66f86230c4207b43c48471106a20e44498ca7001a334a089cf4d20a63f6c8568129150d0366325816902d6062c0e18b690f4e05d40b98cdf04f20a1c0928ba307922d9c2d786230c4214342388835105a20c44068819255e116427980d90df102ce017864300a202cc089824904e609a43d38349022a062c066816704fa2f8c3bb872f0e6e04745b384e102ee063413b8c54831b092437386ed0d4e3a4a0bbc24919161bec76d800d1d910476124811d1f960034822411d99161bec7a541158d7e190c325817502e6337c13b8279022a2e8c1e48b670b5e188c31084e10dda14343428471106a1b9c41688310eee2064957827d09e61f2c37c411380a205a40c5816b03862da4433864b0f4e05cc66f811517460f245b385af0c4211c441a882d101a11641d48ddc816700bc00d87a7069202cc0c580cd02ce070c62a801b02de343c75e800d1da500be0178051154a062c92681c304e61a740898b69023a05d43d38cdf04f20a1c0928ba307922d9c31186ed0d7212ac1ca8e9509c61be441d880d08da126a092c18d1fb5047692681c3154a062c5b4811d0f4e337c824800d1f9d047635f924d03862a940c58b6904e61a740ba87a719be09e408a8ba307922d9c31184e30dda1be435c883b0956203424d846d0729) (ReplayFast.packedGroup 6 0x343d385890006318443a40e58ada293c220838309862122044c04501060034082801b0112011400687a71c161ee46e44089801a0574322856d077a259425484a709ea0e0c08b83f90912121c21981a3049a09bc043810b025e03b2041c01b01060d246f740838502047c0448083008a00bc0b680fb017615b42a88027005e05b4044808301f602ec299920f004e011401780bb0ada14cc1a4819507da070c0ed82fb081e06fa044c045005e05b406c80830682079c05980bb0386076c299856d002604ac54382df160a00bc0a38b691f921b847e04083808a00bc0b6808301110366068826a811306c400d8349011103462678273079e1b2a05ac273066602d2041c56d00262dfc04183d501a1020e2b684fb12ae128c22f80f301da0d4404140d18ada12a425380b110da03b202ec05d0219032e131824524c60a641508658808b178402240898af6000a027c6d11be901160228e61008a132c022802f009e37ca035c6df1d81013e55d8e96808b01140658089154a062c139802f003605b402783151f3a003480d806b10ce03446589140809f2a940c58273005e006c0b6804f10ce0c5406c800d01a232d43c8903481b305b47dd82f101ee2352027c01b005e0504552818b02da00340278cb5206a20440dc4089819601140448aa5031609cc017816d01b2039443380d11c0e32c473540e581b22a940c5802f02da013c40d80e50df632c479040e58dbe3b4206cc273001a0c546f64089808a24f40658aa5031609cc017816d0112036443380d1196a385a06cc93d249a070c017816d009e318482e853b1db9013e9268aa504e6013c45f828f0c8a194415c84db0d6e004c1c180ff07f502260658273008a00bc0b6800d0112219c068831518c237f2068c273154a49343e180f8811300341398315249a070c017816d011231847f5853b1d9502269268aa5044a09cc027828f0c8a22fc15c872901b21adc10882d901fe02241fe83fb01ca110492080b68197046400d80cb01a2406c017801b00d602cc8a189a309da4214093849c80d720fc03540d180360464065800d0319032e0658119005e006c0bb8e7d005e006c1788aab04720a14124903301a215240738ff282ef382414281b91556205a0a0c11d028206ac7dd414191160bc473e40cb803600bc08c8045001a05040bb805106923eec7d982f10da608e40658f6e82ef04740018817157615ea0a0d19315763eda08cc119028239a41728e06828300341404119808a04640a080b3008a24f4017801b058605dc91f8533097a02ec80083311ff105de82d8ffd05e22b0c0734141823202cc006802f06920b0c6fd923f0a6602ec6f34119927a00bc00d8119001a24f40a084b3247e14cc0bd8abb02ee15ec32286cc82f7205c420840a82ef2aec1b28df6828337ec55d8eae8233162400180191b9103ee1c4838704de075c35640cb8492039a022c045005603ec0178045249a032c0ed81c3003604648a2913722b2454c01384070caa483a08cc0fb005e011492680cb0166070c1398119004e0b0c0df82df02f60e5a08cc0fb02ed03e6394865105b603e207dc02f008a493406581db0166070c139801b01f62da408c8141004e06fc16f817b0a461804203836b0cee423a0bdc27b01762a1c26d82ec8283006c0be9134823300bc92681db038609cc00d8119004e05043ad82c3037e0b7c3f2873b21690506013924d038609cc3ad82c3213e06fc16f87e4823300bc05982c31c4609ec3ef80ba81f700bc022924d0196076c0e182730f862da407d8e5f004e04647368545241e3e948b084ef0fc1046692681c316d200bc00d9143228205047ce40fb805e011492680cb03b609cc3e181c301f61d6c6308eb081f7032c022924d02ba00bc0ed82730f8602cc00d80fb02f6040413d80bb24e6136c2b9800d01b903ee63091b0819703ec7308045249a070c0658027179a04620a0c4ef0ead03ee0658045249a070c5b481190a8a1d6c07d81411d762d040068ed081f7011400d924d0386032c08c875b16d203ec7ce41198196009c017801b03263c8c08c9142832700bc022801b102e49340e18b690372102a0bed14704123e7a065c045154a49340658e5f0316070c178847d037e006400687911da905ee178817a8197006c017924d038605f442d80ca82fb3c9489a853b22e505ee43b85b31c45039e13d89210a52137c2c985990176075c56b40458bc207d40228193004e05ec0be80e7016600bc0ff915303b6082c0ca90868417125c8aa41ffa41e049c1e641f5832605f40f6c02703570bc4572419581762f7c56b419382f605de0bb914482f701140be83a5008a05f4073817b10ce09240c98bf52299064e433824917ea0d240ff8f9e82f705ec0a3914d0f4e003481f417b808a05f4073802f003612cc5758e2302f617142738c8b0492082c0d5816a82f70d24059802f0f4e05ec81d800d1f8105f60738045005e05f48ce9159032646f4017915910a631f4232904e8327009c01787a7058631f4907904f214e07d47ea417d808a039c0be8195019a062c017819322d2214c82d8acd001a3fa20c9c02f09661c7c7368867049200bc24d82390a660b7c0c9419581ce01140be802f03da45a463e87a7032907b6013802f03da06fc0e1816b049208e439d916283db0b7c38f84b3005e126c299819388d2)) (q (ReplayFast.packedGroup 6 0x37ba0bbcfb11ec2080c7ed40c9a4fa09f40bb406b805a08d40358dfd115e12ac259823080d73f4c0358fcb07920322035c031033a036c066806a846b37cc6fe83d11bde08d411d86e91bf508ee27586f507720edc21083c704762f147df423b8dde0efc36486790c3908d63218fcf1fca08d42d18fb4846b0dcc9428fd8846301346fd422185420aca108c10104f6248429484df0bd217d42ad827f0146234a104c2090062037c6f5866d0095082610481e71bfd08260e28ded07660924571868a838b08240e282110062078e0ce81e2838b0714108c2131bd507161048031138e0844306819d250a1454110889d091a07140b3829d04fa319a110cb9f125e1c1a104c505042637ac0189263042637ac1088dfb04ee0a8c15282091f623d743ae8fb88413084c6f582a505460822109c233009508461198211009637aa108c02b0061012643380cd08f210d40ed80490a69082e00c81aa82f305e41ab85130b5908266f28dfd04070fcc6fa41f58bc2037a0f7c0b30175079e1758df1096e37e20f1c9c7054a143c2d6802b048e05e436782b683b3036c1d141cd805e073202ec05d03270a741da4053938e0f440c9805282ef05dc0b341038eaa076413781030671073e16a82d902d1066628992448327066413e85130eaa1f720bbc51304fa2c6a0b6d27d04fa05aa0a9c05b0012006c73e414d803640da0a3c00d1c0905162d18e58824f1b7c785411f88861c0402540ff9576012a071c5091c0902fe2af8881099202fc08b40e187fa2a241fd40bf8636259200ec4b301fd005e7868ba31e0d005600b8f6b002a3b8a00bc017003902a60888267153e02361a8827b011e0424186404b81c6012c04680e1017e078c08f80a900120d0c62084431c3e04040068e631cc2381c54a837b0c5212ac3038645078e080c1ef411f8e1e374205fc0e3011a012c05f811f028a049c1a141458ada129c25484ab09c20f5c317411f817e038c04680e10096051408f80091882387a08fc11f001a399c70384f71cd50516071808d017e0384004804b073a0d0c22181430e22398c0c5871b02a60832093c01f00463db2070c0e3011a002402d804b017e0384093818f1bd9049e0068e071cd20b946208e61115a387a070cdd10032071c0a340bf81c6023402580a9869a397a046c02f009638d2040c101001a2232025c0e3005e02fc0328145009603840888267153e09dc16f835117ba170c0408ec7011a0c341c48109064e17da046c16d124202a40094081953e0b7c2e180091bba00340f781928097049c025847b005e01946ff8de7092e37e2025c127039e00340258009005e01940bb808103ce02342058e01092e1f9a046c2e5188238b2040c00902ee00bc032820d09420f1c0c581f5029a020418d85e309860234252824909c247dc1e281c9088228b40ffcc411c5107d63038645188238c47168e271c5218f40e48685033d073e09380090a2e04d66208dca824f002420181cf03ea0024017847b020237cc6fd84b3075a100409a8ad70086191409341f5839e11ec09e8dc6839f073c00681ef820211ac12581ef04ba49fc12141efa4e6042c12487510959079e01780651d263a3474b8e0d1d222f7427b82771d2a182c45f85870e723a3a0e7c0090806073c28b8ddf05ca17320e7c13d1bad064e6208e2a831b007c0118f7c817f038c0a2818d0326073c1a18877003e110c0a1818b073a37c474081e71d0e099c147827b017e12ac4578e8883cf0b943c041cf83260d0c43b801f0012040473f8df110d2003419184ab09860eb42008043032b016403a8a7301d9064e1a180191ba900ce54f82670066133c3db8979011d0636071834d028905ee017823481c7038c00d8def005e063c06f417783221de49164127844e05ea071c0e3003605dc093417d8c16187a0bdc1e10bce0c9c12241779ce200340bb8c23184e382473b84b909da2ad43148a95093a115422385110a6e15320bbc05b1cf9049e00d8126828f48dc73340e381c6006c73b8e7b09ee00347044145805e037a071c1470036051472e802f00ca39dc06c86331cfa21c471040d9853215b406c846b020212a42348965021603b427a807300c2018c17380e2828b006c0a28e5c828f051c00d817580b6049a0a3c01b1cee39bc38a8e7c828b374c017843f0a2e037a0a0c05900850436124810c824f00bc71b411f898e15b408f837507060fe208fc56d06ea0a2a08dcfa31f4e33d47d2411989c20392086c4ab0b1d04160d181670452145207fc3ad0592126a07dc421039e0ee44ad814481f34acc11f40efa58215ca06cc2a101b1039e10b825b044103961e183c501220f246f7844f1cdd036617f824681a3008c00c8ee681131cd40cb80ee807713f401d84a881071914426402f8bc200ba022c0d1052500be04181ef008a020c0178089016603647368e1f092e399a06cc56d017502260418dd10236399a041c0830f4e1dec022802f02da022406c80fb017615b4041817481b3020c3d38dc90236384a050c02700323c92044c08901061e9c00d8e088113022404187a70ef5020e0068082811300bc02280d90106022405980bb0ac60574006810124e6039407e80a081cb040400681050c0e0c8c261811700ea27540218a2f090e122431e4089808a020c0068105011203f407280e681431e9c05040e78036) (q (ReplayFast.packedGroup 6 0x65402180f702620c442008041001e00342678533008e0404037802f015501be03786d681ef040404084c9098602440ca8043001a011c543839901da07f403383530c3502c62348325017502460488081098613242668101002603dc06e811701f2070c058802f03a2075c0e0815516322a1a0aac0a30256217449040b18102130c26484cd0202024407b80dd022e03e40e18013030a133c02381a71242092494382cb06fe06fc05882d701be1dfc37391f702be00045ce8155104906fe22280ec834f011c0518a87064e1e3418440f78026061426784c3099213342558047020206fc0e181db03ba075406f80bb0eb2158c24f831100860f6c54789b503f20dfc0958359034e2a1c05b82df06ae1bac395864102b203dc6008d310bba104207bc0f7037507e60ed80df03aa07740e18047021603044908249145e0b5c0f1c64102b347dc53b8158837f06140238ad712660c441c08563025a117a048c031012203240ed80d9870224ca048c011030a020426184c9099a040406e88d3022e14cc07c81c301b2078c048873d037e3a02048c091037e0f942278c071bf106fe0ec81be83c7484c6f8820f1d0906fe7d6820f22d903e64ea848b15ad03663249284810309ec30a82d519de011c080808113aa2b5c135840109162a1c076843b0c9a0c9429986cb0702228c2fb802f018b003c055d2131c99020613d861505aa011c0e180ab001e02040178e4d054e04bc4fd8a86815704040558011064502ae023827b065a070c30a8013014602ac54386cb05be228c01781be80ef0c2407540478466094c03b824b008e15b406c84a6808f011c4a9825e8117006c11d404784a6022c023837d070e098453882f90bde028c07c408b80ee094c119824b0466012c12981e303f22a1c53882df05fe022c06f8deb018a084472b825d0216089c200813f103a072488b88012245031613380c481170404076855b015e0034045892124e60894167811081172a1c17f810101da29c412e810b044e12b4039821b0116019a112c27b09ae24820fcc0c5015e094c0f1824904ce395c13f8615095607e456b840101be18bc4c086aa83f309fc30a825304ce0984124807703c608cc0e181e1047a089c11282290ab6170426f81f90a4e09ba13fc25303c6098412e824900ee08cc08080a307e209ac0e181e1047a0e0411282290f2603ac262826f903a19040af876884d7028c08089d500b217dc93683810e8d097e03b825304263932125c04b1c9908f623482f903c607841c781c3008e04040768253047a04a440e92730fe2037a11ec46903860b7c12981bf9bd604fe00f81be808f01dc12981e30202006c7268423008d04ee006927280ef01dc062c24304f62484294841680ef040412e82610496042c1138381018a01dc04283e1020208f42f985fb0bd6030c296825f027612b40ea813e84bf17ac2f992eb147508f603b8085047a040407680a302020f7a12bcdeb003e05e60bc83e8847b10042998077010a094c109810107be003410fcdeb003e0faa062c077010a040425280ab064501de130825d0202185406284c30496042c1138077062210dc2b180ec80ef098412e8101018a092c08582270c2a132426684ab04a6084c12483e103c610e403b8041038620740af90bd161e4302062c615018a098412e81e30202166456b822704960acc0f040c58c2a098412e83e10202031410f88130479087e130825d0202134c06b81170f6a04c412a80ed05fe16f40858073095a087c033423d84ce098412e810109be092c2fd810b043310e411340c58c2a099c13081e30202031426f87db04ae0864023c047044e078210cc101085a045c0968a8701da08f410c80b684af094c00940c584a6084c30a81010bf6134c1fa84011c961854293851d03c6031406f42278202010c1138ad684ab04042348a870b8215cc2f985930c2a028c1ef425383c6056a06cc4c3020215b441182b509520364202408184f6185416a808111464a1c126c325058d070600681c0804b00943e941cf839e49b211dca471c9908d61628dea842f00240068216846307242bf4217908237aa0f1c10104c605a4490816b05b20a9c17f8359047d070600f8dea821b085c086838c81d703c40e080ea82f3115c227911e809f036c02741499be61fec018802b09da37ec24c868909560f0c1e383b71bdd04163068104824b097c13281e3056e05e412341158bf61c1c44e40fb822a01ae035803101f637ec092860f0b6e052444d81b0829303ec6fd81250c1e16dc0188149005608ea092c0fb1bf600c444d803101f637ec0358125000607c42bd4149835637fa092c0fb1bf600c409281490056006475d414980a221cc1a5412580d603ec6fd8031024a067444d8001036208d4322814903020472092c031019a05a412480110462049211ac0191d8503ee07d811583ce07140188df91bfe37b417880111bca0bdc6fe82390c1e09242db88670a0a15ec08a4231867e3fac1058eca81f700c411a869d00d6094c07d8df1006208d4035869d04a603ec118824c84a700c4351806b006208d41298011029237c412a8fab1f421e747ad4255806222640e1806b04aa1d6c7ea4255802237e445b859b1ecd094e34e80fb046237c4126c3ef1be508ee7d58fa71f420a447cf42359bde37cc17287fa846301240d842038bb2) (ReplayFast.packedGroup 6 0x7c20081791c99019e01c80f915ae275413d89210faa166408b8131025a01f41c7926c80b304040768039007a016430a806385aa09aa02cc46906060bf408080ed007203e456b89d50082011c2cc8059021609d411784d50a7e045c21c85cb0d3d016601c838f126500f608080ed019e00e6023803906fa00f42348303017500f602c80410386056c03185c1150e0b7c039806f0082070c02c80630b822a1c16f8077080200e41a985bd007a019c1be838103c210d413d84ab01be2c143b1862f10823eb203bc03900c6170454382df0bd617b402c804102020dfc03b8921261e0fd203bc1c30492056c58280759c9a08e4025406380c617cc2fa85930b2a04041ef800d07e901be561804a80c70164020803906fa0e040f0806f0606190c543812f06c21f6c557837f06fa0104040804704ea089202cc04100720df41c0895303c100e602381010072018c075832706121e6403181010072011c020815b038603ac16f832700b20c22031c03900c601dc197807480ef010401c80df038602040ad810100ee0924518807f071e030416b826d03c218543ed85fd09be17ec29283f50cd6078a03fc04100ee018c01c8047020209d408589d3044e04b4173810100fe045c2fe80a30c2901fe200804102b617d403781cd04ae3932037c081008e01ba03bc06300eb028c490406f8ae602ea031c04102b6070c0238101150e03b416f8327061215c402cc1cd00e500e60068077065a0104023810100b22a1c30d87b50072035c1688385114500e6080805901da011c543861b0aba0204020815b00ee09240e1803900c6016c5ce815e807317ec03a83df0086137c23f826d0072019a031c10100b203b40238a870c3615743da85710a6602040208077065a045c03180a7114612ac03d405982020164048814080b304c4040804102b601dc51881c30202016403783df022e12ac06b807509be010c3588401085e28d4244864101be016c31781a680df016405b804102b6011c03b8a31065a092408085fb00c60acc05382d71146134c2928141038619ac320806e80f7056c24d833a80df01040ad807a80c70104023810100de179c168821880b304c40408041008e01dc1968101017615cc02c8063008628b4173806f09aa185429785be80f7056406f40778082011c080827b12421f5403b84db001a49cc3e0838f070e07840528309150e0274098842480ef00340208081008e040403781dd00ee0244312407784f6011c080804300ea01dc1c280590f6a0c2454340778202010c13d80810faa137c2c9805901d90106023810100ee010423480ed025e04a430d807b03a20a9c1cf8269124249e40b4407b808211a4080807701da04bc02381290c360bf40d6808115ae12b49268091021609a41124041815a01dc017853300822b5c20080c4808301042e08a8705be02b403b802f0386003c039cb051c99010603b8101008217cc2c9800d07bd010603f8ad700ee0104039807b015a02042b981170faa09a40d48271054d01fe03b804100e602b4040859500fe15cc0598a1f04f1010603d80ad0202010402181db0b2a024c21c407b80ee020408085f50bf6035c03a8043001a11fc1ef807b09be248493c8aa4815b01dc08080b90ace02b420e887a815b02b405cc077008e040407681ef016f018c34f40ad80ee003c0238051005e040429985710ab6045c3ea824904e6395c05b80ad008502de03b800f005e1f541398e570ae2011c04082490a66014410d807b015b016454382df017101ee080804100ee09a4153812f05ba019a03bc081008e0404056807b0082010c0eb80bb00ee16542f6841d0ae501de080807b0086011c056804103ae02ec2ca81d103b603bc21c856705ce02f403b80c302aa2484543836f016d01de080807b008603bc02081db008e02b40eb80810802070c009807706fe0d64939827302c20b740c48a0f0c1e041c06e91d122ca474c4f9905681bb037407b80db0759041e107817719ea37da07bc0dd01b612cc68191b481bb461c3dd919080f7037403d848b02350376056802f0102011c56b82270386075c05d853300fa17d42f685fb01ee00440aa8deb150e0b7c083827304f612ac06e4107808e02b40eb80bb0a66076c077802f0102089472b8249017308e405c40dd841e126c89240ad81de040406e81070be617ec1fa80ad11a615c421c81db019a210c4ea40ad820e17ec05681f313aa046e4438166820f037408080f7015a07cc56b80f9022e16642ca861504d603b207bc0ef010204041ef88d30b26137c1398aa512420b6493940dd81de020408085e90bd615a4076812d0b960f7c34f84df11360372077c101016603bc08380930bd615a423480ed060604b40e7892104d20a9c085822b0225024e08080f7070a045c30a80c3012503de21689e1008503be3fb80470166020412a8309070224cc0e18101017603bc2f683f5080201f41a9835906fe0b7c0b8802f01ee00445079273049208e409f811a81ef04dc72640b9a21a1b84889409d810211a454385930c4d02462f9859907bd0206023810101020bac2b682b506aa11a2040c0470202020426484c3099e0244007800d032a010402180f7021e04bc0988311030a11a419380bb00de327401782a709c209a449080b9013a38120d3d115223233d488b41858202020426484c30122)))) (q (q (ReplayFast.packedGroup 6 0x202436f40dd899e13943db40d9988241da069c039019e387416180d31c3a22c406bc81d1881034e01480a6819f033c02f8285005e037c02d8aab02a6114474540cf9c9a032e01380bb980e395202fc0bb1c16033c6f2805f10a2032a02fc0cb1c12056c10a8379099a017c458833d1095033e00780cb85d6032c702802f0272037a065c39b1c120bac7028e19005e037c1a18e13036e050c17881f702a206ea062ce4d01870bac72d40bb804e000c05d80db018502ee05d802f1c09030e2828e08817702ec1a68e028177056c05d8505202502ee01380bb00b61c040a640c19566120410640bd838a3e7205dc01b200902e644e88ff0c7502de246869680b301640ce860d0a2a23fc08a8c66816317ec383405980b229ec47f889c815b445c226859e815700e478840a78072373a052c28d20fd028e786803920f5028620d8691066a30e204ec7610e31026e7eb82091ee901660cd860d00b1025602980028123024483c40938bc23922048c0391e15022606980ca810b06e40254081805e393203dc1c5029101de0138e4c80eb00e483e406f96ce2e8c270844d12363932036c6e903e101ae1c7838703ca287a033c2f323bd018688d870d222e1d84033802b1cae1ce438c871705be0bd40d9853320ee03cc0788121066e2bdc030820480cf446c3b091170056395c39c820f0d1637ac83b87190e2e0b7c29980f30eca04bc4c2406580723c1a029c0390445011e0239116806f178411190bd006e011e011866d220e2e742c540418b1600640118f07008e41da01bc03920ed00962d18e16803b3dbc1048fb2802b0e7400b80150446001c77185e105863c1200ac643002e007472b8003002e0054012806d1c99007600e8003004a393200bc1cd006e019472b80810d3e1104321801701fa1e54020805300ce316c88d4067803a001c6e740658c86005c0e68037010203f434f8571056100de0208037002e014c321815b007203f40ce8065102200440b486d50b1101962498841001e01aa01bc0170c864a1402081cd002e014c01b8643220e00e4782800700ca15c434f876d01fa100440082b12221019601b8053039a441c01c8f05000e1dc4726404180ca073400b8053006e019c03782eb07a20104726910711123c12037c067039a005c01b8643250a4422033c0170c864a140e680810c86005c07e82eb224e01940ae806f0892040c087809b0d5e04ac80a4065839a014c0ad808105d61e541118126802f019c00b82eb039a020200bc06700a60194725806500ce02043ca8053002e1bec78640178eda100434f84411a0e005a032c05302f605d4017805b00ca01d41e48ba316ce38e40138829092a0f8c1d34075805e016c03290df111200e477d406780ce1a7c3b6841b02b6021493e800f035211242e5846680cf056c03a924d03a6019c03b4075801e056c042807b00ce01d203dc02d007203ec02980e50362070c00884e1193a014c33087a3041e45e203ac02d02b6190c03d802d01121984016815b011200e40298003102239e4739816b01921bbc124889500e9022601c805310ea081c050802709022e1203dc07b02d502160e987ee80f733bc2b7807a810300e4029843d00ff209c001407d8c1a067410e89cd0c7501ee043808880ef49f40648643009a1d3c13984d5250a1adc39787770e1101d61c086430fb1014e00d805302b614143d98e4d058a01cc6f540538a0a00bc3d980531c9a00bc11a802f00e7393c284814680df0bf4181809a80cf49f40d440538f6600b40298055058a168c73f4055858a3a22029c00f01f500de01b928100aa4a64029815a806f08cc025830524ea056c01c8aa70492088c033803709a20c1493a815b157a395c0578e4d00e600e455392f30492102478584bb0c861ccc397806f0cde0d6c114814a806f1344182927502b600e455e8e57154e0924321803702b6088c033407389a20c1493a815b157a00e455382490466190c200804b1cae088c01b8067a17a23d4783403782b6088c057843d1c9a2a9c124830507d614cc39980670e6e03d464581a51e16071c01b406f8cea19c424488c080cf0c1407840558a0a4a0455392f3060a190c033875300de184402a85690e6a065c079406f80360c1497992810dba30f429980af1c9a01bc1c9912480df4a04182809525e61b7461e8533015e393401c843d0a12482c80c406781d21b74397406389e215f202cca7b0c75015e85e85c31e0d00f65d68f108073011c01c89d501f200f402b80591242019c543866900fa018c1bf930e80c7016401c89d50202019c07c8047007a2a1c334807d001a186a02cc03900ae2b5c02c80f90b2a045c2e08a870082159c16f8533049210040ad921300e9015e01c8041008e1f5402b80630c2a1354442893280c701bc543803900c61f52037c057007a00e43ea804701b2193202bc03d00721f5402c8041008e015c163861509d20c9426a827480b300f402380b080af14bc3ea80850102010402380390be600f456b820108520b1c19285bf114500f6020808100722b5c01e85710a66100402b84ab02b601ec02d80aa80af0104023803901f22b5c01e85950ad2045c2b880570872029c02c87d5049a228a02bc05700b300e456b84010082056c01e8571039a3934299821e807b04040768067039a00f402c804102b637ac01c8ad70846) (q (ReplayFast.packedGroup 6 0x26c03c8213017210f43e680de8177015404d8079042602e472684b71e2102e602a806701be04f445c80550426026c03c8067044622fc0778f06816b0dfc1c3830d17d5026e282809b00aa084c725809b016a015406280b9156645c205cc00b156645cc504916c816b026c02a8213117202e405d80c1016a392a060c055038a22e40058f2f1e62282479540bb9172020c04d8055042602ec068809e8177015445c80830426014405a881d01b1027e001800f104d026e37d809b0106027c02a82130fea04d204dc09f013602ec44484b51bb902ee04f8dd50173015409e81f4813f026c309809f0c2216dc05c409f8136184c05a800f01f6036c060409b8136027c05c80110016033474580db01763ac460d8e18819b026c04f80b901b602ec02a84b71d122824062c00f038902ee2288e84817301541098e4d004e015410980ba813f1914304860d01721bec04f40b98016015410986450c12183472d8083097a154c03f89bf03861a2c70e409f801601541098e5b010619147888f131dc61d8417a81230e39026e005809b0c8a020c37d809f016a3d3c7a68ee905ea3d240918258816b01440ad409f80aa084c728409b9d02009c033834301bd023602a800b153e099c08884cf011901fe02a800b06ee077c122407d84fa144c0b34079854a143c092815a80cf178402ac055003a019a02ac06700aa141403c80df010200bc00581ed1cb501e606f802f00a2010c6f5801f00fd019e0258e491cce002c73680671cbe11345468e1f001e114c07d40678962036c0ad80510dbe374202ac055009601542828067023e015428280670016010c0da818f1f75019e01d80430016019c8c2874d1fb9019e0058043007601e403380ff1eea1c540418df080f33f6407f91ca80ab053c0ad8055029e056c72440558016396c178922101ba395a016c217000d002e28280790bc20bac016800b0c8601e43048055250a01f472f8e67096a398a03ec01700f2218400580790c861824016867d00ab00bc308803b1c9100b6005864300f200bc54b88a9005a076c0668a1f035e08b4339842f1c92001c20a81ca805b00bc41382eb005e393401684090b2e001c724402d805e373a005c055005a01f40058e5d0bc201e203ec01100ab015403cc0df00b6056c00b80d700af124c17587848077001c0068079005e037c02b8009036e093c420805b000e37ec01d825080f3007400381c10086000c02b87f5003a37ac11980391caa2fe4350405f808637aa02bc007001a017c02b801b1bdd015e02b80df031e017e00e800700be116c6f591191446030a02fc01d1bd6015c06f8e4d058a2e7422840578a0a007402ac02f1c95010e0068006803b0044003c05f00ae056c003800f0016183c00e819d0a0a226403c80fd034205a44758113141e0d7c375803909c2012402180f5010e129c299805500ae056c003800f001600740ce889911d6283c01c816903d609240e181e7037a2fd40c6405585761a347154049932601f200ec05700aa036c024801d00ae001c00780390136141484a82ef0d42460200ec0550092015c0ad8007001e036c282801d058601ac04f401d80720072035c45700d5027e01c909880d739d43318e7680ab210402a804900ae056c00781e700d63ec47dd8fb317ea09240b48203057e3ed2035c057000e003c0f380490016183c30488b10c91015602b800f1082175a024c057001e03ec420805702b6001c00780fb0092002c307928101b639f4014ca231ced002e014805f00ae002c0748289001e0154035839b1bf6018c5558fdc80d7015402f8057001603a4007820301a900a602f805700160a24278800f05d6079c2c682831c4633bc2b78c9d0a3a141c2e3851a8017015c0ad80070016067444c80cd02d200a402b815b001606740b48249001e01545fa8fea80530674306805901721ac438284a7094a1584283400b80ae001c005800f005222c42ab402980ae002c007802900ab002c42040299fb60e8c7dc400b80ae036c0ad80070052053c02f805509e20a2407883c3013e0b0428c800b0f624c9202ac05701b6001c0078e7b1bfa22c402a400780ae056c067800700d6031405a805f01b6141473c881100c639ca062c505019e015c000815b018a06ac40b40c580ae183c067805700d6056c0f482c3102a003c08c8c9c80d7001c067805702b618340ce8505113201ac0b489d9038616ec9658aa50a0608a40828a0f102e18ec36c8c9d0b0a2052003c0cf00ae001c06d80e5018a0004603853081cb141473b4007819e015c02f800701ca03a60ad819d0daa05a2003c05702b6033c02f80e909e2001c06d80f317ca011441740f38d26017a003c05f0d86033c003805f00ae056c7398063008a39e2078c33f00bd03a606780e580022044755829511723a22067c0030032033a069ca0f113207ac93b40cf8006015c00f800f1b8d031630785b680af017c02b80c5005e118c06f40c580ae017c000808480af033c02f80d301d2031445c864501be030c11182f10b86015c07280fd01df0e8c78640c587c203bc77890c1061e0312077c0c304620bc42e183171cae1edc2b685851dc503a606980cf01d21914077820b018503be42680ec81d3034c06780c301d2085410580ed85863b8a075c2c320f903a606182f11b9e006437d91f5222d039655582891e26) (ReplayFast.packedGroup 6 0x5676890230aea409a004c05d02d90016024814f004200247268005002a00ec0524015802a053c0028094802b002403b40058012393411a80091c9a00840a7800516be0292002c0050012393401080171cb61e740a34005800a394a004c01b002a002425e85330c8a008491f8e5705c612ac02680a8803700245238e4a801300240028015004601d2004c009000500560028015027a3c3a00ac01b001200b436f802104663c1c789801509d6396c0158b231bd63b8c45080aa805b191400d8009117e04f478681811e0d006e004800500361b7c787401b8cbe0082004c0091c9600145238e52800b053c002864b0036011c0298056800b07240168005001a37ac10782c51c9a0e440f48e5b10fa00e483f4005809200146e7402d81c600860038e4e803701240a7839d103a006c72d80590b15006e0e491f70492053c1ce881d15fa010c024801b005a1c343458ee300b6395c54f81110b1602d41a8801f061a0084084813a80b71a2c0c584b30e72067c53a86a50d0a18641e386ed0c82028a021c039005a373a00dc007005a006c88480070085006e003802d0036008c048401b829e0e7400d402d829e0e7440e802d0091011e023907680b3009c0118e4d015e387202bc00300320192024ce4900921c3c6e740498fd2011601c8e1c808719b40484041801e036c420807a807b007c03d403b914a392a015c02b009600ea015c03d00960104015815b1c9213ac0ad86891cae1264255811104ce09dc67386b8805713ac0078e4900561a2472b4041800e003c727403d809600f40078e4a807b001c00780728077003c72c403582b6283c36792cb006a012432280a101c100de003801f062500d600b85a080671374036869a80630e142aa83b8803b05bc0dd401b903a162a005c24506520662003c007003a00c4123824300361414005803b039a00dc726801d0062091c18092f30a72001c013803301ce015c06f80350e5a44b2019c037007607347268027007a00ca01dc01d0062044400580411cb6395c0218e52806f01040058037225a00ec72b80c30087007401882430492091c16f858f19821b8201dc037001644b400e8031048609241cd826500b2446201bc01d00620444021801d0062090c124800b1cae00ec06f8505222e00dc5b9403b80860bac72d801d0062090c1248247000e002c022911700760182022c03105d6396c005810d1ca5010e1758e5b003a00c41218249048e0b7c02280430ec21c6439c8e5704ca016635a80de808b002c7294043803a00c41218249048e001c72c803b9cb6182c3d4817d0dda26b472b40318082001c01d8e671c92056c44c800f0386083c6f6401d800e00ec0208031003a3922020c0070076012a018c213001600c406f801d0a0a010c5ce80411ca6162c01184031c390106282803101be00745ce800b0082445a021c505003a084c725801d04263934005803101be1c9c72940318bc200c2019c033001602b201ec00b057a1bec01e4033a2321bec7884031800e007401d802f1c91007600e8031000e00ec1204031803a056c003800b008600c4282829b033a0aa408980330fe62262019c007007600cc89e4043800e04cc0ad40338df63c7200ec079003900c60ad819d0c1a01643f781650596145401880b10d2d007600e815a8063145405b863e803b001c005819d005601640b3401b82b6096c36740078a0a00cc021800703ce0074559868d09c2246c73740078036010c0188033003a002c2828045000e016c05e8dfb1f663eec02f8fb8800f0044003807900163e7489d86672271016e0fd845710dd010e007801b803a006c2828e4a8037006c019802f0426012c0fb80df008605cc3eb805b244206444208098803700cc00e800b0036037c0178e570736445488b80670cce37aa033c39b005e00740158043220d006e00e801b1cae0e6c725401b80660074005804b03ee010c00d80671446031c2218fb080cf016c8c685b51f7500ce282801d1ced0016002802d8032162a00ec067000e00440338033003a037c016818f008637d200ec067000e00cc00e802f001a44ac6f58a2308ae396c175879f1c99019e019804b1ca2056c0338033001e01bc7d1915d08ae07ec008902100721ebc844406f82c6019e01986fb1bb1017e39c82f101390156025910e806700cc18c80de804300846f540338df600740ec8033005e0f246f585911ca900ce017800f001a001c724800f001a00bc1e48e051caa00cc04082eb01aa396405380888067101c2a7401d80160154017801d03b2394a00ec01d00aa00bc00591c32252003c03c81c5238e282455991c905d6467a00ec055005e002c019915b003a44a2019c0550066002c00e915f001e2c847d24033805e002c886912d006601bc72d40558016037c004805502b6019c1e4844b221a44b42c8805e80cf002c8ad804310823f5a02ac00b00aa3a6406f80090792019c004800b03fd019e2b683ab094d015602a82330096002c726912d096a44a202ac00b00f2004402a83c900ce12d48d280d52075019e82a80d52399015600591c3096e467a019c02f001644b40218a231bd5002e0058055011a00ca005c055013601e410980b91c9a019c25e855300fe002c04180b5145a10a445f80bf0bf6120c38589b5068a08843d440b980aa084c04d80790195019e05d806700aa))) (q (ReplayFast.packedGroup 5 0x3e06f802f0012002c00780110bc2004c00a8183003600640758016803700240f4869f00e2119a00cc00901be00bc005802117f2302a007c0df001e002200bc0df005e00240058e488027001c06f800908462b548f28525002a002c00987eb0722004401c80b30aee0fd41ee8031010e05a40d1863702ba042c1558186802b002400580df001a00bc70280070012037c017800b0a12393a008c00900d2001c005802f1c9e00bc0a2800b8016056c007c8df09ba49341398033007e023a005c00702b60054008800f002e007c00582c501a6006c7038e0d1c160b0c00c88ab1c02183c0f48e11007238641878dc88037001c0ad80150022003c00b801f0016034c16285091cc23a347498e7f0586018c4558e251d2a3a3c01c860f03d2375c1878e96802f001c35d8df2802b056c1318015001e00f200ac00b02b605a400a816a8017005c00582a3055a0f4c00d400b802e002c218801b800e3982005c15b24fa098c14e800a80331424012401782b64af4124817f02d100560e18161163208fa004c01b01be002400a800f10a203ea00ac0410022001c00a803901b6003c4208312802b005c00a8019001e036c420804f1bf500661398b2b097d005e008800f01b6005a00ac00f01b6004400a80178006001c00c801f006e00e4760401580220674552800f13b2036c44c896b02ba310400b8e1f0072008c00a40178492036c0018237108200dc13b8dfb00720b9401a80968013006c06f8009002200b400b80290e863822014c027000600a448e8042805300a42c440179cee005c01d8079046639cc015806b00f500ee73b803b002e39bc0228047000e45d400780111f621e8c3464047800e003c008806b04063ebc3148f5c808b183c0f48045230a003c5118fb0808b01ac021c00f1bdd00ee00b8011203644e400391370be218a2014c0391fe5005e0ce9245002e226400781c31f3a083c89e402383ca18a411483c70439005e0078017023a00e428f4017802e067444c81c30c1a33842c280390a4607a47114017833a05a412489d911324b2c95e8a0e8013037c00d80231cde014400b8e5d138e0324008826306fa002200bc0df004639bc0288dd30032006c0178017013e03ea00bc0291cfa005c1618e20805b001c73840238036037c01d80070046424c01682c3226d00b60038023004e0f8401689b107da003c3f1403b81be006c011800f01f61d04710402d938e4a64638807c8047008c131819302d9008e003800f01f6005c2278011004607b48bf8ab5206d008e0038521226d006e06f80230586006c0178044804700bc0494021805e03b4782401b805e209c00180191b9d) (q (ReplayFast.packedGroup 2 0x12c002c009000a001a004c15b029e001e00480df0016001c0078081004e00bc16285091bd600344059018800f001c06f802f0012002c727400f8012002c1f0808b01be00bc004800b0bc2004c00a8deb001e396c008801700aa169c782401781be00bc004800b061e288c788401181be00bc004800b1ca5) (ReplayFast.packedGroup 1 0x14003800b031e000c0008009010a102a004c009000e001400182f102862fd455581510039000e0048007000a055c00182f102a5002e0e680048013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39399 : (runProg 6 (evenMask 217) (s39399,get4 s39399 0) p39399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6277 := (m.poolC false [10, 54] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h35 h50 h51 h53 h57 h67 h68 h74 h85 h99 h114 h119 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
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
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have u129 := (R Z3325 u201 201)
  have good : Claims4 f s39399 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,Z7306,(R u1 Z4 1)⟩,⟨(R Z1195 u85 85),Z5302,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1924,(R (R Z5956 u4 4) u68 68),Z1924,Z1924⟩,⟨(R u112 Z2484 112),(R (R Z6764 u4 4) u68 68),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z497 74),Z4775,Z7420,(R u74 Z497 74)⟩,⟨Z1371,Z5473,Z1371,Z1371⟩,⟨(R u112 Z2061 112),Z6110,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z6857 u4 4) u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z702 74),Z5069,Z7564,(R u74 Z702 74)⟩,⟨Z1505,Z5624,Z1505,Z1505⟩,⟨(R Z2236 u99 99),Z6350,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3081,Z6957,Z3081,Z3081⟩⟩,⟨⟨Z971,Z5183,(R Z7755 u119 119),Z971⟩,⟨(R u96 Z1645 96),Z5759,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2350 48),Z6606,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3262 u119 119),Z7084,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3759,Z7347,(R u1 Z207 1)⟩,⟨(R u96 Z1232 96),Z5338,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1956,(R (R Z5987 u4 4) u68 68),Z1956,Z1956⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6783 u4 4) u68 68),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z4865,Z7468,(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1399,Z5513,Z1399,Z1399⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6154 u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2959,(R (R (R Z6874 u4 4) u68 68) u119 119),Z2959,Z2959⟩⟩,⟨⟨Z746,Z5104,Z7610,Z746⟩,⟨(R u32 Z1534 32),Z5671,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),Z6408,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3139,Z6990,Z3139,Z3139⟩⟩,⟨⟨Z1024,Z5206,(R Z7804 u119 119),Z1024⟩,⟨Z1725,Z5792,Z1725,Z1725⟩,⟨(R u112 Z2389 112),Z6656,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3341,Z7121,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3861,Z7375,(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5378,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z1977,(R (R (R Z6016 u4 4) u68 68) u119 119),Z1977,Z1977⟩,⟨(R Z2680 u114 114),(R (R (R Z6802 u4 4) u68 68) u119 119),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 Z594 74),Z4915,Z7496,(R u74 Z594 74)⟩,⟨(R u32 Z1425 32),Z5541,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2165,Z6268,Z2165,Z2165⟩,⟨Z3005,Z6894,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5136,Z7695,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1575 32),Z5701,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2307,(R Z6436 u119 119),Z2307,Z2307⟩,⟨Z3175,(R Z7018 u119 119),Z3175,Z3175⟩⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149),Z5256,(R Z7829 u119 119),(R (R (R u21 (R Z1068 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),Z5833,(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2431 112),Z6708,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,Z7147,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3885,Z7400,(R u67 Z343 67)⟩,⟨(R u74 Z1339 74),Z5406,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R Z2025 u99 99),Z6052,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2768,(R (R Z6832 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R (R Z644 u9 9) u141 141),Z5041,(R Z7542 u119 119),(R (R Z644 u9 9) u141 141)⟩,⟨(R u21 Z1471 21),Z5571,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2189,Z6308,Z2189,Z2189⟩,⟨Z3045,Z6932,Z3045,Z3045⟩⟩,⟨⟨Z920,Z5156,Z7725,Z920⟩,⟨(R u96 Z1608 96),Z5731,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6528,Z2333,Z2333⟩,⟨Z3222,Z7062,Z3222,Z3222⟩⟩,⟨⟨(R Z1143 u85 85),Z5274,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u48 Z2467 48),(R (R Z6729 u4 4) u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3563,Z7166,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3672,Z7314,(R u1 Z45 1)⟩,⟨(R Z1199 u119 119),Z5306,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1931,(R (R Z5966 u4 4) u68 68),Z1931,Z1931⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R Z6769 u4 4) u68 68),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4789,Z7438,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1376,Z5480,Z1376,Z1376⟩,⟨(R u112 Z2070 112),Z6120,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2853,(R (R Z6861 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨(R u74 Z714 74),Z5076,Z7581,(R u74 Z714 74)⟩,⟨(R Z1514 u85 85),Z5642,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2243 48),Z6359,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,Z6963,Z3103,Z3103⟩⟩,⟨⟨(R Z984 u81 81),Z5188,Z7760,(R Z984 u81 81)⟩,⟨(R u96 Z1649 96),Z5767,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2360 48),(R Z6614 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7090,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z247,Z3763,Z7352,Z247⟩,⟨(R u96 Z1242 96),Z5359,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1960,(R (R Z5992 u4 4) u68 68),Z1960,Z1960⟩,⟨Z2661,(R (R Z6788 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u67 Z546 67),Z4882,Z7474,(R u67 Z546 67)⟩,⟨Z1404,Z5525,Z1404,Z1404⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6162,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z6878 u4 4) u68 68) u119 119),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z761,Z5110,Z7618,Z761⟩,⟨(R u96 Z1548 96),Z5683,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),Z6418,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3147,Z6995,Z3147,Z3147⟩⟩,⟨⟨Z1037,Z5224,(R Z7812 u119 119),Z1037⟩,⟨(R (R (R Z1735 u33 33) u50 50) u162 162),Z5809,(R (R (R Z1735 u33 33) u50 50) u162 162),(R (R (R Z1735 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2403 48),Z6670,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,Z7125,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3873,(R Z7379 u119 119),(R Z299 u66 66)⟩,⟨Z1307,Z5390,Z1307,Z1307⟩,⟨(R u35 Z1984 35),(R (R Z6024 u4 4) u68 68),(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z6807 u4 4) u68 68),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨Z618,Z4932,Z7512,Z618⟩,⟨(R u32 Z1432 32),Z5549,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2169 74),(R Z6277 u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6898,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5140,Z7707,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1579 32),Z5706,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,Z6444,Z2314,Z2314⟩,⟨Z3181,(R Z7023 u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u21 Z1102 21),Z5260,Z7836,(R u21 Z1102 21)⟩,⟨(R u35 Z1821 35),Z5839,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u112 Z2435 112),(R (R Z6715 u4 4) u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7151,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z356,Z4751,Z7405,Z356⟩,⟨(R u74 Z1347 74),Z5416,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6070,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z2775,(R (R Z6836 u4 4) u68 68),Z2775,Z2775⟩⟩,⟨⟨Z660,Z5057,(R Z7548 u119 119),Z660⟩,⟨(R u21 Z1477 21),Z5576,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2201,Z6322,Z2201,Z2201⟩,⟨(R Z3049 u121 121),Z6940,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5166,Z7731,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1630 32),Z5740,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2337,Z6542,Z2337,Z2337⟩,⟨Z3229,Z7068,Z3229,Z3229⟩⟩,⟨⟨Z1147,Z5286,Z1147,Z1147⟩,⟨(R (R (R Z1894 u33 33) u53 53) u165 165),Z5869,(R (R (R Z1894 u33 33) u53 53) u165 165),(R (R (R Z1894 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2472 112),(R (R Z6734 u4 4) u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3575,Z7171,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3710,Z7318,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1209 32),Z5312,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1945,(R (R Z5971 u4 4) u68 68),Z1945,Z1945⟩,⟨(R (R Z2626 u99 99) u119 119),(R (R Z6774 u4 4) u68 68),(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4818,Z7445,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1383,Z5487,Z1383,Z1383⟩,⟨(R u112 Z2076 112),Z6138,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,(R (R (R Z6865 u4 4) u68 68) u119 119),Z2878,Z2878⟩⟩,⟨⟨Z735,Z5082,Z7585,Z735⟩,⟨(R Z1518 u85 85),Z5653,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2253 48),Z6382,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,(R Z6967 u119 119),Z3109,Z3109⟩⟩,⟨⟨Z993,Z5194,(R Z7765 u119 119),Z993⟩,⟨(R u96 Z1653 96),Z5776,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2364 48),Z6628,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7094,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z262,Z3828,(R Z7358 u119 119),Z262⟩,⟨Z1250,Z5365,Z1250,Z1250⟩,⟨Z1967,(R (R Z6004 u4 4) u68 68),Z1967,Z1967⟩,⟨Z2671,(R (R Z6792 u4 4) u68 68),Z2671,Z2671⟩⟩,⟨⟨(R u67 Z556 67),Z4892,(R Z7479 u119 119),(R u67 Z556 67)⟩,⟨Z1408,Z5530,Z1408,Z1408⟩,⟨Z2142,Z6236,Z2142,Z2142⟩,⟨Z2988,(R (R Z6883 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨Z765,Z5116,(R Z7627 u119 119),Z765⟩,⟨(R u96 Z1558 96),Z5687,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2292,Z6425,Z2292,Z2292⟩,⟨(R Z3154 u121 121),Z7000,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R Z1041 u68 68),Z5236,Z7817,(R Z1041 u68 68)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5816,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2407 48),Z6684,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,Z7131,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z310,Z3877,(R Z7384 u119 119),Z310⟩,⟨Z1322,Z5395,Z1322,Z1322⟩,⟨Z1991,Z6030,Z1991,Z1991⟩,⟨Z2750,(R (R Z6812 u4 4) u68 68),Z2750,Z2750⟩⟩,⟨⟨Z628,Z4971,(R Z7518 u119 119),Z628⟩,⟨(R u96 Z1446 96),Z5560,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2176,Z6284,Z2176,Z2176⟩,⟨Z3031,Z6921,Z3031,Z3031⟩⟩,⟨⟨Z894,Z5144,Z7712,Z894⟩,⟨(R u96 Z1599 96),Z5714,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2319,Z6496,Z2319,Z2319⟩,⟨Z3191,(R Z7027 u119 119),Z3191,Z3191⟩⟩,⟨⟨Z1133,Z5264,(R Z7849 u119 119),Z1133⟩,⟨Z1856,Z5848,Z1856,Z1856⟩,⟨(R u48 Z2456 48),(R (R Z6720 u4 4) u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3510,Z7155,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z4762,Z7409,(R Z379 u4 4)⟩,⟨(R u74 Z1352 74),Z5429,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2038 48),Z6084,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2782 u114 114),(R (R Z6841 u4 4) u68 68),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5061,(R Z7553 u119 119),(R (R Z669 u69 69) u73 73)⟩,⟨(R u21 Z1484 21),Z5581,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u35 Z2209 35),Z6330,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3060,Z6946,Z3060,Z3060⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5172,Z7746,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1635 32),Z5746,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2341,(R Z6553 u119 119),Z2341,Z2341⟩,⟨Z3235,Z7074,Z3235,Z3235⟩⟩,⟨⟨Z1155,Z5292,Z1155,Z1155⟩,⟨Z1900,Z5879,Z1900,Z1900⟩,⟨(R u112 Z2476 112),(R (R Z6740 u4 4) u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3593,Z7296,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3716,(R Z7328 u119 119),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1218 32),Z5333,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1951,(R (R Z5978 u4 4) u68 68),Z1951,Z1951⟩,⟨Z2647,(R (R Z6778 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z522,Z4848,(R Z7449 u119 119),Z522⟩,⟨Z1390,Z5504,Z1390,Z1390⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6146,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z2891 u119 119),(R (R Z6869 u4 4) u68 68),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z739,Z5091,(R Z7593 u119 119),Z739⟩,⟨(R u32 Z1523 32),Z5659,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2260 48),Z6392,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z6985,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1016,Z5201,(R Z7799 u119 119),Z1016⟩,⟨(R u96 Z1657 96),Z5785,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),Z6644,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3333,(R Z7103 u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z287,Z3832,Z7370,Z287⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5372,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1971,(R (R Z6008 u4 4) u68 68),Z1971,Z1971⟩,⟨(R Z2675 u114 114),(R (R Z6798 u4 4) u68 68),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z565,Z4903,(R Z7484 u119 119),Z565⟩,⟨(R u32 Z1418 32),Z5537,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2158 u10 10),Z6252,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6888,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z774,Z5131,Z7691,Z774⟩,⟨Z1570,Z5693,Z1570,Z1570⟩,⟨Z2302,Z6432,Z2302,Z2302⟩,⟨Z3163,Z7014,Z3163,Z3163⟩⟩,⟨⟨(R u21 Z1056 21),Z5250,Z7822,(R u21 Z1056 21)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5826,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2411 48),(R Z6696 u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,Z7135,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3881,(R Z7393 u119 119),(R u67 Z331 67)⟩,⟨(R Z1333 u10 10),Z5401,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z6816 u4 4) u68 68),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z638,Z5017,Z7529,Z638⟩,⟨(R u96 Z1456 96),Z5564,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2180 74),Z6292,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3035,Z6927,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5151,Z7717,(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1604 96),Z5727,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨Z3207,Z7053,Z3207,Z3207⟩⟩,⟨⟨Z1139,Z5269,Z1139,Z1139⟩,⟨(R (R Z1867 u68 68) u99 99),Z5857,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u48 Z2461 48),(R (R Z6725 u4 4) u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3531,(R Z7159 u119 119),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z401 u68 68),Z4768,Z7416,(R Z401 u68 68)⟩,⟨Z1362,Z5459,Z1362,Z1362⟩,⟨(R u48 Z2047 48),Z6094,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2795,(R (R Z6845 u4 4) u68 68),Z2795,Z2795⟩⟩,⟨⟨Z680,Z5065,Z7560,Z680⟩,⟨Z1498,Z5597,Z1498,Z1498⟩,⟨Z2227,Z6344,Z2227,Z2227⟩,⟨Z3075,Z6952,Z3075,Z3075⟩⟩,⟨⟨Z967,Z5178,(R Z7750 u119 119),Z967⟩,⟨(R u32 Z1640 32),Z5750,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2345,Z6560,Z2345,Z2345⟩,⟨Z3253,Z7079,Z3253,Z3253⟩⟩,⟨⟨(R u21 Z1163 21),Z5297,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5942,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2480 112),(R (R (R Z6744 u4 4) u68 68) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3616,Z7302,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129),Z3656,Z7307,(R (R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33) u129 129)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5303,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z1925,(R (R Z5957 u4 4) u68 68),Z1925,Z1925⟩,⟨(R u112 Z2485 112),(R (R Z6765 u4 4) u68 68),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u74 Z498 74),Z4777,Z7421,(R u74 Z498 74)⟩,⟨Z1373,Z5476,Z1373,Z1373⟩,⟨(R u112 Z2064 112),Z6112,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z6858 u4 4) u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R u74 Z703 74),Z5070,Z7565,(R u74 Z703 74)⟩,⟨Z1508,Z5628,Z1508,Z1508⟩,⟨(R Z2237 u99 99),Z6351,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3087,Z6958,Z3087,Z3087⟩⟩,⟨⟨(R u67 Z972 67),Z5184,Z7757,(R u67 Z972 67)⟩,⟨(R u96 Z1646 96),Z5764,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2351 48),Z6608,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3264,Z7085,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3760,Z7348,(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1236 96),Z5339,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1957,(R (R Z5989 u4 4) u68 68),Z1957,Z1957⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z6785 u4 4) u68 68),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R u67 Z543 67),Z4866,Z7469,(R u67 Z543 67)⟩,⟨Z1400,Z5520,Z1400,Z1400⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6156 u119 119),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,(R (R Z6875 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z747,Z5107,Z7613,Z747⟩,⟨(R u32 Z1535 32),Z5679,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),Z6409,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3140,Z6991,Z3140,Z3140⟩⟩,⟨⟨Z1028,Z5211,Z7807,Z1028⟩,⟨Z1727,Z5795,Z1727,Z1727⟩,⟨(R u112 Z2390 112),(R Z6660 u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3392,Z7122,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3862,Z7376,(R (R Z295 u66 66) u69 69)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5380,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u35 Z1978 35),(R (R Z6018 u4 4) u68 68),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨(R u113 Z2712 113),(R (R Z6803 u4 4) u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 Z595 74),Z4916,(R Z7497 u119 119),(R u74 Z595 74)⟩,⟨(R u32 Z1426 32),Z5543,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2166 74),Z6270,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3006,Z6895,Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5137,Z7696,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1576 32),Z5702,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,Z6437,Z2311,Z2311⟩,⟨Z3176,Z7019,Z3176,Z3176⟩⟩,⟨⟨Z1095,Z5257,(R Z7833 u119 119),Z1095⟩,⟨(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),Z5834,(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2432 112),Z6710,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7148 u119 119),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3886,Z7401,(R u67 Z344 67)⟩,⟨(R u74 Z1341 74),Z5407,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6058,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z2769,(R (R Z6833 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨Z647,Z5053,Z7545,Z647⟩,⟨Z1472,Z5573,Z1472,Z1472⟩,⟨(R u35 Z2191 35),Z6310,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z3046 u121 121),Z6933,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5160,Z7726,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1627 32),Z5733,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,Z6532,Z2334,Z2334⟩,⟨Z3223,Z7065,Z3223,Z3223⟩⟩,⟨⟨(R Z1144 u85 85),Z5275,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨(R u48 Z2468 48),(R (R Z6730 u4 4) u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3564,(R Z7167 u119 119),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3675,Z7315,(R (R Z61 u4 4) u10 10)⟩,⟨(R (R Z1200 u85 85) u119 119),Z5308,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1932,(R (R Z5968 u4 4) u68 68),Z1932,Z1932⟩,⟨(R u113 Z2603 113),(R (R Z6771 u4 4) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4791,Z7439,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1378,Z5482,Z1378,Z1378⟩,⟨(R u112 Z2071 112),Z6128,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2864,(R (R Z6862 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨(R u74 Z715 74),Z5077,Z7582,(R u74 Z715 74)⟩,⟨Z1515,Z5646,Z1515,Z1515⟩,⟨(R u48 Z2247 48),Z6362,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,Z6964,Z3104,Z3104⟩⟩,⟨⟨Z989,Z5189,Z7761,Z989⟩,⟨(R u96 Z1650 96),Z5772,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2361 48),(R Z6616 u119 119),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7091 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z258,Z3764,Z7354,Z258⟩,⟨(R u96 Z1244 96),Z5361,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1962,(R (R Z5998 u4 4) u68 68),Z1962,Z1962⟩,⟨Z2662,(R (R (R Z6789 u4 4) u68 68) u119 119),Z2662,Z2662⟩⟩,⟨⟨(R u67 Z547 67),Z4885,(R Z7475 u119 119),(R u67 Z547 67)⟩,⟨Z1405,Z5526,Z1405,Z1405⟩,⟨Z2136,Z6164,Z2136,Z2136⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z6879 u4 4) u68 68) u119 119),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z762,Z5111,(R Z7619 u119 119),Z762⟩,⟨(R u96 Z1549 96),Z5684,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),Z6420,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3151,(R Z6997 u119 119),Z3151,Z3151⟩⟩,⟨⟨(R Z1038 u68 68),Z5225,(R Z7813 u119 119),(R Z1038 u68 68)⟩,⟨(R (R (R Z1736 u33 33) u50 50) u162 162),Z5810,(R (R (R Z1736 u33 33) u50 50) u162 162),(R (R (R Z1736 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2404 48),Z6672,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7127,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z300,Z3874,Z7380,Z300⟩,⟨Z1309,Z5391,Z1309,Z1309⟩,⟨(R u35 Z1988 35),(R (R Z6026 u4 4) u68 68),(R u35 Z1988 35),(R u35 Z1988 35)⟩,⟨Z2734,(R (R Z6808 u4 4) u68 68),Z2734,Z2734⟩⟩,⟨⟨Z620,Z4948,Z7515,Z620⟩,⟨(R u96 Z1440 96),Z5550,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2170,(R Z6278 u119 119),Z2170,Z2170⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6899,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5141,(R Z7708 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1580 32),Z5707,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6446,Z2315,Z2315⟩,⟨Z3182,Z7024,Z3182,Z3182⟩⟩,⟨⟨(R u21 Z1104 21),Z5261,(R Z7839 u119 119),(R u21 Z1104 21)⟩,⟨(R u35 Z1824 35),Z5841,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u112 Z2436 112),(R (R Z6716 u4 4) u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z7152,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z357,Z4757,Z7406,Z357⟩,⟨Z1348,Z5417,Z1348,Z1348⟩,⟨Z2030,Z6074,Z2030,Z2030⟩,⟨Z2776,(R (R Z6837 u4 4) u68 68),Z2776,Z2776⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5058,Z7549,(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 Z1480 21),Z5577,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u35 Z2203 35),Z6324,(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨(R Z3051 u121 121),Z6941,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5167,Z7741,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1632 32),Z5743,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,Z6548,Z2338,Z2338⟩,⟨Z3232,Z7069,Z3232,Z3232⟩⟩,⟨⟨Z1148,Z5288,Z1148,Z1148⟩,⟨(R (R (R Z1896 u33 33) u53 53) u165 165),Z5870,(R (R (R Z1896 u33 33) u53 53) u165 165),(R (R (R Z1896 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2473 112),(R (R Z6735 u4 4) u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3579,Z7172,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3712,Z7322,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u32 Z1210 32),Z5328,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1946,(R (R Z5974 u4 4) u68 68),Z1946,Z1946⟩,⟨Z2628,(R (R (R Z6775 u4 4) u68 68) u119 119),Z2628,Z2628⟩⟩,⟨⟨Z512,Z4820,Z7446,Z512⟩,⟨Z1385,Z5499,Z1385,Z1385⟩,⟨Z2083,Z6140,Z2083,Z2083⟩,⟨Z2879,(R (R Z6866 u4 4) u68 68),Z2879,Z2879⟩⟩,⟨⟨Z736,Z5083,Z7587,Z736⟩,⟨(R u32 Z1520 32),Z5655,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2254 48),Z6384,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,Z6969,Z3115,Z3115⟩⟩,⟨⟨Z1002,Z5197,Z7767,Z1002⟩,⟨(R u96 Z1654 96),Z5777,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2375 112),Z6632,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7097,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z7359,Z263⟩,⟨Z1254,Z5368,Z1254,Z1254⟩,⟨Z1968,(R (R Z6005 u4 4) u68 68),Z1968,Z1968⟩,⟨Z2672,(R (R Z6793 u4 4) u68 68),Z2672,Z2672⟩⟩,⟨⟨Z557,Z4899,Z7480,Z557⟩,⟨Z1409,Z5531,Z1409,Z1409⟩,⟨Z2144,Z6238,Z2144,Z2144⟩,⟨Z2991,Z6885,Z2991,Z2991⟩⟩,⟨⟨Z766,Z5122,(R Z7628 u119 119),Z766⟩,⟨(R u96 Z1559 96),Z5689,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2295,Z6427,Z2295,Z2295⟩,⟨(R Z3156 u121 121),Z7009,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u21 Z1044 21),Z5242,Z7818,(R u21 Z1044 21)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5819,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2408 48),Z6686,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,Z7132,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z320,Z3878,Z7386,Z320⟩,⟨Z1325,Z5396,Z1325,Z1325⟩,⟨Z1993,Z6031,Z1993,Z1993⟩,⟨Z2754,(R (R Z6813 u4 4) u68 68),Z2754,Z2754⟩⟩,⟨⟨Z632,Z5001,Z7519,Z632⟩,⟨(R u96 Z1450 96),Z5561,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),Z6285,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3032,Z6922,Z3032,Z3032⟩⟩,⟨⟨Z895,Z5145,Z7713,Z895⟩,⟨(R u96 Z1600 96),Z5716,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z6504,Z2326,Z2326⟩,⟨Z3192,Z7029,Z3192,Z3192⟩⟩,⟨⟨Z1134,Z5265,(R Z7850 u119 119),Z1134⟩,⟨Z1858,Z5849,Z1858,Z1858⟩,⟨(R u48 Z2457 48),(R (R Z6721 u4 4) u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3512,Z7156,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z382,Z4763,Z7410,Z382⟩,⟨(R u74 Z1353 74),Z5430,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2039 48),(R Z6086 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2783 u114 114),(R (R Z6842 u4 4) u68 68),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5062,Z7556,(R (R Z670 u69 69) u73 73)⟩,⟨Z1485,Z5582,Z1485,Z1485⟩,⟨Z2212,Z6332,Z2212,Z2212⟩,⟨Z3061,Z6948,Z3061,Z3061⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5173,Z7747,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1636 32),Z5747,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2342,(R Z6554 u119 119),Z2342,Z2342⟩,⟨Z3236,Z7075,Z3236,Z3236⟩⟩,⟨⟨(R u21 Z1159 21),Z5293,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1905,Z5922,Z1905,Z1905⟩,⟨(R u112 Z2477 112),(R (R Z6741 u4 4) u68 68),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3596,Z7297,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z3733,Z7343,(R u1 Z201 1)⟩,⟨(R u32 Z1219 32),Z5334,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1953,(R (R Z5980 u4 4) u68 68),Z1953,Z1953⟩,⟨Z2648,(R (R Z6779 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z531,Z4854,Z7450,Z531⟩,⟨Z1395,Z5505,Z1395,Z1395⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6148,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2892,(R (R (R Z6870 u4 4) u68 68) u119 119),Z2892,Z2892⟩⟩,⟨⟨Z740,Z5093,Z7595,Z740⟩,⟨(R u32 Z1531 32),Z5660,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),Z6396,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6987,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1017,Z5202,Z7801,Z1017⟩,⟨(R u96 Z1658 96),Z5786,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),Z6648,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3335,Z7105,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z288,Z3858,Z7372,Z288⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5373,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1972,(R (R Z6010 u4 4) u68 68),Z1972,Z1972⟩,⟨(R Z2676 u114 114),(R (R Z6799 u4 4) u68 68),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z588 u10 10),Z4904,Z7490,(R Z588 u10 10)⟩,⟨(R u32 Z1419 32),Z5538,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),Z6254,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6890,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z775,Z5132,Z7692,Z775⟩,⟨Z1572,Z5694,Z1572,Z1572⟩,⟨Z2304,(R Z6433 u119 119),Z2304,Z2304⟩,⟨Z3165,Z7015,Z3165,Z3165⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z5251,Z7825,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨(R u35 Z1770 35),Z5827,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u112 Z2428 112),(R Z6698 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,Z7136,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3882,Z7396,(R u67 Z332 67)⟩,⟨Z1335,Z5402,Z1335,Z1335⟩,⟨Z2007,Z6044,Z2007,Z2007⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R Z6817 u4 4) u68 68),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R (R Z639 u9 9) u141 141),Z5019,Z7530,(R (R Z639 u9 9) u141 141)⟩,⟨(R u96 Z1457 96),Z5565,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u74 Z2181 74),Z6294,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3042,Z6929,Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z906 u17 17) u50 50) u146 146),Z5152,Z7718,(R (R (R Z906 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1605 96),Z5728,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6516,Z2330,Z2330⟩,⟨Z3208,Z7057,Z3208,Z3208⟩⟩,⟨⟨Z1140,Z5271,Z1140,Z1140⟩,⟨(R (R Z1868 u68 68) u99 99),Z5858,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R u48 Z2462 48),(R (R Z6726 u4 4) u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3536,Z7161,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z403,Z4769,Z7417,Z403⟩,⟨Z1364,Z5464,Z1364,Z1364⟩,⟨(R u48 Z2048 48),Z6098,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2796,(R (R Z6846 u4 4) u68 68),Z2796,Z2796⟩⟩,⟨⟨(R Z694 u10 10),Z5066,(R Z7561 u119 119),(R Z694 u10 10)⟩,⟨Z1499,Z5603,Z1499,Z1499⟩,⟨Z2228,Z6346,Z2228,Z2228⟩,⟨Z3077,Z6953,Z3077,Z3077⟩⟩,⟨⟨(R u67 Z968 67),Z5179,Z7751,(R u67 Z968 67)⟩,⟨(R u32 Z1642 32),Z5751,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2346,Z6566,Z2346,Z2346⟩,⟨(R Z3259 u119 119),Z7080,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u21 Z1164 21),Z5298,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5946,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2481 112),(R (R Z6745 u4 4) u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3617,(R Z7303 u119 119),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3658,Z7310,(R u1 Z41 1)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5304,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z1927,(R (R Z5958 u4 4) u68 68),Z1927,Z1927⟩,⟨(R u112 Z2487 112),(R (R Z6766 u4 4) u68 68),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z501 74),Z4778,Z7434,(R u74 Z501 74)⟩,⟨Z1374,Z5478,Z1374,Z1374⟩,⟨(R u112 Z2065 112),Z6114,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,(R (R (R Z6859 u4 4) u68 68) u119 119),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z704 74),Z5071,Z7566,(R u74 Z704 74)⟩,⟨Z1511,Z5631,Z1511,Z1511⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,⟨Z3092,Z6960,Z3092,Z3092⟩⟩,⟨⟨(R u67 Z979 67),Z5185,Z7758,(R u67 Z979 67)⟩,⟨(R u96 Z1647 96),Z5765,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),Z6610,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7088,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3761,(R Z7349 u119 119),(R u1 Z212 1)⟩,⟨(R u96 Z1238 96),Z5353,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1958,(R (R Z5990 u4 4) u68 68),Z1958,Z1958⟩,⟨Z2659,(R (R Z6786 u4 4) u68 68),Z2659,Z2659⟩⟩,⟨⟨Z544,Z4875,(R Z7470 u119 119),Z544⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6160,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z6876 u4 4) u68 68),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z748,Z5108,(R Z7614 u119 119),Z748⟩,⟨(R u96 Z1546 96),Z5680,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),Z6410,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3141,Z6993,Z3141,Z3141⟩⟩,⟨⟨Z1030,Z5213,Z7810,Z1030⟩,⟨Z1730,Z5801,Z1730,Z1730⟩,⟨Z2401,Z6664,Z2401,Z2401⟩,⟨Z3393,Z7123,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3863,Z7377,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5381,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z1980,(R (R Z6020 u4 4) u68 68),Z1980,Z1980⟩,⟨(R u113 Z2713 113),(R (R Z6804 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 Z607 74),Z4917,Z7499,(R u74 Z607 74)⟩,⟨(R u32 Z1430 32),Z5547,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z6272,Z2167,Z2167⟩,⟨Z3009,Z6896,Z3009,Z3009⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5138,Z7705,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1577 32),Z5703,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,Z6440,Z2312,Z2312⟩,⟨Z3179,Z7021,Z3179,Z3179⟩⟩,⟨⟨(R u21 Z1099 21),Z5258,Z7834,(R u21 Z1099 21)⟩,⟨(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),Z5836,(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163),(R (R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2433 112),Z6712,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3458,Z7149,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4739,Z7403,(R u67 Z345 67)⟩,⟨Z1342,Z5413,Z1342,Z1342⟩,⟨(R Z2027 u119 119),Z6062,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2770,(R (R Z6834 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨Z648,Z5055,Z7546,Z648⟩,⟨(R u21 Z1474 21),Z5574,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2192,Z6312,Z2192,Z2192⟩,⟨(R Z3047 u121 121),Z6935,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5164,(R Z7727 u119 119),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1628 32),Z5738,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z6538,Z2335,Z2335⟩,⟨Z3224,Z7066,Z3224,Z3224⟩⟩,⟨⟨(R Z1145 u85 85),Z5280,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1875,Z5865,Z1875,Z1875⟩,⟨(R u48 Z2469 48),(R (R Z6732 u4 4) u68 68),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3566,(R Z7168 u119 119),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3680,(R Z7316 u119 119),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1201,Z5309,Z1201,Z1201⟩,⟨Z1934,(R (R Z5969 u4 4) u68 68),Z1934,Z1934⟩,⟨(R u113 Z2605 113),(R (R Z6772 u4 4) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4802,(R Z7440 u119 119),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1380,Z5484,Z1380,Z1380⟩,⟨(R u112 Z2073 112),Z6130,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2865,(R (R Z6863 u4 4) u68 68),Z2865,Z2865⟩⟩,⟨⟨Z721,Z5080,Z7583,Z721⟩,⟨(R Z1516 u85 85),Z5649,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2248 48),Z6372,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z6965,Z3105,Z3105⟩⟩,⟨⟨Z990,Z5191,Z7762,Z990⟩,⟨(R u96 Z1651 96),Z5773,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2362 48),Z6620,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7092,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z259,Z3826,Z7355,Z259⟩,⟨(R u96 Z1245 96),Z5362,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1963,(R (R Z6000 u4 4) u68 68),Z1963,Z1963⟩,⟨Z2663,(R (R Z6790 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨Z548,Z4887,Z7477,Z548⟩,⟨Z1406,Z5528,Z1406,Z1406⟩,⟨Z2138,Z6168,Z2138,Z2138⟩,⟨Z2984,(R (R (R Z6880 u4 4) u68 68) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z763,Z5113,(R Z7623 u119 119),Z763⟩,⟨(R u96 Z1556 96),Z5685,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2286 112),Z6422,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3152 u121 121),Z6998,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R Z1039 u68 68),Z5227,Z7815,(R Z1039 u68 68)⟩,⟨(R (R (R Z1737 u33 33) u50 50) u162 162),Z5813,(R (R (R Z1737 u33 33) u50 50) u162 162),(R (R (R Z1737 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2405 48),(R Z6676 u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7129,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z308,Z3875,Z7381,Z308⟩,⟨Z1314,Z5393,Z1314,Z1314⟩,⟨(R u35 Z1989 35),(R (R Z6028 u4 4) u68 68),(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2748,(R (R Z6810 u4 4) u68 68),Z2748,Z2748⟩⟩,⟨⟨Z621,Z4950,Z7516,Z621⟩,⟨(R u96 Z1444 96),Z5557,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2171 74),(R Z6280 u119 119),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6900,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5142,Z7709,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1581 32),Z5712,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2317,Z6448,Z2317,Z2317⟩,⟨Z3184,Z7025,Z3184,Z3184⟩⟩,⟨⟨(R u21 Z1105 21),Z5262,(R Z7844 u119 119),(R u21 Z1105 21)⟩,⟨(R u35 Z1826 35),Z5842,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u112 Z2437 112),(R (R Z6717 u4 4) u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,Z7153,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z377,Z4760,(R Z7407 u119 119),Z377⟩,⟨(R u74 Z1349 74),Z5423,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2032 48),Z6076,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2780,(R (R Z6838 u4 4) u68 68),Z2780,Z2780⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5059,Z7550,(R (R Z666 u69 69) u73 73)⟩,⟨(R u21 Z1481 21),Z5579,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u35 Z2204 35),Z6326,(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3052,(R Z6942 u119 119),Z3052,Z3052⟩⟩,⟨⟨Z936,Z5168,(R Z7744 u119 119),Z936⟩,⟨(R u32 Z1633 32),Z5744,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2339,Z6550,Z2339,Z2339⟩,⟨Z3233,Z7071,Z3233,Z3233⟩⟩,⟨⟨(R u21 Z1149 21),Z5290,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R (R Z1897 u33 33) u53 53) u165 165),Z5871,(R (R (R Z1897 u33 33) u53 53) u165 165),(R (R (R Z1897 u33 33) u53 53) u165 165)⟩,⟨(R u112 Z2474 112),(R (R Z6737 u4 4) u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3713,Z7325,(R u1 Z195 1)⟩,⟨(R u32 Z1215 32),Z5329,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1948,(R (R Z5975 u4 4) u68 68),Z1948,Z1948⟩,⟨Z2645,(R (R Z6776 u4 4) u68 68),Z2645,Z2645⟩⟩,⟨⟨Z518,Z4837,Z7447,Z518⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2084,Z6142,Z2084,Z2084⟩,⟨(R Z2887 u119 119),(R (R Z6867 u4 4) u68 68),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨Z737,Z5086,Z7591,Z737⟩,⟨(R u32 Z1521 32),Z5657,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2255 48),(R Z6385 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z6982,Z3121,Z3121⟩⟩,⟨⟨(R Z1014 u4 4),Z5198,Z7797,(R Z1014 u4 4)⟩,⟨(R u96 Z1655 96),Z5783,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2376 112),Z6636,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3330,Z7100,Z3330,Z3330⟩⟩⟩,⟨⟨⟨Z267,Z3830,Z7360,Z267⟩,⟨Z1255,Z5369,Z1255,Z1255⟩,⟨Z1969,(R (R Z6006 u4 4) u68 68),Z1969,Z1969⟩,⟨Z2673,(R (R Z6795 u4 4) u68 68),Z2673,Z2673⟩⟩,⟨⟨(R u67 Z558 67),Z4900,Z7482,(R u67 Z558 67)⟩,⟨Z1411,Z5533,Z1411,Z1411⟩,⟨Z2150,Z6244,Z2150,Z2150⟩,⟨(R (R Z2993 u114 114) u121 121),Z6886,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z771,Z5127,Z7689,Z771⟩,⟨(R u96 Z1560 96),Z5691,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨(R Z3157 u121 121),Z7010,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u21 Z1045 21),Z5247,(R Z7819 u119 119),(R u21 Z1045 21)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5824,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2409 48),Z6688,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,(R Z7133 u119 119),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u135 135),Z3879,(R Z7388 u119 119),(R (R Z323 u3 3) u135 135)⟩,⟨(R Z1328 u10 10),Z5397,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u35 Z1994 35),Z6032,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z6814 u4 4) u68 68) u119 119),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z633,Z5007,Z7521,Z633⟩,⟨(R u96 Z1451 96),Z5562,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2178 74),Z6286,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3033,Z6924,Z3033,Z3033⟩⟩,⟨⟨Z897,Z5146,(R Z7714 u119 119),Z897⟩,⟨(R u96 Z1601 96),Z5720,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z6508,Z2327,Z2327⟩,⟨Z3193,(R Z7032 u119 119),Z3193,Z3193⟩⟩,⟨⟨Z1137,Z5266,Z1137,Z1137⟩,⟨(R Z1865 u99 99),Z5851,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u48 Z2458 48),(R (R Z6723 u4 4) u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3514,Z7157,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z383,Z4764,Z7412,Z383⟩,⟨Z1355,Z5453,Z1355,Z1355⟩,⟨(R u48 Z2044 48),(R Z6088 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2785 u114 114),(R (R Z6843 u4 4) u68 68),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z671,Z5063,(R Z7557 u119 119),Z671⟩,⟨(R u21 Z1486 21),Z5585,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2218,(R Z6336 u119 119),Z2218,Z2218⟩,⟨Z3066,Z6949,Z3066,Z3066⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5174,Z7748,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1638 32),Z5748,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2343,(R Z6556 u119 119),Z2343,Z2343⟩,⟨Z3249,Z7076,Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1160 21),Z5294,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1911,Z5930,Z1911,Z1911⟩,⟨(R u112 Z2478 112),(R (R Z6742 u4 4) u68 68),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3614,Z7300,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z3741,Z7345,(R u1 Z205 1)⟩,⟨(R u32 Z1221 32),Z5336,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1954,(R (R Z5985 u4 4) u68 68),Z1954,Z1954⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z6780 u4 4) u68 68),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z4860,Z7451,(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1397,Z5507,Z1397,Z1397⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6152,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2946,(R (R Z6871 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z741,Z5097,Z7596,Z741⟩,⟨(R u32 Z1532 32),Z5662,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),Z6398,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6988 u119 119),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1019,Z5203,Z7802,Z1019⟩,⟨Z1712,Z5787,Z1712,Z1712⟩,⟨(R u112 Z2387 112),Z6650,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3337,Z7118,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z289,Z3859,(R Z7373 u119 119),Z289⟩,⟨Z1281,Z5374,Z1281,Z1281⟩,⟨Z1974,(R (R Z6012 u4 4) u68 68),Z1974,Z1974⟩,⟨(R Z2677 u114 114),(R (R Z6800 u4 4) u68 68),(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z590 u4 4),Z4909,Z7491,(R Z590 u4 4)⟩,⟨(R u32 Z1420 32),Z5539,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),Z6262,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2998 u114 114),Z6891,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z777,Z5133,(R Z7693 u119 119),Z777⟩,⟨(R u32 Z1573 32),Z5696,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z6434 u119 119),Z2305,Z2305⟩,⟨Z3167,Z7016,Z3167,Z3167⟩⟩,⟨⟨(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149),Z5252,Z7826,(R (R (R u21 (R Z1065 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),Z5831,(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163),(R (R (R u35 (R Z1786 u33 33) 35) u51 51) u163 163)⟩,⟨(R u112 Z2429 112),(R Z6700 u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3883,Z7397,(R u67 Z333 67)⟩,⟨(R u74 Z1336 74),Z5404,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2018,Z6046,Z2018,Z2018⟩,⟨Z2763,(R (R Z6829 u4 4) u68 68),Z2763,Z2763⟩⟩,⟨⟨(R (R Z640 u9 9) u141 141),Z5020,Z7539,(R (R Z640 u9 9) u141 141)⟩,⟨(R u96 Z1458 96),Z5568,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u74 Z2182 74),Z6297,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3043,Z6930,Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z907 u17 17) u50 50) u146 146),Z5153,(R Z7719 u119 119),(R (R (R Z907 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),Z5729,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,(R Z6520 u119 119),Z2331,Z2331⟩,⟨Z3210,Z7058,Z3210,Z3210⟩⟩,⟨⟨Z1141,Z5272,Z1141,Z1141⟩,⟨(R (R Z1869 u68 68) u99 99),Z5859,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u48 Z2465 48),(R (R (R Z6727 u4 4) u68 68) u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3540,Z7162,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4773,Z7418,(R Z404 u68 68)⟩,⟨Z1369,Z5470,Z1369,Z1369⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2797,(R (R Z6847 u4 4) u68 68),Z2797,Z2797⟩⟩,⟨⟨Z695,Z5067,(R Z7562 u119 119),Z695⟩,⟨Z1502,Z5608,Z1502,Z1502⟩,⟨Z2231,Z6348,Z2231,Z2231⟩,⟨Z3078,Z6954,Z3078,Z3078⟩⟩,⟨⟨Z969,Z5181,Z7752,Z969⟩,⟨(R u96 Z1643 96),Z5757,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨Z3260,Z7081,Z3260,Z3260⟩⟩,⟨⟨Z1167,Z5299,Z1167,Z1167⟩,⟨(R (R Z1922 u69 69) u97 97),Z5951,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2482 112),(R (R Z6746 u4 4) u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3618,Z7304,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3660,Z7313,(R u1 Z42 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5305,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1930,(R (R Z5960 u4 4) u68 68),Z1930,Z1930⟩,⟨(R u113 Z2511 113),(R (R Z6768 u4 4) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u74 Z504 74),Z4779,Z7437,(R u74 Z504 74)⟩,⟨Z1375,Z5479,Z1375,Z1375⟩,⟨(R u112 Z2067 112),Z6118,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2841,(R (R Z6860 u4 4) u68 68),Z2841,Z2841⟩⟩,⟨⟨Z706,Z5072,Z7578,Z706⟩,⟨(R Z1513 u85 85),Z5637,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R Z2240 u99 99),Z6357,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3101,Z6961,Z3101,Z3101⟩⟩,⟨⟨Z980,Z5186,(R Z7759 u119 119),Z980⟩,⟨(R u96 Z1648 96),Z5766,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2359 48),Z6612,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7089,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3762,Z7350,(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1241 96),Z5356,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1959,(R (R Z5991 u4 4) u68 68),Z1959,Z1959⟩,⟨Z2660,(R (R Z6787 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨Z545,Z4881,Z7473,Z545⟩,⟨Z1402,Z5524,Z1402,Z1402⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6161,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z6877 u4 4) u68 68),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z749,Z5109,Z7616,Z749⟩,⟨(R u96 Z1547 96),Z5681,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),Z6412,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3146,Z6994,Z3146,Z3146⟩⟩,⟨⟨(R Z1036 u68 68),Z5217,Z7811,(R Z1036 u68 68)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5807,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2402 48),Z6668,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7124 u119 119),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3864,Z7378,(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5389,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u35 Z1983 35),(R (R Z6022 u4 4) u68 68),(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨(R u113 Z2724 113),(R (R Z6805 u4 4) u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z616 u68 68),Z4926,Z7500,(R Z616 u68 68)⟩,⟨(R u32 Z1431 32),Z5548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,Z6274,Z2168,Z2168⟩,⟨Z3018,(R Z6897 u119 119),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5139,Z7706,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1578 32),Z5704,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,Z6442,Z2313,Z2313⟩,⟨Z3180,Z7022,Z3180,Z3180⟩⟩,⟨⟨(R u21 Z1101 21),Z5259,Z7835,(R u21 Z1101 21)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u112 Z2434 112),(R (R Z6713 u4 4) u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7150,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4745,Z7404,(R Z350 u69 69)⟩,⟨(R u74 Z1343 74),Z5414,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6064,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z2774,(R (R (R Z6835 u4 4) u68 68) u119 119),Z2774,Z2774⟩⟩,⟨⟨Z654,Z5056,Z7547,Z654⟩,⟨Z1476,Z5575,Z1476,Z1476⟩,⟨(R u35 Z2200 35),Z6320,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨(R Z3048 u121 121),Z6936,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5165,(R Z7729 u119 119),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1629 32),Z5739,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2336,Z6540,Z2336,Z2336⟩,⟨Z3228,Z7067,Z3228,Z3228⟩⟩,⟨⟨(R Z1146 u85 85),Z5284,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1886,Z5867,Z1886,Z1886⟩,⟨(R u48 Z2471 48),(R (R Z6733 u4 4) u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3572,Z7170,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3708,Z7317,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1206 32),Z5311,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1943,(R (R Z5970 u4 4) u68 68),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z6773 u4 4) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4816,Z7443,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1381,Z5486,Z1381,Z1381⟩,⟨(R u112 Z2074 112),Z6132,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,(R (R Z6864 u4 4) u68 68),Z2866,Z2866⟩⟩,⟨⟨Z724,Z5081,(R Z7584 u119 119),Z724⟩,⟨(R Z1517 u85 85),Z5651,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2249 48),Z6380,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z6966,Z3108,Z3108⟩⟩,⟨⟨Z991,Z5192,(R Z7764 u119 119),Z991⟩,⟨(R u96 Z1652 96),Z5775,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2363 48),Z6624,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7093,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z261,Z3827,Z7357,Z261⟩,⟨(R u96 Z1247 96),Z5363,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1966,(R (R Z6002 u4 4) u68 68),Z1966,Z1966⟩,⟨Z2664,(R (R Z6791 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u67 Z555 67),Z4888,Z7478,(R u67 Z555 67)⟩,⟨Z1407,Z5529,Z1407,Z1407⟩,⟨Z2139,Z6234,Z2139,Z2139⟩,⟨Z2985,(R (R Z6882 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨Z764,Z5114,Z7624,Z764⟩,⟨(R u96 Z1557 96),Z5686,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2287 112),Z6424,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3153 u121 121),Z6999,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z1040 u68 68),Z5229,Z7816,(R Z1040 u68 68)⟩,⟨Z1749,Z5815,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z6680,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,Z7130,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z309,Z3876,Z7382,Z309⟩,⟨Z1316,Z5394,Z1316,Z1316⟩,⟨(R u35 Z1990 35),Z6029,(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨Z2749,(R (R Z6811 u4 4) u68 68),Z2749,Z2749⟩⟩,⟨⟨Z622,Z4955,Z7517,Z622⟩,⟨(R u96 Z1445 96),Z5558,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2172 74),Z6282,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3030,Z6918,Z3030,Z3030⟩⟩,⟨⟨Z883,Z5143,Z7711,Z883⟩,⟨(R u32 Z1582 32),Z5713,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,Z6494,Z2318,Z2318⟩,⟨Z3189,Z7026,Z3189,Z3189⟩⟩,⟨⟨Z1121,Z5263,(R Z7845 u119 119),Z1121⟩,⟨(R Z1844 u4 4),Z5846,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2453,(R (R Z6718 u4 4) u68 68),Z2453,Z2453⟩,⟨Z3467,(R Z7154 u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4761,Z7408,(R Z378 u4 4)⟩,⟨(R u74 Z1350 74),Z5427,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2035 48),Z6078,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2781 u114 114),(R (R Z6840 u4 4) u68 68),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z668 u69 69),Z5060,Z7551,(R Z668 u69 69)⟩,⟨(R u21 Z1483 21),Z5580,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2205,Z6328,Z2205,Z2205⟩,⟨Z3054,Z6944,Z3054,Z3054⟩⟩,⟨⟨Z941,Z5170,Z7745,Z941⟩,⟨(R u32 Z1634 32),Z5745,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2340,Z6552,Z2340,Z2340⟩,⟨Z3234,Z7072,Z3234,Z3234⟩⟩,⟨⟨(R u21 Z1151 21),Z5291,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1899,Z5872,Z1899,Z1899⟩,⟨(R u112 Z2475 112),(R (R Z6738 u4 4) u68 68),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3715,Z7327,(R u1 Z199 1)⟩,⟨(R u32 Z1216 32),Z5330,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1950,(R (R Z5977 u4 4) u68 68),Z1950,Z1950⟩,⟨Z2646,(R (R Z6777 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z519,Z4843,Z7448,Z519⟩,⟨Z1389,Z5502,Z1389,Z1389⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6144,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z2890 u119 119),(R (R Z6868 u4 4) u68 68),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z738,Z5087,Z7592,Z738⟩,⟨(R u32 Z1522 32),Z5658,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2259 48),(R Z6388 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z6984,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R Z1015 u4 4),Z5200,Z7798,(R Z1015 u4 4)⟩,⟨(R u96 Z1656 96),Z5784,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2377 112),(R Z6640 u119 119),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,Z7102,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z272 u134 134),Z3831,Z7361,(R Z272 u134 134)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5370,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1970,(R (R Z6007 u4 4) u68 68),Z1970,Z1970⟩,⟨Z2674,(R (R Z6796 u4 4) u68 68),Z2674,Z2674⟩⟩,⟨⟨(R Z561 u73 73),Z4902,(R Z7483 u119 119),(R Z561 u73 73)⟩,⟨(R u32 Z1414 32),Z5534,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,Z6250,Z2153,Z2153⟩,⟨(R (R Z2994 u114 114) u121 121),Z6887,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z773,Z5128,Z7690,Z773⟩,⟨(R u96 Z1561 96),Z5692,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,Z6429,Z2301,Z2301⟩,⟨Z3158,Z7013,Z3158,Z3158⟩⟩,⟨⟨(R u21 Z1050 21),Z5248,Z7821,(R u21 Z1050 21)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5825,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2410 48),(R Z6692 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,Z7134,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u135 135),Z3880,(R Z7392 u119 119),(R (R Z326 u3 3) u135 135)⟩,⟨(R Z1330 u10 10),Z5399,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u35 Z1996 35),Z6038,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R Z6815 u4 4) u68 68),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩⟩,⟨⟨Z634,Z5008,(R Z7527 u119 119),Z634⟩,⟨(R u96 Z1452 96),Z5563,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2179,Z6288,Z2179,Z2179⟩,⟨Z3034,Z6925,Z3034,Z3034⟩⟩,⟨⟨Z900,Z5147,Z7715,Z900⟩,⟨(R u96 Z1602 96),Z5724,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2328,Z6510,Z2328,Z2328⟩,⟨Z3206,Z7035,Z3206,Z3206⟩⟩,⟨⟨Z1138,Z5267,Z1138,Z1138⟩,⟨(R (R Z1866 u68 68) u99 99),Z5852,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u48 Z2460 48),(R (R Z6724 u4 4) u68 68),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3515,Z7158,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z395,Z4766,Z7413,Z395⟩,⟨Z1360,Z5455,Z1360,Z1360⟩,⟨(R u48 Z2045 48),Z6092,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2786 u114 114),(R (R (R Z6844 u4 4) u68 68) u119 119),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z679,Z5064,Z7559,Z679⟩,⟨Z1489,Z5586,Z1489,Z1489⟩,⟨Z2219,Z6340,Z2219,Z2219⟩,⟨Z3068,Z6951,Z3068,Z3068⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5177,Z7749,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1639 32),Z5749,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2344,Z6558,Z2344,Z2344⟩,⟨Z3250,(R Z7078 u119 119),Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1161 21),Z5296,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z1918 u97 97),(R Z5938 u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6743 u4 4) u68 68),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3615,Z7301,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3758,Z7346,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1229 96),Z5337,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1955,(R (R Z5986 u4 4) u68 68),Z1955,Z1955⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R Z6782 u4 4) u68 68),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4864,Z7452,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1398,Z5508,Z1398,Z1398⟩,⟨Z2110,(R Z6153 u119 119),Z2110,Z2110⟩,⟨Z2958,(R (R Z6873 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨Z743,Z5100,(R Z7608 u119 119),Z743⟩,⟨(R u32 Z1533 32),Z5670,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),Z6405,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3133,Z6989,Z3133,Z3133⟩⟩,⟨⟨Z1022,Z5204,Z7803,Z1022⟩,⟨Z1723,Z5788,Z1723,Z1723⟩,⟨(R u112 Z2388 112),Z6652,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3339,Z7120,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z293,Z3860,Z7374,Z293⟩,⟨(R (R Z1301 u73 73) u81 81),Z5376,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1976,(R (R (R Z6014 u4 4) u68 68) u119 119),Z1976,Z1976⟩,⟨(R Z2678 u114 114),(R (R Z6801 u4 4) u68 68),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z4910,Z7494,(R (R Z591 u4 4) u10 10)⟩,⟨(R u32 Z1424 32),Z5540,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,Z6264,Z2164,Z2164⟩,⟨Z2999,Z6893,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5134,Z7694,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1574 32),Z5697,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,(R Z6435 u119 119),Z2306,Z2306⟩,⟨Z3168,Z7017,Z3168,Z3168⟩⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149),Z5253,(R Z7828 u119 119),(R (R (R u21 (R Z1067 u17 17) 21) u53 53) u149 149)⟩,⟨(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),Z5832,(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163),(R (R u35 (R (R Z1787 u3 3) u33 33) 35) u163 163)⟩,⟨(R u112 Z2430 112),Z6704,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z336,Z3884,Z7398,Z336⟩,⟨Z1338,Z5405,Z1338,Z1338⟩,⟨(R (R Z2024 u99 99) u119 119),Z6050,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z2764,(R (R Z6831 u4 4) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R (R Z643 u9 9) u141 141),Z5028,Z7540,(R (R Z643 u9 9) u141 141)⟩,⟨Z1466,Z5570,Z1466,Z1466⟩,⟨Z2183,Z6300,Z2183,Z2183⟩,⟨Z3044,Z6931,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z908 u17 17) u50 50) u146 146),Z5154,(R Z7723 u119 119),(R (R (R Z908 u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1607 96),Z5730,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6524,Z2332,Z2332⟩,⟨Z3211,Z7061,Z3211,Z3211⟩⟩,⟨⟨(R Z1142 u85 85),Z5273,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1870 u68 68),Z5861,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u48 Z2466 48),(R (R Z6728 u4 4) u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3543,(R Z7163 u119 119),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z405 u68 68),Z4774,(R Z7419 u119 119),(R Z405 u68 68)⟩,⟨Z1370,Z5472,Z1370,Z1370⟩,⟨(R u112 Z2058 112),Z6108,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2807,(R (R Z6856 u4 4) u68 68),Z2807,Z2807⟩⟩,⟨⟨(R Z697 u10 10),Z5068,(R Z7563 u119 119),(R Z697 u10 10)⟩,⟨Z1504,Z5616,Z1504,Z1504⟩,⟨Z2234,Z6349,Z2234,Z2234⟩,⟨Z3080,(R Z6955 u119 119),Z3080,Z3080⟩⟩,⟨⟨(R u67 Z970 67),Z5182,Z7753,(R u67 Z970 67)⟩,⟨(R u96 Z1644 96),Z5758,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2349 48),Z6604,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3261 u119 119),Z7082,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1173,Z5301,Z1173,Z1173⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5954 u4 4) u68 68),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2483 112),(R (R Z6747 u4 4) u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3619,Z7305,Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39399 ok39399)
