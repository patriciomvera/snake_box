import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s21301 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 7822203192758487072784) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 9372026971011221946454) (lf 1499191) (lf 1499191)) (node (lf 16846135515) (lf 1107970178647736346) (lf 16846135515) (lf 16846135515)) (lf 3293449)) (node (node (lf 14295474329) (lf 8043618172535514284062) (lf 14295474329) (lf 14295474329)) (node (lf 4228309039) (lf 882796790993436705) (lf 4228309039) (lf 4228309039)) (node (lf 2105553) (lf 9224480013630762303526) (lf 2105553) (lf 2105553)) (lf 3342661)) (node (node (lf 122608365592731) (lf 7379517379178834346028) (lf 122608365592731) (lf 122608365592731)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 3359103)) (node (node (lf 3020201997) (lf 9371765743541136310324) (lf 3020201997) (lf 3020201997)) (node (lf 14027399313) (lf 9002704740385986658318) (lf 14027399313) (lf 14027399313)) (lf 1153058410315284696) (lf 1144009973803499566))) (node (node (node (lf 900812294652559497) (lf 8043681215233716191248) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639541) (lf 141296773742604) (lf 8120639541) (lf 8120639541)) (node (lf 6241820749) (lf 1125984577426096154) (lf 6241820749) (lf 6241820749)) (lf 3490073)) (node (node (lf 1253401) (lf 9298239963929923944478) (lf 1253401) (lf 1253401)) (node (lf 9371806279240076607646) (lf 1157554859894734918) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15369543845) (lf 1108015258624950322) (lf 15369543845) (lf 15369543845)) (lf 3539291)) (node (node (lf 29140078370853) (lf 8855355984270085161004) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698520715) (lf 1125974681821446152) (lf 14698520715) (lf 14698520715)) (lf 68727597867061) (lf 837759151089598488)) (node (node (lf 385063) (lf 9371846809433940754486) (lf 385063) (lf 385063)) (node (lf 1810645) (lf 8707610878401625505806) (lf 1810645) (lf 1810645)) (lf 139105067032763) (lf 1144016570873266234))) (node (node (node (lf 1215997190170869775) (lf 9371657643955939688476) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4228341787) (lf 1157533965415399438) (lf 4228341787) (lf 4228341787)) (node (lf 6376087583) (lf 891802890870865956) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 50031738740763) (lf 7822239234749645635624) (lf 50031738740763) (lf 50031738740763)) (node (lf 1450145) (lf 74770146230280) (lf 1450145) (lf 1450145)) (node (lf 2056427) (lf 9003074066341757288518) (lf 2056427) (lf 2056427)) (lf 3178861)) (node (node (lf 161631833538599) (lf 7379517380278345973806) (lf 161631833538599) (lf 161631833538599)) (node (lf 15906513101) (lf 1098962979258581004) (lf 15906513101) (lf 15906513101)) (lf 1135041811574325428) (lf 981874339568369694)) (node (node (lf 3288670225) (lf 9371873833230728282170) (lf 3288670225) (lf 3288670225)) (node (lf 16577716439) (lf 9224254820455253835790) (lf 16577716439) (lf 16577716439)) (lf 9445872513900345000124) (lf 1117024659922944112))) (node (node (node (lf 9346855575561) (lf 8855419025868775440412) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 1098966830100152346) (lf 8389107765) (lf 8389107765)) (node (lf 761945) (lf 1107975676206317604) (lf 761945) (lf 761945)) (lf 3359031)) (node (node (lf 33537051025421) (lf 9372080988917983051816) (lf 33537051025421) (lf 33537051025421)) (node (lf 47834058006599) (lf 693629112761401352) (lf 47834058006599) (lf 47834058006599)) (lf 139104127590605) (lf 3277175)) (node (node (lf 92919941079177) (lf 8043708253324154880046) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966972559) (lf 137447141163020) (lf 14966972559) (lf 14966972559)) (lf 136905775308983) (lf 954857689941966892)) (node (node (lf 3959873587) (lf 9371900862525073948744) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 8707601877799440515098) (lf 8120901657) (lf 8120901657)) (lf 1056889) (lf 9371702673355143708688)))) (node (node (node (node (lf 40133852274697) (lf 7379508356586416799760) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639143) (lf 9372081016405773746266) (lf 12416639143) (lf 12416639143)) (node (lf 14967070875) (lf 8707745992987516633114) (lf 14967070875) (lf 14967070875)) (lf 3211535)) (node (node (lf 14228357272) (lf 8043681222930297585694) (lf 14228357272) (lf 14228357272)) (node (lf 8523341871) (lf 1157559255793827878) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 1098986069003108402) (lf 1892581) (lf 1892581)) (lf 3293511)) (node (node (lf 1318945) (lf 7527109346167288709164) (lf 1318945) (lf 1318945)) (node (lf 114912455614661) (lf 882780298319118344) (lf 114912455614661) (lf 114912455614661)) (lf 140753663525072) (lf 734172510832263184)) (node (node (lf 59926403915789) (lf 7896107282434980642868) (lf 59926403915789) (lf 59926403915789)) (node (lf 1753300) (lf 738668407570071566) (lf 1753300) (lf 1753300)) (lf 1153058410180837560) (lf 963870386754863158))) (node (node (node (lf 24740957921293) (lf 9372080975723843518480) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 141300398063628) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 9076897047244492931098) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 1253513) (lf 7527046293573482151976) (lf 1253513) (lf 1253513)) (node (lf 1564861) (lf 141303619682408) (lf 1564861) (lf 1564861)) (node (lf 15503777959) (lf 1126035154961088562) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 99517413531813) (lf 8855364991469339918380) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772278923) (lf 78068681129996) (lf 15772278923) (lf 15772278923)) (lf 13724936101522781667380) (lf 774708756574732316)) (node (node (lf 105015105872015) (lf 9371909859828724056118) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564368581) (lf 882783596854001678) (lf 14564368581) (lf 14564368581)) (lf 1135045110511911098) (lf 1117002669690388552))) (node (node (node (lf 96217938927759) (lf 9371720694350722990108) (lf 96217938927759) (lf 96217938927759)) (node (lf 8254873627) (lf 1157560353694859278) (lf 8254873627) (lf 8254873627)) (node (lf 14967070935) (lf 1107975676205875236) (lf 14967070935) (lf 14967070935)) (lf 3457321)) (node (node (lf 120407194837147) (lf 7822320299542938452008) (lf 120407194837147) (lf 120407194837147)) (node (lf 1613893) (lf 1062924286097981448) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 1108015258624950376) (lf 62129722466349) (lf 62129722466349)) (lf 3162479)) (node (node (lf 1035927981128999074) (lf 7600896323561772761134) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323589) (lf 90166933094412) (lf 130306155323589) (lf 130306155323589)) (lf 69827109511223) (lf 900812295390167080)) (node (node (lf 11879702697) (lf 9298140900131284402234) (lf 11879702697) (lf 11879702697)) (node (lf 2023639) (lf 9076689875064563744782) (lf 2023639) (lf 2023639)) (lf 8523833463) (lf 1144052854756982908))) (node (node (node (lf 44531361898505) (lf 9372026939125384740892) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685107381) (lf 747687706754334756) (lf 12685107381) (lf 12685107381)) (node (lf 1827037) (lf 9076897052742051069988) (lf 1827037) (lf 1827037)) (lf 3350935)) (node (node (lf 10478164998020239958028) (lf 7600842279266732589100) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118211393167559) (lf 9002704737087451774984) (lf 118211393167559) (lf 118211393167559)) (lf 8855504637150434525356) (lf 3449251)) (node (node (lf 6789194545579406164104) (lf 9371900848231422787630) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436448785) (lf 1098987168514752524) (lf 5436448785) (lf 5436448785)) (lf 1144050661371723958) (lf 1135001675037114412)) (node (node (lf 1482805) (lf 9372081006510169096264) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 747682203894595610) (lf 14564384921) (lf 14564384921)) (lf 2105593) (lf 7379472327789397770256)))) (node (node (node (node (lf 1188989886728962057) (lf 7379517363785671557136) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16577388711) (lf 10805583884) (lf 16577388711) (lf 16577388711)) (node (lf 1794203) (lf 891797395594592282) (lf 1794203) (lf 1794203)) (lf 3408145)) (node (node (lf 14429708441) (lf 8855364983772758523934) (lf 14429708441) (lf 14429708441)) (node (lf 12819325087) (lf 141303082745906) (lf 12819325087) (lf 12819325087)) (node (lf 1892515) (lf 1062958370958917682) (lf 1892515) (lf 1892515)) (lf 3391821)) (node (node (lf 270353) (lf 9371783753541599313964) (lf 270353) (lf 270353)) (node (lf 7969930299079227113608) (lf 1098953083654127624) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8255348851) (lf 783715955024183312)) (node (node (lf 103365905588388) (lf 8043699249423435006004) (lf 103365905588388) (lf 103365905588388)) (node (lf 64327672045637) (lf 8707601871202370748430) (lf 64327672045637) (lf 64327672045637)) (lf 68727732068411) (lf 918836589504331834))) (node (node (node (lf 1206988891270283277) (lf 8043618169236979400728) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 12416622761) (lf 141303619682316) (lf 12416622761) (lf 12416622761)) (node (lf 14832853149) (lf 7231871364596804927524) (lf 14832853149) (lf 14832853149)) (lf 3440927)) (node (node (lf 2080612379) (lf 7527055300772736909352) (lf 2080612379) (lf 2080612379)) (node (lf 2105535) (lf 1157560360003092588) (lf 2105535) (lf 2105535)) (node (lf 62129453998121) (lf 1126007667170279492) (lf 62129453998121) (lf 62129453998121)) (lf 3195235)) (node (node (lf 8412526040113757855906) (lf 9371909854331165917228) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128657491853450) (lf 1107963581577674764) (lf 128657491853450) (lf 128657491853450)) (lf 136905641205973) (lf 918823944650850332)) (node (node (lf 104465417232526) (lf 7527172404258653405242) (lf 104465417232526) (lf 104465417232526)) (node (lf 1761367) (lf 1098956382189010958) (lf 1761367) (lf 1761367)) (lf 68727329366077) (lf 1144026466477916236))) (node (node (node (lf 113810124955787) (lf 9371729701549977747484) (lf 113810124955787) (lf 113810124955787)) (node (lf 1126004373065261210) (lf 1157516374034399258) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038159) (lf 9076680879959936892964) (lf 14967038159) (lf 14967038159)) (lf 3244331)) (node (node (lf 120407194820747) (lf 7822338313941447966760) (lf 120407194820747) (lf 120407194820747)) (node (lf 178126521466949) (lf 639585917232857096) (lf 178126521466949) (lf 178126521466949)) (lf 1639371844329504812) (lf 3342703)) (node (node (lf 57727112241189) (lf 9297996778346138517550) (lf 57727112241189) (lf 57727112241189)) (node (lf 6375989319) (lf 91266444738572) (lf 6375989319) (lf 6375989319)) (lf 13798732086666477846614) (lf 1116985077504344104)) (node (node (lf 11879686289) (lf 9372062984415078187066) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 9076897040647423164430) (lf 5973401673) (lf 5973401673)) (lf 140204310257855) (lf 6198817656675055681552))) (node (node (node (lf 114908697059465) (lf 6862963501421172195358) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058221) (lf 1157532867380150308) (lf 12685058221) (lf 12685058221)) (node (lf 1826977) (lf 91266444836902) (lf 1826977) (lf 1826977)) (lf 3506497)) (node (node (lf 34636696870927) (lf 9297942734051098345516) (lf 34636696870927) (lf 34636696870927)) (node (lf 117661570236615) (lf 7231862342004387381256) (lf 117661570236615) (lf 117661570236615)) (lf 8523751503) (lf 3244411)) (node (node (lf 828759099802173576) (lf 9150666020136072118318) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448525) (lf 1126029657402867724) (lf 14027448525) (lf 14027448525)) (lf 2039929) (lf 900815593925050414)) (node (node (lf 11363716799950966136868) (lf 9372062994310682837068) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16711885001) (lf 9002758790178584969242) (lf 16711885001) (lf 16711885001)) (lf 3252619) (lf 9297933711458680799248)))) (node (node (node (node (lf 92369178460297) (lf 8043618164838932889616) (lf 92369178460297) (lf 92369178460297)) (node (lf 3825655833) (lf 141296371826696) (lf 3825655833) (lf 3825655833)) (node (lf 6241869909) (lf 9224263834251578359834) (lf 6241869909) (lf 6241869909)) (lf 3522833)) (node (node (lf 14362591384) (lf 8855419026968287068190) (lf 14362591384) (lf 14362591384)) (node (lf 17114325175) (lf 141300398358596) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 129749620686898) (lf 15906676933) (lf 15906676933)) (lf 3539285)) (node (node (lf 1319057) (lf 9371846803936382615596) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 891787499989942280) (lf 972891882211803272) (lf 972891882211803272)) (lf 8255332403) (lf 927831143100301328)) (node (node (lf 129754989961380) (lf 9372080995515052818484) (lf 129754989961380) (lf 129754989961380)) (node (lf 16443449557) (lf 747675606824828942) (lf 16443449557) (lf 16443449557)) (lf 13946306041455445950522) (lf 981886984287633466))) (node (node (node (lf 25840603766799) (lf 6346391615862070296604) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622825) (lf 1157509776159227918) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 9002758795676143108132) (lf 16980353181) (lf 16980353181)) (lf 3260709)) (node (node (lf 6107144219) (lf 7527082322370501181480) (lf 6107144219) (lf 6107144219)) (node (lf 2105533) (lf 1157562559697469558) (lf 2105533) (lf 2105533)) (node (lf 1621357445551554600) (lf 9224471022924181962820) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3342691)) (node (node (lf 1368103) (lf 9372080991117006307372) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 882790193923571724) (lf 59928551661581) (lf 59928551661581)) (lf 1135043461982748884) (lf 1144003926019784732)) (node (node (lf 3288719377) (lf 9298059835337991585850) (lf 3288719377) (lf 3288719377)) (node (lf 1777879) (lf 882783599270068238) (lf 1777879) (lf 1777879)) (lf 139105067245805) (lf 1117010366271782998))) (node (node (node (lf 927837190414786698) (lf 9297996768450533867548) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4094124061) (lf 891801247240732698) (lf 4094124061) (lf 4094124061)) (node (lf 14966972575) (lf 9002902910864219226148) (lf 14966972575) (lf 14966972575)) (lf 3277107)) (node (node (lf 981886983952629915) (lf 7896161319033439420456) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125358017413317) (lf 9076437670186895654920) (lf 125358017413317) (lf 125358017413317)) (lf 139104396091621) (lf 3277173)) (node (node (lf 89464347826477860678582280) (lf 9371846805035894243374) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14027448463) (lf 6979731468) (lf 14027448463) (lf 14027448463)) (lf 140204444672215) (lf 837764099630121004)) (node (node (lf 16174686353) (lf 9298077857433082495048) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 738675004639838234) (lf 8120901717) (lf 8120901717)) (lf 1153061708849987774) (lf 7379454313390888255504))) (node (node (node (lf 7674638256168252850312) (lf 7379508364282998194206) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 1157559255659610148) (lf 16980091053) (lf 16980091053)) (node (lf 1810593) (lf 1125991174495420454) (lf 1810593) (lf 1810593)) (lf 3195205)) (node (node (lf 10551960982613844549646) (lf 7822230229749414133804) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1646665) (lf 9076536749378697986056) (lf 1646665) (lf 1646665)) (lf 201219084517454) (lf 3416479)) (node (node (lf 19998818348) (lf 7379517383576880857140) (lf 19998818348) (lf 19998818348)) (node (lf 14027432137) (lf 7231817309306648477710) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445950812216) (lf 963865988708352046)) (node (node (lf 134702859460773) (lf 9372026966613175435342) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765696389844770185242) (lf 891797393312727066) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3482023) (lf 6862972500923845558288))))) (node (node (node (node (node (lf 1327242) (lf 8855220860888101011472) (lf 1327242) (lf 1327242)) (node (lf 65424633258023) (lf 9372081014206750490710) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853147) (lf 1125984577425653786) (lf 14832853147) (lf 14832853147)) (lf 3244301)) (node (node (lf 14295670937) (lf 8855274911780210950174) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 882796795087323174) (lf 4228309023) (lf 4228309023)) (node (lf 1712289) (lf 891820483057057842) (lf 1712289) (lf 1712289)) (lf 3162439)) (node (node (lf 12819095695) (lf 7527091331768779194412) (lf 12819095695) (lf 12819095695)) (node (lf 57729259970569) (lf 747672311913824264) (lf 57729259970569) (lf 57729259970569)) (lf 7584194665) (lf 3383707)) (node (node (lf 7315234853) (lf 8043618184630142189620) (lf 7315234853) (lf 7315234853)) (node (lf 16174948497) (lf 9076491716680959082510) (lf 16174948497) (lf 16174948497)) (lf 1153058410315284664) (lf 837768497676632116))) (node (node (node (lf 10403045515) (lf 9371846788543219826704) (lf 10403045515) (lf 10403045515)) (node (lf 3825541145) (lf 88521021014028) (lf 3825541145) (lf 3825541145)) (node (lf 8389369941) (lf 9003074042152501477402) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 1261056277933719577) (lf 9372026940224896368670) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 516153) (lf 1157559257941311558) (lf 516153) (lf 516153)) (node (lf 1099008066820014244) (lf 1126029657402867762) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3318163)) (node (node (lf 160531650773029) (lf 9298077842039919706156) (lf 160531650773029) (lf 160531650773029)) (node (lf 15772262539) (lf 693632409685573644) (lf 15772262539) (lf 15772262539)) (lf 66528305913909) (lf 900809545872900120)) (node (node (lf 385039) (lf 7822338321638029361206) (lf 385039) (lf 385039)) (node (lf 16443416773) (lf 9002758783581515202574) (lf 16443416773) (lf 16443416773)) (lf 140204578660539) (lf 918844286085726280))) (node (node (node (lf 1216014783430656015) (lf 7527046286976412385308) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 3959840795) (lf 141296774479886) (lf 3959840795) (lf 3959840795)) (node (lf 8523604055) (lf 90166933209124) (lf 8523604055) (lf 8523604055)) (lf 3309863)) (node (node (lf 6107389979) (lf 9371765736944066543656) (lf 6107389979) (lf 6107389979)) (node (lf 2105521) (lf 882780298318807048) (lf 2105521) (lf 2105521)) (node (lf 1941613) (lf 9076897071433748742214) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 100617059377319) (lf 7527091332868290822190) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832738501) (lf 1125984577425457164) (lf 14832738501) (lf 14832738501)) (lf 9298276040562678857908) (lf 774711505823563816)) (node (node (lf 7583703081) (lf 8043735281518988918842) (lf 7583703081) (lf 7583703081)) (node (lf 1827031) (lf 891790798524825614) (lf 1827031) (lf 1827031)) (lf 9445872513899808129212) (lf 1135039058432458864))) (node (node (node (lf 26939175854093) (lf 9150566931048665137180) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094009373) (lf 1125988427864424474) (lf 4094009373) (lf 4094009373)) (node (lf 729169) (lf 1125990074984235044) (lf 729169) (lf 729169)) (lf 3506487)) (node (node (lf 51129237069837) (lf 6862972516317008347180) (lf 51129237069837) (lf 51129237069837)) (node (lf 179225630408775) (lf 7231817306008113594376) (lf 179225630408775) (lf 179225630408775)) (lf 139104127393965) (lf 3309943)) (node (node (lf 97318121824393) (lf 8855364992568851546158) (lf 97318121824393) (lf 97318121824393)) (node (lf 122609439662223) (lf 1062957271447273484) (lf 122609439662223) (lf 122609439662223)) (lf 140204310323415) (lf 963864889196724268)) (node (node (lf 7717969971) (lf 9371909869724328706120) (lf 7717969971) (lf 7717969971)) (node (lf 14564384981) (lf 9002749782979330211866) (lf 14564384981) (lf 14564384981)) (lf 1056881) (lf 6420241635954756255760)))) (node (node (node (node (lf 40134926016521) (lf 7527082309176361648144) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577405111) (lf 9372063014101892137072) (lf 16577405111) (lf 16577405111)) (node (lf 16846151899) (lf 9002893898167406329882) (lf 16846151899) (lf 16846151899)) (lf 3244303)) (node (node (lf 14228553880) (lf 7600977379558972555294) (lf 14228553880) (lf 14228553880)) (node (lf 8523341855) (lf 1157560355305472038) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 1107993268392067122) (lf 1925349) (lf 1925349)) (lf 3342663)) (node (node (lf 270367) (lf 7600896322462261133356) (lf 270367) (lf 270367)) (node (lf 110514274869385) (lf 891787497708077064) (lf 110514274869385) (lf 110514274869385)) (lf 140753663295664) (lf 734173610343907344)) (node (node (lf 90673421238059478307602444) (lf 9150485879449511854132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1786068) (lf 7231862345302922264590) (lf 1786068) (lf 1786068)) (lf 2056315) (lf 1116992774085738550))) (node (node (node (lf 42333143965709) (lf 8043483061248158040088) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 141300532297740) (lf 12416639145) (lf 12416639145)) (node (lf 14832853205) (lf 9224470999834437779482) (lf 14832853205) (lf 14832853205)) (lf 3522845)) (node (node (lf 1515673) (lf 7822194198753371848744) (lf 1515673) (lf 1515673)) (node (lf 1564857) (lf 141303753916520) (lf 1564857) (lf 1564857)) (node (lf 135255433986214) (lf 9002902928456405270596) (lf 135255433986214) (lf 135255433986214)) (lf 3514795)) (node (node (lf 125905692598437) (lf 9371873825534146887724) (lf 125905692598437) (lf 125905692598437)) (node (lf 128657491869900) (lf 891790796242665484) (lf 128657491869900) (lf 128657491869900)) (lf 139104933028069) (lf 783715955829489692)) (node (node (lf 855780697969049742) (lf 9372026953419035902006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443449557) (lf 891790796242960398) (lf 16443449557) (lf 16443449557)) (lf 1144052309766652090) (lf 1144024267454660680))) (node (node (node (lf 113810124972175) (lf 6862972507520915324956) (lf 113810124972175) (lf 113810124972175)) (node (lf 94905178124558541550665754) (lf 1157562552718147598) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070927) (lf 1125990074983792676) (lf 14967070927) (lf 14967070927)) (lf 3522857)) (node (node (lf 120407060603019) (lf 7896107275837910876200) (lf 120407060603019) (lf 120407060603019)) (node (lf 46734412161093) (lf 5682236760618164142088) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 9224480056511715786868) (lf 68726792233005) (lf 68726792233005)) (lf 3211631)) (node (node (lf 1035927981531652258) (lf 7896044228741662457902) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 130306960629957) (lf 1062939679260966924) (lf 130306960629957) (lf 130306960629957)) (lf 66528440148023) (lf 918826693899681832)) (node (node (lf 11879702673) (lf 9371927876426256826426) (lf 11879702673) (lf 11879702673)) (node (lf 16577650887) (lf 9224263827654508593166) (lf 16577650887) (lf 16577650887)) (lf 8523833407) (lf 6346382602065745772560))) (node (node (node (lf 82209907429036952849072140) (lf 9372080982320913285148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 882795691481792545) (lf 12685107373) (lf 12685107373)) (node (lf 1827033) (lf 9224471005331995918372) (lf 1827033) (lf 1827033)) (lf 3408193)) (node (node (lf 12684861595) (lf 7822203208151649861676) (lf 12684861595) (lf 12684861595)) (node (lf 127007486189767) (lf 9224065665972369047560) (lf 127007486189767) (lf 127007486189767)) (lf 9298240007368015970476) (lf 3473785)) (node (node (lf 828759099802173604) (lf 8855419035764380090414) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7583965257) (lf 1126008766681628684) (lf 7583965257) (lf 7583965257)) (lf 1144050661371592886) (lf 1144008874291871788)) (node (node (lf 33538661834789) (lf 9298086866831360507980) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564368585) (lf 7231871359099246788634) (lf 14564368585) (lf 14564368585)) (lf 2105585) (lf 7527046280379342618640)))) (node (node (node (node (lf 110511187435657) (lf 7527091316375616405520) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974287311014) (lf 17247830049) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16846119067) (lf 8707755000186771390490) (lf 16846119067) (lf 16846119067)) (lf 3440913)) (node (node (lf 14429905049) (lf 9371873817837565493278) (lf 14429905049) (lf 14429905049)) (node (lf 17114325179) (lf 141303619682354) (lf 17114325179) (lf 17114325179)) (node (lf 1925283) (lf 1098987168514752562) (lf 1925283) (lf 1925283)) (lf 3457357)) (node (node (lf 1319071) (lf 7527172396562072010796) (lf 1319071) (lf 1319071)) (node (lf 936859236700815496) (lf 1107960283043086344) (lf 936859236700815496) (lf 936859236700815496)) (lf 7852679219) (lf 837759150552727568)) (node (node (lf 1062952877965025444) (lf 9371864822732938641460) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1531287651155116117) (lf 9002749776382260445198) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 68727731871803) (lf 927843788759089210))) (node (node (node (lf 1207006484530069517) (lf 9371864807339775852568) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622745) (lf 141303753916428) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 7305658340891777351716) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 32437673631771) (lf 7822203205952626606120) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548473) (lf 1157562559026380908) (lf 1548473) (lf 1548473)) (node (lf 66527500509225) (lf 9076861041537218084932) (lf 66527500509225) (lf 66527500509225)) (lf 3228003)) (node (node (lf 1026915284316102818) (lf 9298140892434703007788) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128657491869834) (lf 738675003700232204) (lf 128657491869834) (lf 128657491869834)) (lf 136905641074869) (lf 954852741669879836)) (node (node (lf 855780697969049742) (lf 7600959380553625829434) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1540295950055702615) (lf 1107963581577969678) (lf 1540295950055702615) (lf 1540295950055702615)) (lf 114852675792889672658288700) (lf 1080977171206242382))) (node (node (node (lf 113811198828687) (lf 7379508363183486566428) (lf 113811198828687) (lf 113811198828687)) (node (lf 137451571470490) (lf 88521021210650) (lf 137451571470490) (lf 137451571470490)) (node (lf 17114587351) (lf 9224254832549881741348) (lf 17114587351) (lf 17114587351)) (lf 3309867)) (node (node (lf 120409073868939) (lf 8043699242826365239336) (lf 120409073868939) (lf 120409073868939)) (node (lf 117111747322053) (lf 7231763262812585050120) (lf 117111747322053) (lf 117111747322053)) (lf 1639378441399271468) (lf 3441009)) (node (node (lf 57727112241161) (lf 9371783754641110941742) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181903) (lf 1062940778772611084) (lf 5302181903) (lf 5302181903)) (lf 13798732086666477846582) (lf 1134999476013858856)) (node (node (lf 16174686381) (lf 9372080998813587701818) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 9224470993237368012814) (lf 8120901719) (lf 8120901719)) (lf 1153061709118619870) (lf 8043492064049366286352))) (node (node (node (lf 792721505079378056) (lf 8043555122140730982430) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12685058205) (lf 1157533966891794468) (lf 12685058205) (lf 12685058205)) (node (lf 1810649) (lf 1062940778772709414) (lf 1810649) (lf 1810649)) (lf 3522881)) (node (node (lf 52228882915343) (lf 9371729710346070769708) (lf 52228882915343) (lf 52228882915343)) (node (lf 126457663258823) (lf 7305649318299359805448) (lf 126457663258823) (lf 126457663258823)) (lf 8523751471) (lf 3342715)) (node (node (lf 828759099802157192) (lf 9298239972726016966702) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027448521) (lf 6051225688587089690638) (lf 14027448521) (lf 14027448521)) (lf 66528440393833) (lf 918829992434565166)) (node (node (lf 12416622757) (lf 9372081008709192351820) (lf 12416622757) (lf 12416622757)) (node (lf 14564270233) (lf 9076545766473557393434) (lf 14564270233) (lf 14564270233)) (lf 3350935) (lf 9371720687753653223440)))) (node (node (node (node (lf 109961364504713) (lf 7527172381168909221904) (lf 109961364504713) (lf 109961364504713)) (node (lf 8120639543) (lf 1157554855733985288) (lf 8120639543) (lf 8120639543)) (node (lf 6241869901) (lf 1062934181703385114) (lf 6241869901) (lf 6241869901)) (lf 3408153)) (node (node (lf 117659959279768) (lf 9150566932148176764958) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819226783) (lf 1157554859760517188) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 134148204068914) (lf 15906676901) (lf 15906676901)) (lf 3359063)) (node (node (lf 1351843) (lf 7600977387255553949740) (lf 1351843) (lf 1351843)) (node (lf 14698537165) (lf 1062924286098735112) (lf 14698537165) (lf 14698537165)) (lf 2007157) (lf 963859940119330832)) (node (node (lf 1062952877965025444) (lf 8043618185729653817398) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1777877) (lf 7231871352502177021966) (lf 1777877) (lf 1777877)) (lf 13946297033705831219258) (lf 1080966176089964602))) (node (node (node (lf 43432789811215) (lf 6862900449926877265948) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622809) (lf 1157515273717448718) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 9076545771971115532324) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3309861)) (node (node (lf 50031738724379) (lf 7822230227550390878248) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 639585914816921608) (lf 1515697) (lf 1515697)) (node (lf 1621361843598065704) (lf 9224480030123436720196) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3178857)) (node (node (lf 30239724216359) (lf 7527082325669036064814) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802504204) (lf 891797393312530444) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 1135043461982748852) (lf 783715955963707422)) (node (node (lf 3288703017) (lf 9371846811632964010042) (lf 3288703017) (lf 3288703017)) (node (lf 14564384967) (lf 8707745986390446866446) (lf 14564384967) (lf 14564384967)) (lf 139105067180221) (lf 1135024764781297750))) (node (node (node (lf 927837191354318991) (lf 9371783744745506291740) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8389107771) (lf 88521021653018) (lf 8389107771) (lf 8389107771)) (node (lf 17114587295) (lf 9076689887159191650340) (lf 17114587295) (lf 17114587295)) (lf 3326259)) (node (node (lf 981886983818403978) (lf 8043735271623384268840) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 125358554284229) (lf 9224011622776840503304) (lf 125358554284229) (lf 125358554284229)) (lf 139104396091597) (lf 3309941)) (node (node (lf 89464347826477860678565896) (lf 7822338317239982850094) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 114912858267791) (lf 129749620244492) (lf 114912858267791) (lf 114912858267791)) (lf 140204444672183) (lf 900814494413422636)) (node (node (lf 3691421747) (lf 9371864833728054919240) (lf 3691421747) (lf 3691421747)) (node (lf 5973385241) (lf 7231862351899992031258) (lf 5973385241) (lf 5973385241)) (lf 2105473) (lf 7527028265980833103888))) (node (node (node (lf 936845490254913672) (lf 7527082316872943042590) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 16980091037) (lf 1157560355171254308) (lf 16980091037) (lf 16980091037)) (node (lf 1777873) (lf 882796793409601574) (lf 1777873) (lf 1777873)) (lf 3227973)) (node (node (lf 10671579279) (lf 8855247897879028072492) (lf 10671579279) (lf 10671579279)) (node (lf 48933166964805) (lf 9224110701968642834440) (lf 48933166964805) (lf 48933166964805)) (lf 201219084517422) (lf 3441021)) (node (node (lf 19998916652) (lf 7527091336166825705524) (lf 19998916652) (lf 19998916652)) (node (lf 16174948557) (lf 7305604285601620901902) (lf 16174948557) (lf 16174948557)) (lf 113643749955257345633878072) (lf 1080959579020197934)) (node (node (lf 16443220149) (lf 9372062995410194464846) (lf 16443220149) (lf 16443220149)) (node (lf 1810651) (lf 84669375070234) (lf 1810651) (lf 1810651)) (lf 3514795) (lf 7379481334988652527632))))) (node (node (node (node (node (lf 1122313) (lf 9371729694952907980816) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855654) (lf 9298239996915272777818) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139035) (lf 7305793443383040573466) (lf 138003542139035) (lf 138003542139035)) (lf 3293453)) (node (node (lf 14295670941) (lf 9297996769550045495326) (lf 14295670941) (lf 14295670941)) (node (lf 8523341879) (lf 141298385092646) (lf 8523341879) (lf 8523341879)) (node (lf 9445732885817342951584) (lf 107759119401010) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211591)) (node (node (lf 14966579343) (lf 7822239236948668891180) (lf 14966579343) (lf 14966579343)) (node (lf 99135754527527676485877768) (lf 8707610875103090622472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584194609) (lf 3539327)) (node (node (lf 7315234829) (lf 7527172400960118521908) (lf 7315234829) (lf 7315234829)) (node (lf 14698602709) (lf 9224065669270903930894) (lf 14698602709) (lf 14698602709)) (lf 9445854497302812229816) (lf 927840490224205876))) (node (node (node (lf 1171595) (lf 9371864802941729341456) (lf 1171595) (lf 1171595)) (node (lf 8120639529) (lf 107762944606220) (lf 8120639529) (lf 8120639529)) (node (lf 6241820701) (lf 9076861018447473901594) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 10330573028833030774792) (lf 9372080983420424912926) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 516145) (lf 1157562556476244038) (lf 516145) (lf 516145)) (node (lf 16577781959) (lf 1108019656671526962) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 160532187643941) (lf 9371864818334892130348) (lf 160532187643941) (lf 160532187643941)) (node (lf 15772377295) (lf 738668406630367244) (lf 15772377295) (lf 15772377295)) (lf 68727329169461) (lf 734173611149213724)) (node (node (lf 3154436111) (lf 9371864823832450269238) (lf 3154436111) (lf 3154436111)) (node (lf 1745093) (lf 9076545759876487626766) (lf 1745093) (lf 1745093)) (lf 1144052860663447770) (lf 954873083104755784))) (node (node (node (lf 1216014783430770703) (lf 8043555121041219354652) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8254873651) (lf 1157554856136638478) (lf 8254873651) (lf 8254873651)) (node (lf 6376054815) (lf 1062939679261081636) (lf 6376054815) (lf 6376054815)) (lf 3326247)) (node (node (lf 87421711769739) (lf 8043618178033072422952) (lf 87421711769739) (lf 87421711769739)) (node (lf 2105505) (lf 891787497707765768) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 9224471024023693590598) (lf 68727060930637) (lf 68727060930637)) (lf 3309933)) (node (node (lf 819750800968704162) (lf 7822239238048180518958) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 15906480325) (lf 90163309215756) (lf 15906480325) (lf 15906480325)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 7583703057) (lf 8855419042361449857082) (lf 7583703057) (lf 7583703057)) (node (lf 16577650887) (lf 8707754993589701623822) (lf 16577650887) (lf 16577650887)) (lf 9445872510601273245884) (lf 1144046257687216240))) (node (node (node (lf 44531361898509) (lf 9298140883638609985564) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107757) (lf 1157562553523453978) (lf 8389107757) (lf 8389107757)) (node (lf 663585) (lf 9003074047650059616292) (lf 663585) (lf 663585)) (lf 3359035)) (node (node (lf 10478164998020239958042) (lf 7379481350381815316524) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 179226167279687) (lf 7305604282303086018568) (lf 179226167279687) (lf 179226167279687)) (lf 9298240007368016167116) (lf 3408249)) (node (node (lf 101716168335497) (lf 9150512897748741242926) (lf 101716168335497) (lf 101716168335497)) (node (lf 999913480378695822) (lf 108858631045132) (lf 999913480378695822) (lf 999913480378695822)) (lf 140204310192311) (lf 981879287706239020)) (node (node (lf 7718002739) (lf 9372026963314640552008) (lf 7718002739) (lf 7718002739)) (node (lf 14564384969) (lf 9076536759274302636058) (lf 14564384969) (lf 14564384969)) (lf 2105599) (lf 6715389541134645952528)))) (node (node (node (node (lf 40134926082057) (lf 7822230214356251344912) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819292327) (lf 9372081028500401651824) (lf 12819292327) (lf 12819292327)) (node (lf 138003676356763) (lf 9076680874462378754074) (lf 138003676356763) (lf 138003676356763)) (lf 3293455)) (node (node (lf 14228553884) (lf 8043699237328807100446) (lf 14228553884) (lf 14228553884)) (node (lf 12819325111) (lf 1157562554328760358) (lf 12819325111) (lf 12819325111)) (node (lf 1876131) (lf 1126007667169984562) (lf 1876131) (lf 1876131)) (lf 3457353)) (node (node (lf 270365) (lf 8043618180232095678508) (lf 270365) (lf 270365)) (node (lf 114912455598217) (lf 74773770420232) (lf 114912455598217) (lf 114912455598217)) (lf 1153054011597390000) (lf 756694357259911184)) (node (node (lf 130304007577765) (lf 9371846808334429126708) (lf 130304007577765) (lf 130304007577765)) (node (lf 1786070) (lf 7305649321597894688782) (lf 1786070) (lf 1786070)) (lf 69827377979483) (lf 1144014371850010678))) (node (node (node (lf 42334217707533) (lf 8043492068447412797464) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 17247830028) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 9224480007033692536858) (lf 14832853197) (lf 14832853197)) (lf 3359007)) (node (node (lf 1777817) (lf 9371720700947792756776) (lf 1777817) (lf 1777817)) (node (lf 1564849) (lf 141304022384744) (lf 1564849) (lf 1564849)) (node (lf 66528037642313) (lf 9076689904751377694788) (lf 66528037642313) (lf 66528037642313)) (lf 3539297)) (node (node (lf 125906229469349) (lf 9150539918246993887276) (lf 125906229469349) (lf 125906229469349)) (node (lf 119860593524874) (lf 78072305008652) (lf 119860593524874) (lf 119860593524874)) (lf 139104933028053) (lf 837759151358033948)) (node (node (lf 104465417232550) (lf 9372062982216054931510) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832804037) (lf 78072305303566) (lf 14832804037) (lf 14832804037)) (lf 2072701) (lf 1080976071694614604))) (node (node (node (lf 113811198713999) (lf 7600842270470639566876) (lf 113811198713999) (lf 113811198713999)) (node (lf 104466222637210) (lf 738678859909857306) (lf 104466222637210) (lf 104466222637210)) (node (lf 17114587355) (lf 882795693897973796) (lf 17114587355) (lf 17114587355)) (lf 3162411)) (node (node (lf 120409073885339) (lf 9371846801737359360040) (lf 120409073885339) (lf 120409073885339)) (node (lf 178125984563269) (lf 6051171642093026263048) (lf 178125984563269) (lf 178125984563269)) (lf 1639378441600868428) (lf 3244399)) (node (node (lf 1384489) (lf 8043618181331607306286) (lf 1384489) (lf 1384489)) (node (lf 1062970472298815684) (lf 1125990074983677964) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 69826975260759) (lf 927833893154439208)) (node (node (lf 16174686383) (lf 9298239979323086733370) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 9076861011850404134926) (lf 1777753) (lf 1777753)) (lf 115457138711704186634616894) (lf 7379400270195359711248))) (node (node (node (lf 82209907429036952849072136) (lf 8043537107742221467678) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 882795697723179044) (lf 12685107357) (lf 12685107357)) (node (lf 1827025) (lf 882796790993535014) (lf 1827025) (lf 1827025)) (lf 3440961)) (node (node (lf 990895282853224602) (lf 8043564137036567134252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023060679) (lf 6125057697579801018376) (lf 127008023060679) (lf 127008023060679)) (lf 9298226494919463764140) (lf 3187075)) (node (node (lf 792726454291169416) (lf 9298140893534214635566) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436416017) (lf 129749620686860) (lf 5436416017) (lf 5436416017)) (lf 1117028512710705334) (lf 810743601377476654)) (node (node (lf 64324987412517) (lf 9371900864724097204300) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711885013) (lf 7305658335394219212826) (lf 16711885013) (lf 16711885013)) (lf 3187075) (lf 7822194185559232315408)))) (node (node (node (node (lf 110512261177481) (lf 7822239221555506102288) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 141296371073032) (lf 3825655861) (lf 3825655861)) (node (lf 16846119067) (lf 9002902905366661087258) (lf 16846119067) (lf 16846119067)) (lf 3457297)) (node (node (lf 14429905055) (lf 8043735266125826129950) (lf 14429905055) (lf 14429905055)) (node (lf 12819292335) (lf 141303753916466) (lf 12819292335) (lf 12819292335)) (node (lf 128658297356450) (lf 1107994367903711282) (lf 128658297356450) (lf 128658297356450)) (lf 3391829)) (node (node (lf 1319069) (lf 7822320301741961707564) (lf 1319069) (lf 1319069)) (node (lf 972888033719779464) (lf 1125974681821003784) (lf 972888033719779464) (lf 972888033719779464)) (lf 8255365235) (lf 900809545336029200)) (node (node (lf 129754184655012) (lf 9371900851529957670964) (lf 129754184655012) (lf 129754184655012)) (node (lf 12544308438262711230532) (lf 9076536752677232869390) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 69827243696187) (lf 954865386523361338))) (node (node (node (lf 1207006484530167821) (lf 9372026936926361485336) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622837) (lf 141304022384652) (lf 16711622837) (lf 16711622837)) (node (lf 16980353237) (lf 747687705076613156) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 50029859676187) (lf 9371729708147047514152) (lf 50029859676187) (lf 50029859676187)) (node (lf 1548465) (lf 1157560360539963508) (lf 1548465) (lf 1548465)) (node (lf 1621361844068098120) (lf 9224434994127162933316) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3260771)) (node (node (lf 1026919682362613922) (lf 9372026947921477763116) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1679437) (lf 747682203089190924) (lf 1679437) (lf 1679437)) (lf 139104664461525) (lf 981874339434151964)) (node (node (lf 104465350049934) (lf 8855337977568157040698) (lf 104465350049934) (lf 104465350049934)) (node (lf 14564384967) (lf 1125977980355887118) (lf 14564384967) (lf 14564384967)) (lf 114852675792889672121417788) (lf 1144027565989544014))) (node (node (node (lf 783713206245908618) (lf 9371765730346996776988) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451705688218) (lf 141297579343898) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967038111) (lf 891802893152731172) (lf 14967038111) (lf 14967038111)) (lf 3326251)) (node (node (lf 837756402579759242) (lf 9371864816135868874792) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840344261) (lf 7305550239107557474312) (lf 125907840344261) (lf 125907840344261)) (lf 139104396091627) (lf 3482023)) (node (node (lf 57727112224777) (lf 7600959373956556062766) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989263) (lf 107756703334412) (lf 6375989263) (lf 6375989263)) (lf 13798705064518622036022) (lf 1144006675268616232)) (node (node (lf 11879653521) (lf 7822338331533634011208) (lf 11879653521) (lf 11879653521)) (node (lf 5973401625) (lf 9224480000436622770190) (lf 5973401625) (lf 5973401625)) (lf 9445881521099733975230) (lf 8855148803294062952464))) (node (node (node (lf 936836693155233928) (lf 7600842271570151194654) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16980091061) (lf 141298250874916) (lf 16980091061) (lf 16980091061)) (node (lf 1810641) (lf 1098969576328544294) (lf 1810641) (lf 1810641)) (lf 3547567)) (node (node (lf 10551960966121102983182) (lf 6715425585324827770924) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 126458200129735) (lf 738665112659066888) (lf 126458200129735) (lf 126458200129735)) (lf 7583948847) (lf 3375485)) (node (node (lf 3959808045) (lf 9372062977818008420398) (lf 3959808045) (lf 3959808045)) (node (lf 16174948559) (lf 6125012664882062114830) (lf 16174948559) (lf 16174948559)) (lf 66528306077785) (lf 927837191689322542)) (node (node (lf 134702591025317) (lf 9150666037728258162766) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711884953) (lf 9224119719063502241818) (lf 16711884953) (lf 16711884953)) (lf 3416479) (lf 6641611572038928285712)))) (node (node (node (node (lf 109962438246537) (lf 7822320286348798918672) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825639465) (lf 1157559253780561928) (lf 3825639465) (lf 3825639465)) (node (lf 8389369947) (lf 1098962979259219994) (lf 8389369947) (lf 8389369947)) (lf 3424537)) (node (node (lf 14362787992) (lf 9298140884738121613342) (lf 14362787992) (lf 14362787992)) (node (lf 17114325167) (lf 1157559257807093828) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 135247849914418) (lf 16443547845) (lf 16443547845)) (lf 3539287)) (node (node (lf 1368227) (lf 7896125292435443646508) (lf 1368227) (lf 1368227)) (node (lf 15772278989) (lf 1098953083654569992) (lf 15772278989) (lf 15772278989)) (lf 68727329415253) (lf 981874338628845584)) (node (node (lf 1433647) (lf 9371783759039157452854) (lf 1433647) (lf 1433647)) (node (lf 14832804037) (lf 7305658328797149446158) (lf 14832804037) (lf 14832804037)) (lf 13946306040905085960250) (lf 1116994973108994106))) (node (node (node (lf 43433863553039) (lf 8043492070646436053020) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 1157516373229092878) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 9224119724561060380708) (lf 1826911) (lf 1826911)) (lf 3326245)) (node (node (lf 3959676955) (lf 7379517376979811090472) (lf 3959676955) (lf 3959676955)) (node (lf 1515681) (lf 738665108095467528) (lf 1515681) (lf 1515681)) (node (lf 16846266603) (lf 1098987168515031110) (lf 16846266603) (lf 16846266603)) (lf 3211625)) (node (node (lf 161631296618535) (lf 7822230230848925761582) (lf 161631296618535) (lf 161631296618535)) (node (lf 100344827939109294114897932) (lf 84669374873612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1135043461982617780) (lf 837759151492251678)) (node (node (lf 3288702993) (lf 8043699252721969889338) (lf 3288702993) (lf 3288702993)) (node (lf 16577667287) (lf 9002893891570336563214) (lf 16577667287) (lf 16577667287)) (lf 139104664527069) (lf 1144031964036055126))) (node (node (node (lf 927837191354310794) (lf 8043699236229295472668) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094074925) (lf 1062938033081122842) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9224263839749136498724) (lf 778333) (lf 778333)) (lf 3391797)) (node (node (lf 981886983952621706) (lf 9371900844932887904296) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 125358554316997) (lf 6051225685288554807304) (lf 125358554316997) (lf 125358554316997)) (lf 139104396091565) (lf 3211639)) (node (node (lf 97318121824421) (lf 9298077843139431333934) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 134148203626508) (lf 14966972615) (lf 14966972615)) (lf 136905775440087) (lf 918828892922937388)) (node (node (lf 3959857203) (lf 8855365006862502707272) (lf 3959857203) (lf 3959857203)) (node (lf 8120901705) (lf 7305649328194964455450) (lf 8120901705) (lf 8120901705)) (lf 1056895) (lf 7600815242275805528080))) (node (node (node (lf 417819) (lf 8043591150937750011934) (lf 417819) (lf 417819)) (node (lf 4228341807) (lf 1125990077601628196) (lf 4228341807) (lf 4228341807)) (node (lf 2105561) (lf 1107976775717945382) (lf 2105561) (lf 2105561)) (lf 3260741)) (node (node (lf 12819095707) (lf 9150395803058917769260) (lf 12819095707) (lf 12819095707)) (node (lf 57729259987013) (lf 747672308289945608) (lf 57729259987013) (lf 57729259987013)) (lf 201218144714798) (lf 3506557)) (node (node (lf 19998916654) (lf 7822239241346715402292) (lf 19998916654) (lf 19998916654)) (node (lf 14027432081) (lf 693632414920163342) (lf 14027432081) (lf 14027432081)) (lf 136905775554777) (lf 1116988376039227438)) (node (node (lf 16443154597) (lf 9372081009808703979598) (lf 16443154597) (lf 16443154597)) (node (lf 16846135515) (lf 1062934181702942746) (lf 16846135515) (lf 16846135515)) (lf 3547567) (lf 7527055287578597376016))))) (node (node (node (node (node (lf 22541666230281) (lf 6715425569931664982032) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512784544570728486) (lf 9372026973210245202010) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 1827035) (lf 882790196339834906) (lf 1827035) (lf 1827035)) (lf 3326221)) (node (node (lf 12080873624) (lf 9371783745845017919518) (lf 12080873624) (lf 12080873624)) (node (lf 4228243487) (lf 1157554857747251238) (lf 4228243487) (lf 4228243487)) (node (lf 2900082) (lf 1062957271447273522) (lf 2900082) (lf 2900082)) (lf 3227975)) (node (node (lf 8191210140627843104910) (lf 9371765739143089799212) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 9002758780282980319240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279994892218925104) (lf 734170311808974864)) (node (node (lf 33538124849165) (lf 7822320306140008218676) (lf 33538124849165) (lf 33538124849165)) (node (lf 14631485652) (lf 6125057700878335901710) (lf 14631485652) (lf 14631485652)) (lf 1153058410315055288) (lf 1144013272338382900))) (node (node (node (lf 1269899) (lf 9372026932528314974224) (lf 1269899) (lf 1269899)) (node (lf 8120639513) (lf 107760797122572) (lf 8120639513) (lf 8120639513)) (node (lf 6241755165) (lf 9224434971037418749978) (lf 6241755165) (lf 6241755165)) (lf 3440925)) (node (node (lf 10330573028833030774792) (lf 7379472340983537303592) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 141303082745960) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16577781927) (lf 1126034055449444402) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 160532187676709) (lf 8043708252224643252268) (lf 160532187676709) (lf 160532187676709)) (node (lf 14698537099) (lf 747675606019325964) (lf 14698537099) (lf 14698537099)) (lf 13724918087124272185396) (lf 756694358065217564)) (node (node (lf 97318524477583) (lf 9371900852629469298742) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007253) (lf 9224119712466432475150) (lf 2007253) (lf 2007253)) (lf 1144052860663447738) (lf 1080973872671359048))) (node (node (node (lf 87420906365067) (lf 9297933718055750565916) (lf 87420906365067) (lf 87420906365067)) (node (lf 67623924949019) (lf 1157559254183215118) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523603999) (lf 1098968476816916516) (lf 8523603999) (lf 8523603999)) (lf 3424553)) (node (node (lf 102815008792731) (lf 7527172394363048755240) (lf 102815008792731) (lf 102815008792731)) (node (lf 9445588753034933305504) (lf 74773770108936) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 1099008059235991656) (lf 68727060930605) (lf 68727060930605)) (lf 3342701)) (node (node (lf 1035923583082487970) (lf 9371765740242601426990) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 15906611405) (lf 891802890870751244) (lf 15906611405) (lf 15906611405)) (lf 69827109511255) (lf 837761900606865448)) (node (node (lf 11879702701) (lf 9150566947541339553850) (lf 11879702701) (lf 11879702701)) (node (lf 1761479) (lf 9002902898769591320590) (lf 1761479) (lf 1761479)) (lf 2089087) (lf 1144050655733727352))) (node (node (node (lf 26939175854089) (lf 9371927859933582409756) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107741) (lf 747687700647411745) (lf 8389107741) (lf 8389107741)) (node (lf 106390194915959185433296928) (lf 9224434976534976888868) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506491)) (node (node (lf 85837127663781805736280076) (lf 7527055302971760164908) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 179226167328839) (lf 693629116385280008) (lf 179226167328839) (lf 179226167328839)) (lf 9298240007368016167084) (lf 3424633)) (node (node (lf 101716168319113) (lf 9298086850338686091310) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448841) (lf 1062958370958917644) (lf 5436448841) (lf 5436448841)) (lf 1144050661371723990) (lf 1080958479508570156)) (node (node (lf 11289920815357227335731) (lf 9372062992111659581512) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16711885015) (lf 9224110711864247484442) (lf 16711885015) (lf 16711885015)) (lf 2105597) (lf 6862963493724590800912)))) (node (node (node (node (lf 1188989886728896521) (lf 9371756716550672252944) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16577454263) (lf 9372081032898448162936) (lf 16577454263) (lf 16577454263)) (node (lf 2056411) (lf 9224254827052323602458) (lf 2056411) (lf 2056411)) (lf 3375377)) (node (node (lf 12282224793) (lf 8043708244528061857822) (lf 12282224793) (lf 12282224793)) (node (lf 12819325103) (lf 17247830066) (lf 12819325103) (lf 12819325103)) (node (lf 1925351) (lf 108858631045170) (lf 1925351) (lf 1925351)) (lf 3539273)) (node (node (lf 270361) (lf 9297996777246626889772) (lf 270361) (lf 270361)) (node (lf 972891882211819716) (lf 1062924286098292744) (lf 972891882211819716) (lf 972891882211819716)) (lf 7986913395) (lf 774708755769425936)) (node (node (lf 130304812884133) (lf 7822338320538517733428) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 738668411193950222) (lf 1744981) (lf 1744981)) (lf 69827377979451) (lf 900822190994817082))) (node (node (node (lf 42334217805837) (lf 9371765728147973521432) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 141303082745868) (lf 16711622839) (lf 16711622839)) (node (lf 16980353243) (lf 747687701452734500) (lf 16980353243) (lf 16980353243)) (lf 3408159)) (node (node (lf 1269787) (lf 6715398561528040243240) (lf 1269787) (lf 1269787)) (node (lf 1564833) (lf 1157559260491448428) (lf 1564833) (lf 1564833)) (node (lf 66528037642281) (lf 1107993268392362052) (lf 66528037642281) (lf 66528037642281)) (lf 3162467)) (node (node (lf 810742502202319010) (lf 9298113870836938735660) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 128656686547082) (lf 1062927584632881164) (lf 128656686547082) (lf 128656686547082)) (lf 139104933028021) (lf 900809546141335580)) (node (node (lf 96768768655502) (lf 9372080996614564446262) (lf 96768768655502) (lf 96768768655502)) (node (lf 16443416773) (lf 1062927584633176078) (lf 16443416773) (lf 16443416773)) (lf 68727732084845) (lf 1135019267223158860))) (node (node (node (lf 96217938911371) (lf 8855220867485170778140) (lf 96217938911371) (lf 96217938911371)) (node (lf 137451705696443) (lf 747686059164614682) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070879) (lf 9002893903664964468772) (lf 14967070879) (lf 14967070879)) (lf 3195179)) (node (node (lf 102815008776331) (lf 7600977385056530694184) (lf 102815008776331) (lf 102815008776331)) (node (lf 178126521434181) (lf 6124958618387998687240) (lf 178126521434181) (lf 178126521434181)) (lf 1639378441600868396) (lf 3285391)) (node (node (lf 22542605918217) (lf 8855274920576303972398) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 91262820859916) (lf 1695823) (lf 1695823)) (lf 69826975031351) (lf 1080956280485314600)) (node (node (lf 11879686313) (lf 9372026955618059157562) (lf 11879686313) (lf 11879686313)) (node (lf 5973401685) (lf 9224434964440348983310) (lf 5973401685) (lf 5973401685)) (lf 140204578889951) (lf 9371648630159615164432))) (node (node (node (lf 82209907429036952849055752) (lf 6420241643651337650206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091067) (lf 882795695575695396) (lf 16980091067) (lf 16980091067)) (node (lf 2105567) (lf 891803990382493734) (lf 2105567) (lf 2105567)) (lf 3473729)) (node (node (lf 1302559) (lf 8855220876281263800364) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 738665109035188232) (lf 127008023109831) (lf 127008023109831)) (lf 9298240007367613317292) (lf 3219847)) (node (node (lf 828755251310133384) (lf 9371927869829187059758) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7583965201) (lf 1099008059235991564) (lf 7583965201) (lf 7583965201)) (lf 1144050110474928310) (lf 837765199141748782)) (node (node (lf 93091568025198314593337380) (lf 9372026965513663807564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368537) (lf 747682207518474266) (lf 14564368537) (lf 14564368537)) (lf 3219847) (lf 8043555114444149587984)))) (node (node (node (node (lf 110512261243017) (lf 9371765723749927010320) (lf 110512261243017) (lf 110512261243017)) (node (lf 3825655849) (lf 725164211529007112) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 9076689881661633511450) (lf 1810525) (lf 1810525)) (lf 3490065)) (node (node (lf 12215107736) (lf 8043744273325080887326) (lf 12215107736) (lf 12215107736)) (node (lf 12819292319) (lf 141304022384690) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 1126008766681628722) (lf 16443613413) (lf 16443613413)) (lf 3424597)) (node (node (lf 1319065) (lf 7896107278036934131756) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 882780300735184904) (lf 972891882211819656) (lf 972891882211819656)) (lf 7986896947) (lf 918823943845543952)) (node (node (lf 129754989985965) (lf 9372026952319524274228) (lf 129754989985965) (lf 129754989985965)) (node (lf 14564368581) (lf 9224110705267177717774) (lf 14564368581) (lf 14564368581)) (lf 69827243499579) (lf 963872585778118714))) (node (node (node (lf 1171471) (lf 9372080980121890029592) (lf 1171471) (lf 1171471)) (node (lf 12416524441) (lf 725164211931660302) (lf 12416524441) (lf 12416524441)) (node (lf 14832803997) (lf 8707610890496253411364) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 3959660571) (lf 7379508369780556333096) (lf 3959660571) (lf 3959660571)) (node (lf 1548449) (lf 1157562559563251828) (lf 1548449) (lf 1548449)) (node (lf 1621361844068098088) (lf 9076897070334237114436) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3309923)) (node (node (lf 1026919682631049378) (lf 9298276000423524368428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535388872717) (lf 84665750994956) (lf 44535388872717) (lf 44535388872717)) (lf 139104664330421) (lf 1134996726765027356)) (node (node (lf 1450033) (lf 9150485882748046737466) (lf 1450033) (lf 1450033)) (node (lf 16577667287) (lf 7305793436785970806798) (lf 16577667287) (lf 16577667287)) (lf 114852675792886373586534460) (lf 963886879429279828))) (node (node (node (lf 927828394321764490) (lf 8043618171436002656284) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1548349) (lf 882794047985975322) (lf 1548349) (lf 1548349)) (node (lf 17114587343) (lf 8707755005684329529380) (lf 17114587343) (lf 17114587343)) (lf 3391789)) (node (node (lf 981871590655615114) (lf 7822347321140702724136) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 116561924391109) (lf 639585920856735752) (lf 116561924391109) (lf 116561924391109)) (lf 132507057873069) (lf 3539313)) (node (node (lf 89462576903014139050622984) (lf 8855337970971087274030) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14027448519) (lf 108856349179916) (lf 14027448519) (lf 14027448519)) (lf 140204444672231) (lf 783720904101576748)) (node (node (lf 16174686377) (lf 8855355999663247949896) (lf 16174686377) (lf 16174686377)) (node (lf 5973385289) (lf 6125057707475405668378) (lf 5973385289) (lf 5973385289)) (lf 1153061709118423230) (lf 6420223621556246741008))) (node (node (node (lf 936845490254913678) (lf 8855220868584682405918) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12684992669) (lf 1157554857613033508) (lf 12684992669) (lf 12684992669)) (node (lf 2105565) (lf 1107976775717503014) (lf 2105565) (lf 2105565)) (lf 3178821)) (node (node (lf 86441664369572614550798350) (lf 7527082324569524437036) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 126458200178887) (lf 8707601867903835865096) (lf 126458200178887) (lf 126458200178887)) (lf 8523472943) (lf 3391869)) (node (node (lf 163831125229612) (lf 9372080992216517935150) (lf 163831125229612) (lf 163831125229612)) (node (lf 14027448465) (lf 693632411296284686) (lf 14027448465) (lf 14027448465)) (lf 66528306077753) (lf 954858789453594670)) (node (node (lf 12685058213) (lf 9298239990318203011150) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 882790193923768346) (lf 1794139) (lf 1794139)) (lf 3449251) (lf 6715398548333900709904)))) (node (node (node (node (lf 109962438312073) (lf 7896107262643771342864) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825639449) (lf 1157560353292206088) (lf 3825639449) (lf 3825639449)) (node (lf 6241869853) (lf 1107970178648178714) (lf 6241869853) (lf 6241869853)) (lf 3473689)) (node (node (lf 14362787998) (lf 9371927861033094037534) (lf 14362787998) (lf 14362787998)) (node (lf 17114325151) (lf 1157562556342026308) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 137447141605426) (lf 16443547813) (lf 16443547813)) (lf 3391835)) (node (node (lf 1351717) (lf 8043699245025388494892) (lf 1351717) (lf 1351717)) (node (lf 13893214347) (lf 1107960283043528712) (lf 13893214347) (lf 13893214347)) (lf 68727597867093) (lf 756694357796782104)) (node (node (lf 3154436111) (lf 7527172402059630149686) (lf 3154436111) (lf 3154436111)) (node (lf 16443482325) (lf 747675610448707598) (lf 16443482325) (lf 16443482325)) (lf 140204713140459) (lf 1135009371618508858))) (node (node (node (lf 43433863667727) (lf 8855148809891132719132) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124059) (lf 1157532865903755278) (lf 4094124059) (lf 4094124059)) (node (lf 6376087639) (lf 882795691481907236) (lf 6376087639) (lf 6376087639)) (lf 3162407)) (node (node (lf 6107160603) (lf 7527091329569755938856) (lf 6107160603) (lf 6107160603)) (node (lf 2105529) (lf 747672307484426248) (lf 2105529) (lf 2105529)) (node (lf 1941739) (lf 1107994367903989830) (lf 1941739) (lf 1941739)) (lf 3309929)) (node (node (lf 161631833489447) (lf 9371756733043346669614) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027432133) (lf 1062934181702746124) (lf 14027432133) (lf 14027432133)) (lf 1117027413064843444) (lf 918823944785068062)) (node (node (lf 7583703085) (lf 8855364999165921312826) (lf 7583703085) (lf 7583703085)) (node (lf 14967038151) (lf 9076680867865308987406) (lf 14967038151) (lf 14967038151)) (lf 9445872513900345131228) (lf 1135026963804553306))) (node (node (node (lf 1187857) (lf 9371864809538799108124) (lf 1187857) (lf 1187857)) (node (lf 4094074909) (lf 1157554856941944858) (lf 4094074909) (lf 4094074909)) (node (lf 778329) (lf 1062939679261524004) (lf 778329) (lf 778329)) (lf 3424565)) (node (node (lf 1286173) (lf 9372026945722454507560) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 6125012661583527231496) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 3252619)) (node (node (lf 101716168335525) (lf 9371864819434403758126) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893165199) (lf 135247849472012) (lf 13893165199) (lf 13893165199)) (lf 136905775440055) (lf 927836092177694764)) (node (node (lf 7717953587) (lf 9371873840927309676616) (lf 7717953587) (lf 7717953587)) (node (lf 5973286937) (lf 738675008263716890) (lf 5973286937) (lf 5973286937)) (lf 1056893) (lf 7822176171160722800656))) (node (node (node (lf 12147990681) (lf 8043600158137004769310) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 1157562554194542628) (lf 4228341791) (lf 4228341791)) (node (lf 1777825) (lf 9224471006431507546150) (lf 1777825) (lf 1777825)) (lf 3293509)) (node (node (lf 14966579355) (lf 9297969755648862617644) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 7231871349203642138632) (lf 40136939708425) (lf 40136939708425)) (lf 201219084238894) (lf 3539325)) (node (node (lf 1417261) (lf 7896026217641687826484) (lf 1417261) (lf 1417261)) (node (lf 16174948553) (lf 8707556835206096961550) (lf 16174948553) (lf 16174948553)) (lf 136905641107641) (lf 1135002774548742190)) (node (node (lf 1098981675520925860) (lf 9372026969911710318676) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832853147) (lf 1098962979258777626) (lf 14832853147) (lf 14832853147)) (lf 3211529) (lf 7600842263873569800208))))))
set_option maxRecDepth 524288 in
private def p21301 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x287242ac5e50bd626ac2f489ad135212bc4618015102e21544d28a7f8bca17ac4d585e7135e131417682c3057228bc0168197120d21562f285eb135617a44d689a9095e230c00a881705da1e342408477058a0ae41a682d305aa35f453f8907005221540768d81804e000a6bec5e70bca26bc2f489ad134e147c17685eb13560b0c15c8a2f1462131c2a18d7f120d2a6603786130bee187405249a985da17942f589ab0bce26bc24084771afa13144d28d81153226a41a64d818bca17ac4d585e7135e131c48382ed0bd226b416182b9044a088446189811aff04a40cd4a99943217942f489ad134e0f642f389af0a3e176c2bd86eb0bf219242f589ab1afa13144d284c7120e0bb4240847705860ae454c834d03360b5408f8aa902b6150c09488c29afb0bb45534d7b85ca35e61678d6d99fa1a0a54cc1c3038a230c00a881693530bb42f285eb1356179c4d782d3062f26942628aa685db17942f489ad0bce26bc15f82b9062e0bb424d84971ada2aa24a3c1c506de141a373c6f90ded118e66e817a85db17942f489ad128e230c11285e7062e26bc2ed8d79134e2a6437382ed0af614844c084631432119440b8007010620ba232c481058a0b0c03d44638bca17ac4d581c30bd226b411283170986176c002815b0c8e19242fb85f90da6187c283846506d60dbc05389a1102e004c41742ed8bb6179c2f289af0bd226b418b8947118608946bc8a99134e17ac4d581c3097e1394261878d090211f423183d307ba141c4d489a10da60b4c2fb84950c8e0bb40ad800506211b9e2f285eb1356070c2f489ad044a0c5c26185db09020b1416186e70dd617dc2fc86d30c92141c0ad836f000a01ec40b4d798a3e0f64211857b0726350c3724a998bd6179c25f84e5066a139c0bf83170bca17a44d689af134e0e9c1d28aa9153214846bbc2d10d0218f4093494799ee251a6bacd23027d35a631d899d8d4619fa4a3c5e50bd6179c25f84e7057e251c2f285e9135a179c18b89af0a422aa24a3cd3d13010c5e25f85e50bd226b42f589ab0f1a179c240847d095e12b446189a1062e125c27384e50a7235d4169830e862f17942f589ab0bd226b425689a1095e230c25f878d090211f416182bf128e26740b8831719e712a424a499d8bca17a44d685e7135e17ac4d584af11860afc25f894709ce34f44c085211ad205846798d191ade26726b4c5e50bd226b42f389af130214846b449478bca17ac4d585e9135a12b44d084af1186179c4d7848108fa11dc16282bf0572126424d8319061e07fc00b89810a42021c4a380ec94ff17942f489ad0bd626ac25689a1095e230c00b8a7f011535d62f485e705860afc24a853b095204a40b54d73875e14e26b8c0bb0b2629926b7cab7048a2a4a33bc4870cee1bb43574d6d8a4207fc4c04a77945e060453b4d699462179416182b91ad229e24a3c5e50f1a0b0c1588003128e008c2548d6b8362052a6b4c1910302241a679c5e50f1a33cc00189479512179416182b10046291c0d5819f128d2a1e0d08a869acf008c06e4d65849e037268cc5e71a0b17942d284131a0919163228d1905c9358e01180029ac3179422b84849abf10c406580ec9a8f0a440678106887f107c21f8d4701d1357623783649ab70ac423781069a8b119c6a283949aab04542188d549ab319740f84d57822a09b414682c69aab112c2424d5386e6112c6a8848506360fac16e4a25944a28a4163450d8bd614326a8c42b085a0b726a7c66b054d336e2438cdb02f1353628184fc9a9704a40b94d49823604740b445fb8c52092c2fd86668d5b17f43564d4788ce189437c86a4915f230c14488ae8caf1be432b4d458d4a350e37c86948d5317ec35484668e031c0c3804a6d94e229b41634d4187b20e5269fc4bd09d929fe0e782710252064253eca7d14fe0b1a313c0e903e2189c32fc6e90cbd34f6094827103fd34ee16983189a730a341264d37823607cc0af81348c83121c320813c9a6b0114343860b8dbe182a332c7030cc934ce37c86249a63177c2f184ce9a5f0e941c54d2d8dbe1bc234dc7030d3534ae32686c18dda1b02694c64d0bda1b042694d2783fa04da4fbc5eb0bce17944fe84f313ed25762f388f112b9344e28884868d13344c17146518d461a222f8c5f10ca134960cf817c9a47340c31f4d21815202222f9c5f30ca9347e32a82cd0be61a0268ec5f30c89346e32282e71a3317cc34546098dde182268bc3c7013d34560a682e3027a344e34486a30c8518f62f9863c9a1317ac2f38d089a23049c687cd030c9934360d081789a17121c320c6410dde1ac2684c34509c9341e0d281409a0b13042f385e519e6169a67ac5e90bca33d247dc1ed11ee23ec26288fe9a071bb43194cf78bd2179c1d385388cb31b3c32c48f18bd6179c67b88f099df1acc6774d018342335a67fc3c705ed33f6376867699f717a42f283c50acd33e60a6813c99ef17ac2f384c9099625ca67ac3c90acd23c647884c511dd33ce15882b9049917be32785ef0c8204f2678c183024d33be287848699db1ac4675c6ef0d091946328817a99d3121c66d817c99cf1b7c3284cd799ae05f2672c5f119c71acc2434ce1878e0e3266fccd119bb121c66dc65119b31b7c3594cd7828233563278cd38dde1902668c1a102f9333e16182bf028605aa666c2e9061d) (ReplayFast.packedGroup 6 0x2834214810d0bb6018c151821b0336023c05488a3088a119c07c806900ca2852031c6e50bca17ac03189970bd2282c0338a0107a604ac352866b0c5e179c5068267085204342ed82b905620a9c38180a90af2152c0cd808f1146111413f8467139e0934057857b01ea01a450a412b8bd617940e081bd11be24d4054861480cf17942f58063132e19ac2f38a0d04ce04342f48a0b0bb6120416282c30122024c451819b04360a0c15380a900f6209c0e081bd11be185449a40638cd618bc30d85e70bca17ac5068267021a17a450585db09020b14161822113de20d4095845f07a6280404880931146066c14182a701f200dc03b882700ce17ac2f282a500c603e404888a280cf17942f585e9141604ac1ee89e507a6280422f861b13de20d4110866b0c5e179c5068267021a176c04880931146066c14182a701f2070403388df002e28522bdc6a50c5e179c2f285eb141a10a408685e91416176c24082c50586152c0cd808f1146111423380f5006e019403b8826825717942f485eb141608842f38a0d0a42176c372857b0c3627bc41a812b0bca17ac3e28481058a0b0c054807b104e00ac04289399272000a095c5e50bd217ac50582210bce2834290826708520b0c15f812b0152047c50a817302aa237a4f7c221021a0f8405149ed8166273a324c61f0daa19224d7c5e90bce35ca336c2a7014a19b44d6c6e90c3926ae33682a69353043c54c47038bce17942f58a0d0bd2282c28f852113fe020c4cb46618e06198249cc5eb0bca120423b82c505860ae41908025004e0c7c503807701da356c4fc882710d2228c01d80b514711886355862091870684542485f804a000a37dc11b00051abe10885688d2f099c074461585860afc6a545f98bf21852316c7030c591a3e06880028bdb18cc2f685fd8d5e121a29ec49905b90b5604285e90bce17942ed848108fa146c2fe83a70a7a07f467b84970d1e2a6c553885f15420c3c17e89e113ce27a421083d90d2e0b5448c469784ca16dc2fbc6fb0bee1a5c1c9485f874e0f1c1c4468f99ee125c1d385e70bd21a3a36ec6ef0db92156162814b012e013c42a4051858a0bdc04c805110ab03146ad468f8a7a07f4347808490670584375482f81520272347c2d50c3317ac2f385e50c321a3c50648259ad20b3a375c11b093e04d2369c5e70bca17a450785eb141a120423e831913d212b40048a188d1f132449c46198bd6179430c46278bd617a42f28a0b106a237c4f284b3001a286230cc4c5099624d22fec3af10a9150e108856a8a0f0b44232cd6902490bb62fe8618810b021417682d5010a0bb42f285e713e617ac4f78925098e29da130cced090d04ae0868626810b047c2f485e513e217ac4f78465095a12bc4ed88d509d6209404281110a0e04a409589930bd217944f882210bce27cc13085eb13de12bc46a84ad13b60bb40f8865d0bea186c2a18005002e20cc1f080a68a87120423e831905ba0ebc2818aae8a0f02142f285eb13de0bb43d885e713e624942638aaf09df127c69340858bca17a44f885eb13de119425689db095e2354275882505da179c4f985210a3e264c4f68129124a06fc042885e89d7120416282c3002a01ea232c2b905da0b0c2f285eb13de179c4f98aa7098e065c49242ed8bce17ac176849b062f12fc27242ed8bce17ac176830789de122c27542ed85860ae40c842d585860ae40c941bf898e00a4517419b8bca17ac4d582d513420dac2f489ad095a179c4d7819b120e131c2ed81bf0a0e1b4c2fb861d135220bc113810f07ba028a0cdc5e50bd626ac2f489ad05aa268425682ed0bce26bc18b84650bca17a44d685e7135e150c2908981135220bc11385eb13560b544d084ad07ba0dac176848108ee0b0c15c834d03360b2408f8129060e230c34781c302b6192e2fe864a8a8717942f489ad135220bc1138a1b0bd626ac16a89a1095a0f741b582ed0bce26bc2ed848108ee2abc2bd84c50dd626942fc868d08ca150c18344658bca26a441782d5134200140048465102d26a64d485e50bd626ac2f489ad05aa268425683dd05da179c4d785db05860ae46be8a7f0106260413082210af61b940cd85f5023e356253fc9a90bca17a44d685e714fe26ba6beca1b135217942f589ab0bd226b417685e7135e241c2638aaf14ff14840418980943717942f589ab0bd226b416a89a1095a0bb42f389af090211dc55384c5134a0d341d789a98bca17ac4d585e9135a0b544d084ad0bce26bc4d3851f13520b6c24e8aa8935317944d3847709020bb42f285e7135e17ac4d582d5134226a41a689a4935313141658a9a90ab127416e42d58bca0b544d28855000a120416282c300f629fc40b42d585da120423b8a1b0bca17ac4d585e9135a0b5446184af044a0bb42f389af0bb6120423b89a70a3e0f64211857b0dca17d434a83950a870b241a642d590aa001417685e90bce120423e82c3057e26a46be8aaf063205cc16982d503fa150a6bec2ed0bca17a44d685e7135e120423b851f134e286e169834c93530bb42408477069a179c2f289af05a6269c2f489ad0a3e0b542f589ab10aa0014263890705860afc0b981290a86140c554485585da17942f489ad0bd626ac2f389af090211f416182bf135212bc461885514360c640b984c7098a128448389a502520b4c4c085430a42)) (q (ReplayFast.packedGroup 6 0xcf61bc842d09090c161c08076838714dc21a85c08367099c2da415b89320b6207ac3e508a20dcc24240e985960d9c19e40d1822200ac21380e8819f0434131802901d101e61d3838a80a3191409f4015802a179c2f287c910bd005e2528cfa802b01e42f385e50bd2283c01080cf095e238400a82c3057e05cc2fa85e50bce005c0b584a901ea1f2415c82b1000635ac667853b03fe0ba40288086819f005407a8aa914ea179c2f282bf057207fc54781ed133101e62fa82df0bce17942f48a0f004227a41b584ad07ba01e4182868d0daa187c50980cf106e089c05340cf8bca179c01085e9141e27a425680790152286203cc5e70bca27a400a82c509020b0c15f800500f220a4005817311c100562f385e50bd2283c01082c509020b0c00a80791052056c06789e9095a0342067c0cf0bce17940ad848105860b1400a8079105217a45078021057e05c447084af01a3290c0308a2c819f06cc2f385e50f92000c0ad802109020b0c162801500f220a41b781110bea03d42f48a0f0bb611bc158854305d2280c1e98575020e0314067808f01a221ac4e9856b141209640e18061087d15d62f385e502b6120416182c5002a01e441480f50bd2283c01088a5013e08440e18061007225dc0a188e1095e28b22a1c5f5095206cc2f285e709020b0c162801500f220a407a85e9141e27f417b80910796229401d81c3948e290c2b98a488367179c2f287c90006056c24082c3058a005403c88290bea20dc004800713d223840d984a90da6150c174853b028621540e1454389020b0c162807900a2070e044808705a6185409541b38bca179c24082c3058a005403c882902b6001c47082bf02e1056e00a85f501ea28742f385e50bd2283c01082c3057e2864257857311c2287c0b883cb0a85005608f85e70bca17a45078021000a185c0e181b3002a004c4708837095e08940ad810f07c2192405341b381ea179c2f285e9141e008416182b10c3212bc470816103662a242bc8a46836717942f386170bd2283c0108619095e238400b883702c220a4088857b0386001416182b10aee15d4053861d0dd2184c03681b3034625da0adc22502b5186630c81610152006230cca430bce179416182b10c31185e2f385e50bd2283c01082c3056227a42568a430c2e00740b08619950a15e60d285788c2f0b1424082c300ed17d616182b1090211bc1b281b10a7515ee2f385e500420b1424082c306de01dc41441c38042179c2f281c3038a238400a88288af306cc4bb453b8bce17944fe802109ea25da1d7c6ab0c2d0d360e2836f00d5029608780a485ab0ebc16d40f58bd2179c07a82d5069a12746b9434d890211dc1a684bf04410f6624e89ae81eb03d416182b9072b1bec0c843238852099c2db80e5062f1bf4185c6ab0c51086e10d886710b60304420421b8436221c05a89ca85470a8c1248243152d03d601280f4854b030453242a394ca091452a42218bd6179c15240f588ee0ae4162802701da17ac2f3848105860ac403b80f502560c7c19181b105460884152c49709cd0a8e23b82b9058a03b401085e70bca0a8c43584c710910a8e1628481058601dc01085e70bca0a8c263882912ee27f4014803d14410a8e01085e5125613d4479422185860ac40d88481058a01dc2f28a2f148a068c4028851005223ca095c5eb0bce021418386190255086e05d80b3113d03d615c82c3032e179c24b85e901ea14ea0e0c5e5038221420f8c24902f503d616182b901e907062f385e512ee25bc6b88952833702ec532412b8bca0b0c15c8a2f032e04a609487cf005e1fca094c02b005a212207ac1fd0321018e185801a80430ae423b82c50bca17ac010886901da1f146c040218bca17ac16182b90042018c0c8893480c7179c2f285eb141a10a408680630bea189434b87c509020b141618029104e217c03b40218bce17ac010849b062e17ac2f287c51271008601080630bea1a542f385e50bd6283421485e91416120423b80f5069a0b2416989ff0a3e350207ac5e50bd6179c50680630bea02143128429021a0b0c15c8697005e065c49a402180c617d437b86950bce17942f58a0d04ce10a42f48a0b0bb6120423b89e507ba00844ff851f0b6e130c034834d010a0b2c1ca406989420b6a010c069023e018c2fa865d0c4a179c2f285eb141a099c214810d0f8a17a45058481058a0b0c15c82b10d2e039405780f5132e008441380770006011c12689ed114500862f585e500be00a4010893481eb148411081f0804304a4041802080d3018c2fa86250bce17942f58a0d085204342f48a0b09020b14161807b104e01a44ff80f50a42265c34b8029126a04a409580830c4d04ae2f285eb09020b0c162807b104e179c5068429021a018c2fa86250d2e00ac042806913fe11f469d40f58bd6179403185f500d227fc37b86250bce283413384290bb616dc26185e50bd6120416182c500f6209c2f38a0d0852043423b8697005602141d2834c80d317942f5848105860b1403d88270dee1a5431285e7141a099c214810d0bd2282c2ed84770a3e0f642db84c30d2e0e5401582c9069a0212033c2670852019608680e880c717942f5810d0bd2282c30d8063106a0f8411380a280c717942f58481058a0b0c0318827015201ea031c5e50bd217ac505806714020f4c352862f0bce) (q (ReplayFast.packedGroup 6 0x6140194933830a2d1a488c3f719c104ae09582f28da317cc368490f871e0e2a478c07d188123be2d585a504de1712476c2750b8923a61fb838a91c701f464746378be218da470c3b105c9104e209838a91bf0e841c548a58d8217f2451c5a90b8a0aa42ec4893873a0e2a448c3a3071121d60c28b4490df1944172486b8a0612e2434c60d0ca5219e303868090b7072c0d6485586120bca428cce319ce3432427c14f024521360d18cda909733540bc426184c20b92424c0a9003d2106109822d013120de0a98640906b338c0cf8ce702f120ce17e82e49053067c0bc482786062b9237cc5730a4d07e6419816103f2051c0a48295058d1bbe01180fb00a91bb625081368dbf0fd404541f783ee04da36cc2ff05c91b5653586728d9f055409146c38402052a35ec14b029206740a681791a1e048a35ac67b0d6e134a351c5f3024605e40a6819d028d19d625082dc864704341914669804e1ad2053c3db014d03a621080e88367177c0d940e7821a039a072c10d01c917362ee85cc80df0444037406b822201aa051c10f014516ce2ef85b28b6f177c2db45b58bbe16d2315c6750c55196e334865a8c0f19a430346058d461812300c6a30c011a4e36a86928d3f1be434f46918df21a4235dc6cf0db11ade36f86c28c071b7c30146a78dde1af22ffc6ef0bfd1a9637686ba890f1adc24344678d4e119a338c6a508cd0a9e33882a68cdf19bc15340f7821603da036c11100d903e608580f8862b179418a41c38bce070a1e9c5e707a5074608c81d0860b0464182434d82220d32401c5e3128d1ffe08a8d5e8ff308c469e46e98ad627da03dc11900f501d608c807480e704640394077823201da076c11501d9142e2f5850a8a1317ac2844145823a05120a3c11d028d1ab625f8d088b8b179c2e245898bd216220a4c11d0291052e08e814a8bb317942ec45878bd2161a2c2c5e90b09160e2f485828b0317a42c04133823604ca09ac11b026904be08d812e8263046c0984137823604da083c113020d175e2f285d68bab17942ea45d38bca174a2e1c5e70b8517062f385c08b7f179c2df46478dd2191a339c2a708ce1ab433947cf854e19d433947c981f6015a366c151027d16560118594836b121c66c86cc835f06bc15681b48e070b8c67586348def17b409146f39ada0b92378cd7905c51b9607d8d668dc3018402146d3818233d2306c6a30c19185e30d86168d9715cc2aa46b982a604fa35ac41106651ace20785a48d631b3c37046ab829a190234bc2e70d2b33ac327468d830605ea342c5ed024d19fe2f585e7004228142c789c48cd70b9c27e865d8c8a1a1a32ac5110b5e121c2cd8d2d0d65034e37780d2887f17ac2f2843e8c931a240a046458dbe1b32319c6ed0c66048a2cec5150b921672314c67705a116762ce8ce50de1189e3598d128c4b27ec4b284f313e9187e32882e68c3b03ec04f461b8ad617ac2f289bf09e6270230cc6550b3a19a437946178bd617944a4895309e2253a30ac6b5090d17d6124851519d1176e2e484fe8b2b03ec02e45758dde1b2a29bcd1b028111de35c8486858b1ac424342a587620b9a0e0c5150a322a520dfc5970b2600520cdc5950b220052095c48905b1030606084910005034e34282e28183123c24485eb0bce1794162848108ee11bc16182b9056214dc01b81b10182169c2d280d31a8e0c9c190807701da13940cb81be8183009c1618537006e0ac40d8848f091217ac2f382c5090211dc23782b904a20a94273807701da066c1b2831f064e12a409580c103460a8c2ba419b88ee0ae416280ed006e0b0c2408077056209440d885eb0bce17d419081a3033607042a187ff109a25242ed8029146917d623b82b9058a03b401b82c3090201dc1588d5b036217ac2f381bf8256068c2a185f512c6259c3ff81bf109917d62788803007621da2a1c8ef09e223a2152c48f091217ac2f382c305720a9418f85f4854b185415c82b104a20b1429b80371ab60b0c0d885e708ee03b430b81c10336150c4b38961054a25220cdc1c10bd6066c278896a8c2f068c29b4615891e12242f585e705860ae419085f589ca065a2bac94f109625440df87f881830b1401b8d5b0aea067c47388ed10de238c47880c114bd15d62f38a8d0aea29422edc1750b1e259a2bdc1a302f115e60d1817c854b163c1524537804a14dc24784890bd6179c2f282c5090211dc16182b90562009c18f832700ee28840768a3909ca16940cb8a451496094409581850aeb09242ba858d121d14de012848f091217ac2f385e5058a120423b82c305720ac40d8802700ee2884076857909ce29140c2857b0bb61694190812b0a6e24822edca390bca0ae41588a4b04a20924471891109ee242a2bdc5eb0bca04a447884f709e624a22bcc02714720b146ad8477057203b424784890bd6179c2f282c3056205fc0cb84e5068a0cd41908a3f0b4a292c1288249043605ec2e4865314921a8c252867f148629042bbc2fd059915d6486858f1265066e0cd856b89ee13d4010419b8bd60704278894f109e165c0cd45438bd61794449889109e621d2069c48f0bce17942d380d30b4914ee2438ced05c514de278891b098e27aa21fc95513be13cc4ee43dd93b2244c26389d6814f043411180a683a3074403b4315889a1762189c31308f60c521e9c27b0b85) (ReplayFast.packedGroup 6 0x70600b86d30381005e00b86d3141e2ae215fc465059d005e55682c3057e0ae415883d914fa066c00b843f08fa0be416286a704a2120425c814d032e04ca240c19b0a062aca1ecc43f03362acc1ec8ab70bd6179c16182bf0572047c0c18193152e07fc47d447d84a20b6221fc19b15660cd451a818513b1005e5568a9f002e2a94243899d0ca2120423e82fd061e0b941d882cd059e0cd41c78387082224aa1ecc017090e26741ec843f136e2a7a00bcaad0c32005c55c857313922ada30cc19b1566140c67182c50c8a1a9c25a82f90c321ab41af8d4d0346292a42ec50309a120e642e888d016626f205dc83910e602ec4384085936202124e4c25119ed26ee0a9813c937309240be49b7859e179c2f48251071e14e23e4c24519d1008e01187c890cb272405988648bdb17b409241b58bb614540da46b38a2a27fc35949b58306118a452c8a509a525ce258812292cf00542f585e712e6259a4d9c6b709a126c601084c50029258e6858d069253053c0284887804e1044198466982fa21a402246178b1a221a128c48b1a320b0c15c82b1125219a412882a313e606c430b4957936613c44dd4929891a120449483c7000600946ae492b85460ae4158824f033617ac2f389b5137226c42628a5f00fa2a42494c48d071a0c9c00148e1874e0e22461c161003d1ace2e485508d5b03041a782f28c4b054409e461981820bca2b5c161026513ae34382e288df143c243439582a2048c691813c8443125c24a417799ba05da0cdc395143a12fc0cd82210d5a13ac2b5847d09020c3c21f8a970a2617f467e846f0ae62ae42438651154a03042f485e511c2159a237c2b90562093c2f489b70546009c208846f066115ae68c8aac872b066c28884bf072a06742f585e70ad6126c4b184e68ad7066c28884eb0d5a08841ca819d0bd6179c2b58307066a17f467e82cd1256255c0c08cda8ad7066c288839502fe067466d453b85fa14ea275c4eb0d5a29c40cd84bf072a067451481810ad6346454f456b8a22336a275c4bf018227ba25bc5730aa108861ca80c105860ac40d8835f19fd066e25b8221072a066c30c84eb069e067467186450bb615aa30cc19b069e1ab425b8221153a2a8c55482fd09d614ea0cdc39505860ac40d884b7044212fc3568a9d01820094197833503360bcc17c82cd133a121c28a856b802e2ad22a1c61902f913ae28c8a92833712dc11086ad153a0e540ce8aa315520bf4166867b133a339c243819b02f912de25b8221897e088406082c3057227bc0c844b7897e346455b446f866a0b321cac5e70bca0e5425f846f096e125c00b8ab509d6338c67386450a860d7c2b589fd12522ada2a1c4b708de125c06084bf13de29e416182b90322150c518456b869e0d7c4fe85da89d7179c2f285150d662ada25bc4eb072a12dc50144eb872a12fc27585e70bca14443598a0689d728141ca84b7018217f468184eb024605340a88017028e2a2a275ca05072a12dc0c08017146512de2878395018217f430a86a50d6215ac27585730c4a0d7c4fa814b028e08040a6855309e612da275c3950182068c4618a4309d6051a2b5c50f140a338c32284770be6030425f89ef05860ae42b58a1f032228b42a1c1810a85287e2f385e5069e176c4948aac8ad7143c5028ce30c8a11dc2f985730ad6176c50e8179030228d250ec5e7097e3412502c0c1072a12fc4f785e70bca0b0c15f82b90562281453d850f08ee338c2f9864514ea15cc2b5862506be28ec0d1817d0bb608f42d38a7c8d97143c3654a1b834a04f250cc74f0eaa13cc3a24a158f0213c43bd4a078a1e281a509c1a10279283e28b8a96941b0ae415880951ac925b62f3867f09e625b44a64a0b8dce19c2504c677059d25b6279896c940f005c55c4a05802e0e52501c017155518962b585eb0bd21794312497389e225ca500c55313ff1ac430a4555876215524b6c58f12d90f2e1e582f489d70304012835f00b213ac17949fd8346291a4fdc31f000527e655685c9155527de16286a7097527d60d181a11479150e2f585e50a8525c6671824912e125d60b081468c2701b411383e10c2626b4052497199ce05f22b5c56b0bd617a42f2897109e225d2494c17d047a169a21fcaa5153e0bf455643958d5a0e54237849b05720b0c0c8847d09020c3c2f585e5087e24ac4ab81810a8724a42a188f292af0b0c15f82b9056229d453682fd14e524ae16182bf05720ac45168a2b05fa2892494c56b0bd6179449484f3125511be25f80c10bd6179c16182b909ce064408d8494887f17ac2f2843f0ad6255c2788958872b11bc2408365072a27ce246885e8def060437b439588de12041b28025097e17ac2f382c305720e54273484b909604f2356c4990d5927c66b682e293df046c24d84948d23123400146118d2218424f6c4bf065d27ae117858693d303b4139808a93cb217c08349df84ee065a4eec29b020d276628188a509a112de2b984b693af0a544e9c22d042517c62f886868d57067c35549cf830a118a4e0c3a50ce926fe1d889af871e0e224cccba9132f01f45bc496f98da01f45f5496b96fa01f45d644ef823613ba4b2c17902fe33e409946ab8d5604cc4b1c17f19b525865bc82ff159525565d482ff15a1253e054808a9293080409f49478152006a49cc2ff15cd07d60fa86ea926b)))) (q (q (ReplayFast.packedGroup 6 0x164c14384c114c50a1e089811501b2298c2d685a8814f005c089811501b2028c15b82c1032e210c48f8909083e110412c80a70b160a0e1fc86a10c560392053c2b708f2170c53185931245028e089811501b2005c52e80a70145097e2eb80f181e2164c2c7889e81e3185c44040a3802e044c08a80d9056e120c23c82c10146170c531850d110622642c988a0814703c4089811501b2005c051828304be0a1a266c2a7063b0c2c072428794ba044c08c8483058214343ea85c709f21b2436084cd0056288a051c0170226045406c825f01460a0e26085aa8147120c160850d069e046408987d51142167c141887700b6028a141c5c714ba06741a784fb0d921b0426683350655097e2d684c10b5103c6089811509060b04078850d107d088e0ce805481e3044c08a80d9002e2974053c50314b5028e01e8a36802f028c06180168147005c0898115014602e441d40a3817e005e44d84830582029c08b889b1062005c4e383e1044e1b9c08a88570232206408482b7058207141b780f10146097c13180e1130624344d480071afe2312078c1171062046440c8113110203c414382830c2625344cd8005000e25b446240a3838a26b200bc6e71136045c4188115023220640898881002e11fc51580a30446086410f88c51336260c514855b138a086c1b78447063a045c418811510ae044c44081090a3614cc29789c310ca10941ed86e48dcf226c24182c10bc6029e28689c48147226c5178a2b1466045c418811510ae046440c81131102005c23f82bd02120a9c6a786210dce028c4628007014e270c51a85888147226c5178a2b1466005c0514a2f8226220408a828b0506086c2ad899a9457045444d88570226220415b847904be099c4c18a2f10c9028e08b8831022a215c089888108fe04241538d4f0c421b9c18e8a3513860f6c05143df8c420f7c5154a358a3614b443284290b6528ce08c8819038a28a44e2486d88fe044c111821f10da21f4299831c945b11fc15e81130e0a1bfc2e685450b0a146c2968a2c946311c415785590bb128be29785c48ab711c4157855b0bb128b62d9889c94570024052489b816e044c08a883d817a20f200bc58b08e20abc2eb801690c7218c059889a905b02cc214889c9057044c08a8117105a02cc4154a2989060b0428640178226045410d8479056e162c2e18885002e044c44081150162215a442c113022a165c2c78084802f044c08a858d002e2212512c967037d288628b851318d1287e0c0812284c30bf41304a1d821a044401844fd834613f2507c43101d928361a2833094170bd41b982f6940f09e40e38190940b12f42d54a0386620dc419949ff897a16e42d449fd8d4e18d24fcc3750a1527d60ca875c93e7116c2ea431988d611b418c82f093db1304477443f86e207e41c6843f0715276667186451a9927361af8056939316bc28888a4935b028c4d689aa937b099c2d949b7935a028a4a8c231045205220e8c3030ae60b3c4a884ba8333006400f838103a106560ca82b5033126c600f801907ca0e040df496d845607240a1817092cf0fac1f182f492bb063c0c6819a838709d40e14951933a1afa495c02506be0cba47dc4a7092921ce021860b09d521c614f845b020d216621785c28b4711342d185d48dd30a642ea4675894219d419882d907d6112c2158373037d095622482548dcb282c2d946d382ce04d2357c3030599003e030800e8d5b0dfc285467f84ea11f232ac1610c3518de64782ff1909186e0998271026918661f385888bd7115c2eb45e985fe0b32240c4810975179e225845107191796207838c84ab0f9412a45698232045c0b08018890b0cd416844818ca21afa23ec48f091213b4273837b0a1511961bf8508887f0f8c1ecc451037d0cf6207833086530f9c2c3432587920e2218ec2390b11039e21486e71a6616d412480e6858f114c14c85650ba90b0e1a289ec85730f941f9809c85630fd42c442a3881e0e2a0fcc42d08660e2a00ac01503f1095600a833c81eb005407a4253802a354a128c0151aa9070600a8d56837f0054242419b802a0b1a0bec2530552095200ac01509823462060c69505c502d619a834f065d0216432889c802f02d442c4015810a066c00a801705720ac4548824f048a186c0cd8015002e2a4412281c119d102160cd8015002e094406082b905622a441278245010a047424a832502fa068c522807d0dca297a0bec2510182047424a8329064a0d3c0be417782ee25420bec015033601f452f8017048a03042f485e502fa193c2ba85db1562159c506856882ef254c2c6894c810b066c12880c10bce179416182b1035a2a1c4a9876f12a2163424a832512d9008631b8126802b005c128819b018217ac2f382c305720ac415181bf002a125408d8193049e1d643cd84c70f3d005600b82a3037e070415c82b1002a16340108085098e0c74127861b02ed005600b82a3037e070416182b108ca00540d683d9063a25740bf8176802b005c15181bf018217a42f2843f0d5e005221fc5eb0bce0ae4158843e802b005428189f888cb005c00a82a3037e17ac2f382b9056213cc21fc24f13990f6637489668547005c1ec82b90562093c32a8245054610fc2818a8e887f005c208867e87b3094406085e90bca10fc2b38cf707b110fe1e489c907b3005c55a8d6f0b39) (q (ReplayFast.packedGroup 6 0x18ac34c435b86c60d6c0df469f9826125c60a43178a660b42033c5b3062e019a346c56d053217aa336c66d093a12646114675845e1622336cc0b092e30222fcc66d093617e2337c49f093a2f6a336cbdb09322f82317c18502f518864338034854b0d3c1524617983a125c60d4613968a12845aa45f9894230222f1cc450942321a2efcbe30942302a2e3c1810d79170e10886bc8b3f167c2fe430580320c1400f45b582b2192c36b45ab867215da2d1cd3505c5167e67e85768b371054199456585fe15922cbc5710975164e607824319191636121817a8acb27c42f4455b85fa2bd2160c155058113e62438ce30bfa267435b8d0309f20b32299c9b30cf513ee17f86f089f325cc26844e385f20b5a270c151029e2b5a26fc1ff04e60222068c67701a1107e17e841e89af09a40ff44838b5e166a23fc5fd1a0633c223cc48b0aca16ac2d2826f1a7111c6146819a88c30d741df831888bf12241da89670711052e05480ab012605240a581c902e50f661998a0307b11176108814888830a742eb443f885e16fa213c3c90ad9107e17f8ad6883b092466843f9885610cc19843e187da16021efc2030d950f6e1dc83d387360e221d1c3b907110d565ba807d17310cf617f8d7a865b2dcc03e8b888233103c08c8323887e0cca175c3ed07110ba621581be85ab01f45b942c1824a148c25d42bd83da2e62158c2fd14110a1e122821e84bf09140bd424182a20bf415f422380fa2dd210fc1831a221a32087c2ff029e0afa035c10f00d5086e33a832e8433143c37c41bd823627d20d9c5df064502162978084832f10a44de4177897e28320b7c49d05a905b60b782bb02d9050e01289cc8233130419e4109830a05e207bc4a905ed03c614f89f281cf08ec15840e38526168a06cc4a105b1034e21c83d281a30c0c16740c3823a33ca05fc353034a14da05dc4a70422052a042c275046a018e2e084730b11005e03180170186005c03180b900c6005c0898115017e20ea035c3e1044e19b200bc115002e215c03181131079005e0318197010a005c120806a814b050c0d640178232044c031819701661f4c00b85e30bbe05dc44e84db111a00ac50840858232044c031819701661f4c00b8471022a0abc0de81c5017605dc26b84dd010a16a42eb40858232044c031819701661f4c0e28177002e04540de80bb09be223426e882d010a096426180f103661bf418580d080d7044c0318197016609644158109022a0adc23c806b08be11841ea83db07c2225c44a80d3146221b410d87cf145a162c442852d0b8101ae0898063032e02cc4158017098604540358219044e087c43f80d310fa156c10d80a5010a20b444281b30dea1c040718443112e158406c40e38b9a151406c40a5802e0adc23c852f140a1702035c1190226018c0cb80b30fa60964415847f02120454241866f1a9e0a9c349862107be2224073806b01c619cc21384251072029444a80051a75038e03181970166044c444845d006e044c031819701661d0408c87d3002e130c238811509060abc1aa888f06ca12fc17482eb112e110c10d85d70b5203dc446802b067501ae084819704b2353c07387cf0dfe19bc2fc81190226018c05987d3002e130c2388115055e038c035845d005200ac05d883909c602142da858b04bd039e08c811300c6065c05987d304b2005c261811506d20dbc41c817709b6137c04280bb0052039a071c66f0ce617e4071806a832f018c08980b1110105de089811510c202cc44c40d988fe0af42c340d380c6034c4e3408580c6044c08a808481a7044c08a886280c7044c08a80d91446018c0bb8113022a036400b80d313fe298425e85ab032e129c4f78a53149a07b40f0c1810d09065e23882af0bb103de25e84e10929018e089811501b2293c0bb801701a612f408c82c1055e045c52d819714ae12645068345004a0cac16c8a3703560d3c17c819f01ee018c00c8d1514b103de52d8a4f057a04641608a1702e2054c07b87d6832f243c5048119022e0be4181801b142d05de089811501b2005c06989ff14c2144c529414199a607840a0412987920e32069c0d30226045406c8a6308e20adc23c82af0bae01e42e08129032e05dc2cb822285070f141c6422382ee164c4bb41978346088c51b41298226045406c84830582294c1228177139613cc28589c481a701e4089811501b2298c089811501b2294c1228a610a22067467440a78a9214da051c3a30715005e089811501b2005c05382c1056e065c52e8a23030a04643f387ef01a6162c3e58259083e028c220828281a7046415b84790b86298c2c987f0814f005c089811501b2028c52e8119022e029c094802501ee288c51b8a17030a0ce401c803b0036295c0bc82f900c6193c0698a5882530cd415b8479055e0cc419684c10b86298c2f58a5d0232045415b82c11446065c0158185025221142c6884681ef00945118061146d029e089811501b2005c52e80a7030a288a053c2b70582065c0538113022a036400b80a3050e03dc3ac83f9146e00ec4fd890a87f31d6442f4287850e00943b28002850f1d9451b803b13f6249a07bc0a3088209fc089811501b2005c52e8287146e03dc317869f07f2088c69481788447009408c811304450fe620e859307f10a1e00b8113022a03640518a5d007205e432686c109a6) (ReplayFast.packedGroup 6 0x162c20281970dfa0c2c024818500c901260d580b30e7e21c438e89df0e2e01240ba87728e3b090c5ad45b7885e033c4e3843b07fa105c009851b04ca132c2db86fd0616271c21780cf139a124c24684ed0876050c38e8725080609240d5434b84ca124c2d3834b099616dc37e830b0e3a1cac39c87a1005e11a2395c2650b1e1c96396802f00c91c7612b8b71005e1cb21a5c7910f62163c12b81850e65095e08d84690302319a0a1c42f019e271c21d814307fe05f20a1c42f138e033c1fe843a819f271c0674013938e004c067c4310715004e08d842f138e124c044823303fe09a400983fd0b51004e0a188e90236271c044823303fe09a412b82b5085e273420b848d0026354416e834b0f7e1d943cc87250e3a00a4067846906161ccc37e872e802707e4009472588ea1c92009c11b138e022411981ff04d210bc009872b0ec2061439ac7350e651d863cf84cb0f211cd608d8183048a2d12397c5af0e5d1cce08d818316991cbe2d9824516b91cae0098493091a273421784ed0236271c044823303fe0ad423a875d0ed2131428687668027124c24689cd085e13b40a1811b138e022411981ff04d20ad423a872b0eba1d843ac846900561c3c03d80130eb60b2c65a8245190d1cae249848d139a10bc27689c70286046c044823303fe09a415a84730e561e440178b6f13ea0c942c2472b88ea11a4014802f0e2e1c96054807a88d32dc41228b5a828723a408d89c7011208cc0ff8269056a0aa421789cd091a124c39487350e5a10b46a884ed138a0ff40a183ff0355050e05781428357046c4f98be0828702240d5873302861cba0d5ccb5048e321a0a1c731092611a4054872508ea11cc08e807b06221c240a1802d03562cbc01c872a88d311d42398469020e02a4495831091d3271c47449f58f3e1e7428f8794885f10bc46f47338e660b2c39849f38302060c59f49f183421dba4efc02900561d724e5c48d0926046c4e58194939b09c408d81950322074c15d81ff0b7a124c24681f909c9272e27281d30321271e21588de938b1cdc265873093872c0c58f8203161926f60e2806c93670e9400b468f823a08441e4809f0d1e0e3207bc4a901ee282c4d8c44b037d26b6054808704ee10da4d5c0fb013126a60c081269337035c136824e8a8714542e482490342150a4c1c0a90131058e0b181650335259658e8af503da2c324aec45900960ddc08382ad00ed225e0cf8668802f005c1c447a39a3604f2263c7a30929005e00b84c68753005c1d44435802e10d2441c01711050f6600b83d88647005c19147ad802e1eb2238c01708e120c600b8896802b005c00a435b802e0d6a08cc017023114c600b895c88bf005c4d84255802e095210dc017043503d600b80f484a7005c1294309802e35820dfc017037d066e00b819a85d3005c24482f70896282c1c4845f05d108e62448211029215b411c853107da1622095c309067e04aa280c5dd050a26aa0bcc64519ce0d4c0d184fd02f21404418488b878610241c64847894204ca2f8c497108d16460bf85f0856f194c362817b09a6164424340b185f20afa018c0b1006100860c08020855f00e401e888a822f259469241158302044e66e81f0802f045c15b82af002e09340898115004e035a4bbc34502b525d61a982e2907f145441f4973834606d24b6c51704c120a6414896599aa341a4a6c4bd13dd24a62878850872b067c1ca41178226045408b8099070a02221d6c35305cd0ea61d483ad037d05c611c81cf02e11b7e1f686de924f0bf46bd4923804a0172487c3e907de0e22486c53d061d242e1f28ccc921309241228bd8886b0f8c21a81be91f70a5c04e40c5818a041a462c7210005228606580028e7b1cf4001489f852e20f244ec1cf13bd226e2548568913302a4043439f873e0e2a238c22908e11a863508178833302a40cc4437810e022c21b80ec912f28941b2488387f2220a2edc5750bb522561198096911f0e0c2854439887203b2446c4e909ca09e421a85c08647123c191833091070f8c1ec47ad88560f8c22481be898f220c16d41bd8f5e06f426387ac8aff15f42bf83f5013a0264444c297042522160be824f0522035a441c2dd04aa0e2a440c1890eb521fe06a844f01b521f608e800290ef0914575486d88b20d92433c02716651bae0fe86ea90cb0bfc4944015893e0052337c11d11f5177e33785de8233130408c44b78a1e12da2cdc0270b350f2e25283ca90c709ac12648618b721692007c30302aa003a42bc11d10bd212e1af82f6908f16e469f465d9a9a1974171484585fa32622cdc4c10b35014617e815100a1210e1f1856c88fb114c2e943158b7227fc2d3847d055a0c5241fc5c90a8520f6115821290770a7c2ec4839803e006c0ea816a906305fc27447d38b721f4c4ff482d8b7215022cbc1e90b2e14fa415c2491a491a3622985d6850f07b414346558d1a159a267c6c1099d15a62b48654903307f4277813502fe053442547f18342259232ac65512ea05842b58149026a071c14a895103351fbe28a8c9e8fcf09145fa47d5976a14445d847d38b4a1f2e14985d88e8308d4194470182fe15aa37fc4c109291be65d9851517691b9e63c851518ed1b9660086d78a2a300a00ac56b12ea071c00a46c9853a17aa27cc339031213e235ec5d70add1a8669584d08c57))) (q (ReplayFast.packedGroup 6 0x13e43d982fd1266190c31d82e905920e3c1cd824117e2144c0f687b5024a2b7c0a6842781520e02120c24103b61b3216bc07d09f21ecc1748c1517da144c0f68151138e049460b86350c720c9466986bb071e04fc2938201021f15c421340b1867218a2038c2e904320b243d984f900fa30745ef8bef182207b416b838d071210ac1c7839b021e2b9c05489830702113c185814d037e01c405842d785d201f43d98c1109f230740f6821905920ec41dc83c9183e080c4328ae701520e040a689ae84331ecc27c848900fa086416b84a1183a2f7c0f683a507120c941398c1f15ce10c45f7814f138910c60a5808b011225444e942d784321ecc03e8c0684331ecc27c807d043217e42ef84c30a260ba416b84a3180a121c16286510dba10c41d883c905ca303417c83010d962b8c10180a911862faa218c07d0f6608642ef85130bf20b5c30a86bb19c634b41c6838907ee0e3c21885e5181d10c6289848285af0ba4289807d09f21ecc25083a517ba0e2413983b10f7e2b7210cc07d09f21ecc16b866d0a2607b433685ed04321ed4571421985d2047c0548273071e0e6c1c0814d024a18d431c8cd30d7608642938c0d0ae208e4213894917d50e0600f801907020c3a139c0a907160e240458089078609cc21881ff0462117a16bc11f00fa13e43d9848d0986128c3ff8d2f074a0ba41c48325182a0ec46148517090e194417282f905ae0c8400147ff89f2047c26184a300fa1ecc28981ed0bdb17b408f848d091205340aa81510ffe052410483a50712052c26fc4df0115274e13981fe8fff2b7c69783a5000602a4045808904e61ffa4e6c2e917da08e460b49c782a2271610189ae84bf060412f49bd8ae626f24e1c5190a26332a4dec30302aa04944fe84ba884f122421349af9aea04924cdc2ff12db121c499c651133a23ec172492185fa121c130899d11f70ec44d782ce91d3060423140b18162006a412c229012d02d6328899d05c602d41664803834633a23dac1550bd911fe0f6847e8f6710443d9838c84730f2411c83248db314642898cb8890716bc24181dd0a510ba61e382e889c70cd427182e488270e9420945ab8a32145c65d44f991c21ecc27c86d911c20ec424e807d078e0f2403c83a7180a303428b83fb090e1944172830110de2b8a27cc8030db2209447083b1093e01f41e383c90f6a16ac5ee8c170a2e13e23dac8e1078e200c03e8b3b11c2200c36c83b100fa0bf43da82e50d0633f4167838f05462d0a442c2fd0de615da36cc8e1078e238424e807d0db21ecc60346d991c20ec403e8803182201e41d383c9183e145c1fd84870ca21b64573886f815220f64f48088904b238424b807d104a1ecc60d482591c20f1c47084970762146c03e8803182619b41e4896d1849200e3d988e08f7f121c180886e8f6b146413047b3891610440138883071516ae17e86f30b551ec61f48088843f07940ef821e85d30ba41c645d5842e04ec103403986da00e21b5c36d06d61fac0ec89208b6b16d440141b185520ad40d8429d853a17523d7c4e5140e13a23cfc32b09160b723ccc1d70d590d8e1eb82cb1a890c66296858886230c441b183188ecb0f1c1c3476193e62ccc0c28be0807300e40dc806c8ea710cc1bc81be8b0b0fd411d85848ea30dbc4de47358e6a24cc62b4735830606045b345f78bee16ca391c1210b03353c1e0c65703150b0e1e0838c84a70dc41284177858612640bb825312ed08be117823b09da160238ec3f10e0f0dcc0df45818e3a004c117823b0e6a06fc2c083c90139003600687230e0d1cfe3ba87b309e61ed239ccafd160e07b4576458188f6160239bc74f0e9a13c43aa4735847608bc1f3809c8e670ddc1b9870d0e5f00243a4472d8e961d3c386848d09261d0c274802d09922b22391c00b0e451cae58482fd16151c9e08e89c28e4b054457f82fd1601156e579855b15e10036003800d0e291c7611a823b074e022a37ec63716122c2c17e8b0c8c6f18dc31fc3010606320a2dbc74502421d5a286c75f05c21d8a276c09d08aa025a26ec11d107911d604f8099051a274a147c00102fa0a3c4cd443b823a06ba217c63f19a6340c09281df0589105e05681be880b004c24882f507760d6a201c11d0132275c04f4401871211241c5434b904a049a18ec74f0ea212b43a4430b91f6041a13cc26f049d095e3d084f70edd07e61e480f08367046c484811b1896090c5f340cf82360652009c0cf002506ae18e86fc8287046c1358190816709e408d84dd03a6064a033c18116a5004e00983a10119004e0fc801280931d4c0d987268057000413488848027033c21789cd138e11d42468493087613b40a180490eba1da43948759002600ac3878067098a1d9c0ec850c80cf10040338ca30492100c5fe4067848a090c2018c268027273421780490ed2033c394826702861d644e3843b0026146c20b80b30b16019a059c40300cb01945b08243168501961248245166d01260a18493091a273421784ed019e271c21d80490e6e1ebc3cf802f00ca100c20080b304921cca059c11b13e62cca032c4690e3a10140d540498286124c24689cd085e13b408d85b70f220124032846904ae09140c08c4480cb01240a185b7030a1cd43c84049828616dc3c880cf0e62105c4e3842f0026146c4e68493091a13b421d834b04ca) (q (ReplayFast.packedGroup 6 0x1f8a037c93111e6246449287f3079e04ec1b382cb084204445418d44807310f401c80e913b6257c037899281d3085c0c382cb01d2048449f880f050204ec541820681d30b2c1b385c514de29ac09d80e9005a20120c3c421042e208c4c689e312b204441b4825d02420f3c140813b14d219ca01cc217087a1774142803903b610840c387fb1012207c09d825d02420f3c6188a670ce6353c19b83c0830f108410b83d706ce0b2c0f787f50276171454080e9030e19ca0f7c25d02421b520edc81b10161ff4037c1210276171201cc2850bba085c21e8111040e076c1b6800b03de24ec09d85c50072061c037860f0cc2175201cc36d07ae044421e82a70ce60ebc20c80391322113c43d41ef82220a142ee821704ba048428087cf0b8a197c382813b03de020c2e641db842e261412e81210a02197c0ed81ee840f04442108369005a03a410383cf131209743914207805a0da408884670d260cea074c42107ae03a20c5c18b100e260447a897b12fe25e408885dd08420d9c01683cf01d3119c34980e88317062c4818901120e1f9421083670bba04441b1418b843a097409082070bba062c4a189410fee10841b382cb07ae044433985cb18a5081e40b89a1134a0db4005802d01d21844037418b8bba0a240c5881110260f5c210836705961b520c5c2890bba04446a786570316068401685c5133d055e0ab89a7120a268c4a2881512fa177412e8121005a0a24088821d0b01055e2448131042e14ac0ab88f9131e265449e880d06ce00b4142813b001601bc3078661040d055e29581570fda002c00e84d882af097409085c5027625a40ab88008b8b30c461a82fd1865055e14285dd042e044400585011a9e191c32b8157031604ec016895a8a57085c48a89e113aa20744c3825d0bba0a1401681110e4513662ad8725160604ec4758121127913561b4867281cf142c24481d703a604cc28485b901ce142c15d858907da0ad4297808a88e7142c15a82bb0a56162423984d50b89018e15a82bb00c5135626a84d9092914ae295849509aa1422314c2bb0a15106e314841b0842236a314c8d3083223422d0c5a110b114be11a852f03fd187e19f81be8c2f125c41645f98896113c02e45ef897a2182095c357025505c60fe84ef0dd605c429f45ed8672062435a82d08bd3009408c45e1877e15c61ce81be893b12744d9455585560acc1274527890e0d4c30f450785fa23ec41944f986b20cba204c4090585134e253894c899b0d4c32e42a58b2a0a9430e40bf840602fa251c44f13b90f1625283c509170e341c4848385ee282c225842b12ce06fa238c19b091214c433f8136886309a4238442787da210a1efc339030a134a1d4c38b07120fec1db81be870315ec1a980c086970ce42f442d786ee06fa10cc50f04310afe1148213055207fa13fc3010e061b3a131c19f02a617bc692420b845e082c2b642418152025a11cc2d905b60dc41d442198ae627da0a5c2c519d625d20a4c1a3010714643e4405180fa1ecc10c82e900a204340418149133a24cc16683391675052624387b309f201f428c851300e230ac0a3c3c90bc901460a3854500a21234174821905921ecc054814907860ee42138161025a059c11c809713ca1ecc0a542398f66084c0a5c2a9086d05261c4882f1306052c14b816102ce084a0a3c7b3091a01f40a38149183d051e10c82e90592051c112c14d0377109c1d1814b8736109a0a3c07d0f66051c174848d182e052605483c9013a02641c6820f089e27920a3c08304320bf449986bf10d5020e03e84f90f66122c244805113de306c611851304320ba44908c1280e3145c2898c2880a313e410c82c909460ba410c87b309f2123403e805103d201c417c810d000602a413989ad010e006c1cd83a1028e0f0c21b81bf04f60e0c1be830680e301440ef82e904321ecc03e807112da2f72038c05103be130c17482190f6601f40f6896d0d3d0146261805104720ba410c87b309f201f40388be30d3e185c61482fd0a2e020c3da8ae880e3014411c82e904321ecc244807d0a2601c45ef8bdd17ca0bf42b989330d7e1b6c37184bb0a4e05341c78149071208042aa40718a260ba410c87b309f2123403e807105f2043400180a904e6007c00d838f07360e840a68507024a0cd431c86bb0a5216b40a383c3037e0e0c18387f91359051e054838d1306011c09fc44f0615043608682fd127104364138c1080e30ba4028813904320b243d984f900fa020c1898071139a30444de8ae481070b240548273071e0e6c15f814d070101c62898051047208643d984f9091a122403e8071029616141c4838f0102020c15f82cf0696262c429814d0d0219f40dd85e1044a043413181490cb61aec100808f0a52079c43c842904fe1332087c9330c7626a2038c00300e20e3c218838880e30afc167814d0cf2051c67582e507620e3404c844f009e0c2a028c21905921ecc03e82e900e201445eb8bdd05fa24cc32186db04820e3c1cd810f027e1ae40a6842715b9043e03e87b309f22f8c289820103b6080c293810f17c9090610c807d05d21ecc5ee84f905fa24cc3718be307120c941d883df17c9014627c821900e201f43d982d705fa24cc31d86bf04820e2413983b105ca1a0c67e82cf0906054402881db0249120e5f882c115bd090610c82d700fa) (ReplayFast.packedGroup 6 0x10a60008055023600742c48a1906d6054c0d1876d0ee21c44005896482a7054c56b4075837e0fa403b807503aa117a210c22f0c31106e08e829b035910661e981be881b0fb4205c57d09bd0fc61f6808887c302b404e43dd823a22221ebc0ff037d0036006870d0e5e1c7a1b1c3eb01150c6618c874a805f0dec1b14029805200bc3ae43d18186021a1e7c1af040909c608e827086d30dcc1bb801d06d21c7a076c151030203b2138c053035d099613882650f710f0608e829b10b509c613887bd0a921e2201fc11d053600fa1b5c36b0f8212c43d4436b895e12cc3d3436986e21ccc39643198e9e13243a1402f805200bc394402986d200a418c43698e1200b43984319805e1c5a037c14d003a123416c849302360da410383dd00de1c5a103c20706310da608e811b16a62d2c0a78ac886c700041b1402f93be00bc387420b8922082a1b3c00106ea0dec1b1c493065d0cee08e81cd03590cde08e811b046e006c0b643198ece13143b441c982361c6c38787190e2a0b8439a41ab832e10a40d5403f839206b201dc03b0e7600f4385403b807e00ec3884315800201541bb805c80df002c03742dd891a124c1b8837509c90abe17f87488397047400081ad035e072c02b42a7823a046c41c425d84ba06fa142c1a302a7047408d828502a605545c34285823a046c5c7814f173d09460d1825085031e042a3877c84eb1e842a3879c84e3151c2a5878c84cb1f1c2a7878a849b124417a83f104990976056809884a304740d08b98849b004c2488a0b13620bda059c11d016508ee08e8474846b04741ac81ae842f0fd404c4215823a046c0b642078992132c3e142058e7e07ee50a84f709ea1f120f7c11b09ad018e08d811d00c607bc0aa814f18f507be08e811b162e1c942ad41db88a61f2a059c28d0425026e2dc84970c2e14e411a83250b0e016c3a0846b016620ec2ec82990135075e14f805c8167185c24b85b90a7208d405984bd064a1d042d381ef00b609c40eb81da83df10542f741d7855a218a0e9c42d089206fa0dbc3f1061d038e224809e816717c425e84970b72139c1bd853901c6125400981b70bde02cc0df857d0fa502ce23580b2836f125c25e80e3092a004c08e81b7076217c42dc84e706f614e430b81d30b4e09a40eb824d1a720a4404f41d7881a03340df83f50111074e1d884bd092e17c42dc84e706f614e4226857f037d038e25e84970b7214e40e985a90b4e155c07141d3892e16e429c84bd09ce17c41bd861704d2075c1fa805b0aae17bc21681bf081a074a0ebc1b703ae0a4414683b10135075e30b8269092e16e429c84bd046a07bc0eb85ee83df07bc12641db833610c4148809a83af155c2c3846b0fa506de2f884bd092e16e4273837b0a72185c11a81b7079a075c2f780b30b0e06fc2ab80130929075e0db85f1097a125c2dc84e706f60f34216840b037d06de30b81fb03ae185c0fd85f1097a125c2dc84e706f614e428d858b03b610b40df83f507ce15f40db849501c6169c0e981ef819a0222071c4bd01c60c520edc4bd092e16e429c851b0b1617bc4ff82930bb215642ab81b70929075e2f884bd092e16e4273837b0a7211ac0eb80b30bdd075e2f884bd092e16e4273837b081a11342d381d38a160ab412641b78f6e1eec3b182650317108c2fb418786a625ca0bcc4c1081e0caa0abcb25030a2e42098c5790346176c327412183461332088c1fd011902960e482950149042e50d8cd50af503b65098cd51a1903a61a984bf12ee0d1417c817909d5039e0d1857b0da23532059c5cf0c52161a01cc039023602cc061c2750a5d02ce01c822f0026124436f8587063206fc045808d01ce02cc22a808f0add02ce11786df0b0e0c642c48013037e0234073827b087a046c08e80c301660004248850b0a120ab40db81cd03b2130c26d85b90a7a093c21c80dd04a2112417b890d01da03a43aa874d09ee1d12076c7870f0a13dc3b640e9803a124417b848d023a124c08d821d01d2018c3ad87ab0f4a1c5426387710bba0a2410340e98b6e04843b584f70ebd039e13d80130002173c226845b0ba2093c06e80ec8187075c0b5403988e600e4285406380c6156c18182ff18a9018e5788c4d02a630c201cc03900c60aec1948388810b0c2c04c406f957a2b1c561815105fa2afc0618ac480c714b41f0405b87ea08ec2c34039891215142ab855d094e12942af850b0a1206dc0e981cd03b2075c26184db01ce0214031851b0afa14b42de890d05ba06fc21e803900b6042c03788a7116e232446688bd11961f6410a825d084217741e7811109a901be085805b087a0d9c03788ab11b2230446e88b30fbe22ec1e885dd0222085412e8673083613dc22588d680df0b2c074813100dd042e08588ae8263177445687e1005a289a085c285050222d2074c10b02221f443eb87e109ee11643ee406f88420d9c21e836280b710f446388d10fb622e445888d5117e22a41eb811106da085412e82810bba19cc20d84f70896233a01cc43d0a36122409881b702ae062c10b803900de177414280e9122623dc3f5891d06d6239c1eb8111027617140c38419123e113c225805b055e246c1708b9c830f1aa4339866303d60812074c2850bba10f421080e90fd2245c472811106d20f3c35486630ba903a6210836705960d8c0888a810276))))) (q (q (q (ReplayFast.packedGroup 6 0x5f42ed803b0002124c00b832f04aa1e3c08d879d014e0d1c0e9837b032a1e6c3ac84ad03f6310a053c3b90075005e119817d0072176c01d801308920e143ca848d002e0ec43b7811d069e0c6c36480f5046a1e443d0878f037e0ea416583b507ce31b46418c8b014e1e7201dc23302fa00e43b785db002600ec06f844b046a0bac0df40df846605f401c85db007609340008493065e037c1bc829d036d0b06278879a853b046c1a28281832a1d640fd8875188907ee0c1818116b5037e01c823302fa1e4c0008493065e1e5c2ed803b049a037c3c782e117f226e4329899d07120cd41c783ed05a2320c19f831080eb06543ac403b846605f401c876f0bb600ec2268440807708cc0be80390f2e037c248856704ea30044dc864f19a6047463b811b1892189464e403980ea0a7401d803883131ef417087aa8077176c0008493065e062422783da807308cc03a8491053a0bdc1f1803b01be1dd43c085e10502163c3bf803903f50a7603a803b0bb6037c1198013091a112c18d8389053a1e042c7877f05020fb429681bf087e0dd42e2428180ea1de401d80df0922159c140824918010a762ed844b002608d420c40758bb6037c009848d08920e1400b855d00ea0c6c07a8457046a07e61dc81be80eb08cc24885db0002124c197825505e60f8c19a80df091a0e1400b855d076222142ec403b8b9a176c06f8233091a00042498491089a0b041c280170aba120c197825505e60f8c01d829d076e17bc17e85d88077037c2ed80130466113424682c1070a005c2ae84830002124c19781f9124609245bb803b06fa01d2241c01304660e1418d86c901ea115e3b9877705961dc2160c5db0466113406f848d0002124c248838909060f8c0c4832f0d920b0416c87710aba0bf42ea42c18002124c1b982c0831308cc24885db0712120c1f185cd02360c6c25783d30afa17bc22b8065032a062428645ef8466046c2be845700ca065444045e18eea1de417087708bb7000424985ce8bb3037c2eac24917f5173611981b287b7027c1acc29503950cc61ed81be81bf08cc5b0823301be323424689b281bf0cc419a811b0466312c2e6811d18f20d641c782d11aee19ec34081e90c0618f401a884f01be226458a43598466300c1ed811d18f2046c625801300020e241c5883d0a020c6c04880a900ae2c540188bb4866308cc601817d0026000424983db06620e2441e8401078e02a40df8c97162a0cbc11a837306b20bfc1288770866308cc1ed85cd091a0004249838f074e175419c8ca3111a0cc41978375062117563c882d1016e18822e7c38b11060e322e6c11b0302312a2e5c3010d1226ea22bc457048a090c6134457994609245fe41c78bde115c14541ad8ace19d42b74193838e06b41548192887309ec21c43a988020ea21bfc37f12ed171625f888c86c30d641b045bd870601621cec3fb11250d261ce8311037e0d241c6448f891e24aa2b8c3970621123e247884a87c70f8c1218249192d0f8e5fc824518310e1e1d28386877f0f8c2b8432b86560ed41ab85e106220e2a195c3bf076a0d0c195848f10aa0efc1da83430bc20c443cf432b82560c4419545b78306042a2d3c8ef03b6228a1ecc343073a05e438382d886870d0c30f4347897e0d1c1a081d307b113e62e48c8c86931124228832a861b009427c415b86920c340ad45a18c5603922c9c3bb037d162625089b28b0f12644d940f789520e2407b838c8b03009c20883228a470ce42914533867214cc166457f830a1632188c407062115f61a38341037d157e2c9855d849209145fb455b8c420b322a5c07d16a9135e0c084d68a47347c084451f9752067c636415f80fa2f5a0aec15d02be066a240c47707f3060431e86a285830fe41f581be83a31a94681830302aa0b040e8423182a2067c320413d8a3e01445a780510462152c0a88b5d16ae0bf409e86350cf2049416785230902141a25cc5110bf904f6669813d0d4e33ac17e82e309ea12e2118c23100a22d52118c05109322d6a00fc0a9128e007c0ea804702d60aac11880c5010d15661c78d7a8aaf0ec4470454b892e01445ad454987922d7a2a3c3530d2e15e2297c203048a045a295c027023114960d080828a3f01445ac403183020184427819f0c6a18ec304860500620102284c3e903a514061be81d289d71d1400144e78a2a11da272c1850d41136e2b9850f14010d861b081be89b321a402144d789ae13644968525126d13662918521125d135e47f88fd0a3e23e226ac5130a2e330a266c18301cd132e0d289d88857339c2bc431187f606fa185c459061500e61bf803885a712bc16983108423084404f40f78856259c07b431188da0c421b4c37506d1132631f872a851712f43e940d981b21bb20d5c267035503e614580f8898f145c4e144c586e6242a259c26f0b4112be1f58752860f116c41d41c3893e206206cc8470a7a03640e18799060d12961f381be82a70dd41bb801d023a0d640d787450ef61dc4258815288eb0dec1974329845e0ca20abc1570302060c5974233800204620f7c089011a08cc0f7444781520a9a07cc44701f111ce1bb894683b30e0c0ec850a88cf0fa404b443d87c61ec21b5c19f15ad0c761b5831c885b20a40f1885080ab00740008055007610b43a2874f09ea1d32216c36b02a500ee01d81a30ee9) (q (ReplayFast.packedGroup 6 0x93a026c48d023a124c08d802909d22b1c5a88b4916da053c18c404b8466024c146801b049e0854136826b063a00340148ac6807f08cc248809f0caa02ca01cc0070026124407a837300720c240df856701fe08ec0164039800e004c07a83f3013203f415c8233023a124401c82290caa084a01ec23304d2093a01cc3f306c500de1bb8336805b001c000844b08b2037200bc493091a13a410381bc801308cc2aa4007805a00e40048053069e067403a80070466004c00b82f901ea027c04c820107e619241ad83e2802f00e40168009009a0d3c01f819d00ea001c119840507c6005c1d887a3029a053c00e803c802f005c01c802d0012014c11986c9033a00dc0098491013e0264201856707ea06fc0528152802f001c1198039001210141f1802d009a014c1a7819d00ea114404f80a5003a00f42e58016801300e402c804b001101660048039020a0f0c04f403f8b9a001a00bc007002e08cc1218245184100f600380170466090c43b4009805a00e40008009039a106c4478056801300b401e81cb055a0aac01c8009000e01d400b8233023a046c1218245036605ac61081510e6d00f601c8009000e00b403a8017046600fc39b8243048a06cc0a88c20805b00e4000803d00b2017401680090409016601c801306c20e8c01c801307360d8201ec03d000200e40ec8058807b004c01c806b01f206fc01e83b9032500f601c806b01f200f40e48013037e02b411984910caa02741ee82bb13f1072601c801300d603e40fc4075800e005c12180748327004c12e40f98072000401685e700b900f601c803d020a00f4117803900d6004c08d81bf07da0f9c1fa80a7813a102c1ee406b80020dd42de403d8072004c000805d06c20f9c10b402d820a00e2003c039005a001c01e8107013d00f601e823300d6174c003817d0f2600e408187a101f2095a035c039020a00b4003806b013d00f6003802d00720004248803d00d615bc22d85d103960172035c03900970414083403d846605f40038793005a00e424880090f4215bc083829701f208cc0be8039000e029c004c2330002175c22081d6800f08cc0be800700121c8401c8013015a0d82004c02d01420272003c23302fa00b43cb8039002e0474000811b007a014c02582970ede1c4c2f5808f03721e8446285dd0512002410984dd045e08a43a380190f3a09d43c1800700d607ac57c4009846605f40168797000200f404788c507aa00e4029876f052e17ac3d0844300961c4c0dc8459006e004c24885450caa1c743c7836d001201b4307869b076500f6119802d0072004c248803d0312195404c83f506c1062608e8840807b00b401c8295062a026401e838c820f00041ac805c805b0f0c119817d020e1dbc00984410f420ee40df802d0f2606241c182c0831308cc0be802d0f26041c3b784410f4200e40008057020603e619d82c0805b004c1dc81bf046605f4083876f08821e8401c803700020ddc1ba837104e21c4c3cd873d005a0d34307862d01f100b63c8848d023a124c08d802d0f5e064c3ac4107807200dc119817d0002067408382c7012a1e8439e8189079a0fa41f388c50f3a089c07c89b70c61041e0ce8039046605f4083872107d202440c4c0130002017418a8451037d041e11980390026028404b84ed02061a341dc81bf046605f43d0819d04ae13cc3c983750f35021616587948073021401c81890072004c228810706ae164a083c08500721144009810708be03d41d8834f023a07241bb8375001a0f24194831d16062c641b587270a6d072601c845106c9041e01c8451010a072404b8107055a0aac00980f5023605cc4ae801a839300e400980f5076202141a781c908f60ddc1ba835700360f240e9822b1a920ab426e41d38036080408e800d13d60c745818b1906d614da0e4c03908a2004c0df83bb06c906de1de821283130c2c04c40858876021401c80170466004c24681b7039201d41228189121e179c2ed81bf06360dcc1ab82d90ee20f8c2af82fd18410726119817d03461dba0dbc085002e08cc0be811d170a2dd412289f0831309140cf8b8480eb005c119811d0fcd00f622581b6807300f401c80170002124c08d832f00ea05b40db8341032a1d7c121876082db124c0008407066501d6249800106660cbc01e80390466124403a8509036e0bdc235844d07c610ec102816d00020c3c0bb846482db062427b85e080eb124c000832f007a08cc08e849106f60d041bc82f307c606bc03a811b032a1d5c1a9815680eb046c0ca835309ea055c3b3403d807208cc0be80010926046c3c9832f066610ec3b7816d039206dc1a0803d00e90726119817d0f26000424983330876113412b41b78026105a01ec17f09220bdc0008493065e046c1be834106f200f40e4416d8002046c28483e9068e0df40ca87130eb200f601e815681bf02641638096814f095c3c9408580fa005a01cc49300020ccc2038013107a0e140424017802e094401c8013014e0f4c1b040a78072176c0098017033a029c2498001065e01641be8418814f00042fc4039802e06742ed800100720c6c053805907721402053c251002d00e62ed80130892005c01c81f88077047408d801b02da0c740068b0c8073124c1868250802f08cc0be80010926046c01c803b002e0cbc05383e7068e0a02053c0390466) (ReplayFast.packedGroup 6 0x47400d81af0026002411983c908fa081200dc00d0012001c000849300460df419740138026005e004802f0019004e009809f001a00242368233023a041c0d78017041e175c1024017823a002408381af001a11b411986e90409004e0068009000e08cc08e80fb011e03f40488367002603c41e74013801a11b411984910d79003601e8491006e005c006800700261234000801b005200e40df802b0076037403f844d0a8206b201cc0ad002d00a600b8013082e00a400d8037007a082c00b802b013e00e40e0808c803700f400b801307de006c0df403d806e005c0038013007a0fbc0df80ff013e08b40598081007500f61c480378026005c1f48037037d00a6119805c802f00a400b8013007a06fc1f383ed0132001c0638088807b00a400b822f003602cc2764029800e000401480dd00260f5c014801707ce0fb4003800101ba08bc08d80a68053005c0038013007a03242278028807b004c00b809908921292015c0ff000d006e2048006802f0034003848d0236005c00d80c9005614e4045882509bd00ae0038017003603243d680988037001c00d800101ba004c07f83308037001c00b80eb0466031c127828d012d005e00382330026021c00d81bf007600f40158101002d00ee003800110fd006e0448087023a046c21e83ab00360afc1f0401b892211ac1198567084e0a642eb400d8036003401d82330bad00ee22d844d00750036006803f08aa004c0fc400d801a00fc003801301fe0f840df400d807e006c00680070466004c02582b30092170407f8399037d012e08e8491042602542b340498466004c24682b3045214fc2e0403f803600fc00680070466004c246811d0002035413d85c1009606fc02484350a7e013411481b6809b119c024c4910091012e00d803b001a124422480498ace062404f403f846609e201dc0070466000406b80dd04f6093a00dc0070026000401d803f003606fc04c844901ba0a34276401b807e00ec156800d0092012c03b811b023a0aac156801b02d2002404b82950a160152025c03b055600fc15680090002015c153807a80930f9404c403f81fa001a01dc00701fa004c11982a90b8200340098417055a001c2468001007214fc04080d501ae1124146809e8073001c000807f01aa035c21880e2806f00240b6400d801a14b4009803707ea10040df4037801a14b408d80c3011500b60838096802f112404c400d8236030c0038233002600042e0827b04de035406d844f0dbe06fa004c02d006e0034004811b07a20034031802d006e00240098017019e0b74014401780720b7400b4039801a018c01680370012004c014c3f1037d005e006802d006e0024117834f000e08cc08e837506e20ddc00d8029002e01bc2348b5306d2012c6a48099012e0ab42b084dc801b00ec009803908a200241f381bf06e20dd4246849304ee09ec274800c807700e4004803b074e108201dc02d006e004c01c845100120f9c0df837106ea046c04580c313960b74006c017005a00dc1bb801b023a046c10a800d06d22c1457b8151163500e60168037001208bc00380130002124c08d8099013a03fc06483dd140610340df402d8012004c07a802d0e3900de00483f5000e08cc009848d0002124c0268451012206fc1ba8371006e035401c82dd09d209bc02c4039800201340488007006e035c06a801300120fd422881bf06e20ddc1ba822f019e12cc014801700de02a41c28007015e046c04681ef007a146c1568173009100de00380eb046600dc069800900fe013424680810a82108201bc00900260fd40268451037e0dc41ba8091091a124c08d84e9007e1ebc0c880a9062a0ab40e7805b079600e40d08036805b00b401d826d00c50136054849105ea01341c44063800e0004031404d80120fd400380130002020402681bf00c703fc22580d6809b0e3c004834f0466004c246811b08da0dd41b88377047200fc0ca8029009a005c29685be809b2b245b184fb16cd012e07780fb112e2cba01fc37106ea0024119848d09260b74296888c8077001c11980ff005a027c146824e8073123416d80010ee213ac22b8062806f08cc2f5811d1432068c1428ace801300241dc800908d611ec01c800709220bd401b89ab06c900de056800980720d3c003823300261234248800901de03f407d80ff037e0dd41b8837705b200dc048808f05ea175c2b68265007608dc24684910072004c003800901fe06fc1ba834f01de03ec1bb803706e20b6404882f5011e15b407e82330bae0994025803b823a046c18e801d18c231f46578cbf163e053c15740378466047400d803b042a0c740068b0316422b5c1b582450cd1002601c80070026000401f8009005a035406e81bf04a60dd41bb8037015601aa01fc039000e004c000803f005a035406e81bf04a60dd41bb804b00d603ac026406b803a0c7424682d9000e000406e8233013200ec0068b21162e09143c78791070a0212026c039002600fc01681bf0002001c06a848d06ea012c18e80dd04a608cc08d807f010214fc2e082dd1396005c6638b6d09ae317a025c039088e085201fc0390466004c08e811b007e11440df837506e20ddc0258097009a05ac02ec2ad056a093a026c48d000e08cc18e801d009a09b403f80cd0102093c147853f052610a2026c233009a09ac02cc143055a))) (q (ReplayFast.packedGroup 6 0x161c00e82df001a050c6318c6b18ce144c0498049172d050e16f8525001905061a984fc81df12fc622400d988230bc00e8c43189601245c48353034a003461f82fd036a19242d18c49040203bc1e4809e801b0d4c62181a50b962bbc00e800d188a03e625f834502b6034c29e400d834a0d4c28180930cd6003407c412b861a0ea208bc38f0545042e19c819f030a148c35084b10215041e244848081ef07940f18116819b060442640bf830205ea00bc50309c9000e1e3801700060d7c24782f1019a0e22001c3c701ee0f1400140af8a2a32e2040c5170aa614840f3401b8a1e2c4200bc017078e006c2f283c501022e0c5c28b7719c20fdc122859c8103005c1e280bf078e179408d807d173205ac5da40438a1e2ec200bc12b002d010602081b5195e276465940419962276465a4017878a005c05f808100860ba400d80390082300c6008be909ce347403ac5f30fe1010600d804100ea02cc616404197e605545fa4017878a02fc040804300fa02bc5af8c771952069420e82490c9e045c30482011a2e005c0778041162502be04080bf00fa05040d285f500fa020405f8141034a010c1e380af02fa06bc5b081071296045c00b854f08c2174c4a9410785d202f400b8107162a1834020c0610081050663c824902a504ae195812b19c215c41c44077849215e200dc5810035010e03b8043010205045c48b99078a2ca408d806e828301dc02180810282312c617804b078a2f6462489110a85050603b8043010205040a181a502e2054428a816d02d2104414141518c8205440258bfa82e305ac28a83c502db327403d8b5e82d7338c673841c82d30f1460041438282012c1e28be90dce068c4b8414198f22d8403d8c9e80ef010c04080770282050c0b4807d00960f142978be482d30f1461d8155848a054e0d18911107d050e025811580fa2f9a03bc043010201dc08a8142826f104403c41158a32012c09b8b75022a2c9a0a1c04b00fa2e1203bc1490086020402583c500fa2fd403b8c2c8283012c16a404389520f1c5058cff000e0d741938765074220c2001c3c7008620bc44f8002827b0e9c0634137848a337a08ecbaf0a2e2f3208dc0ff0df1041e32186530fe1041665b85111975040609a889d026d03fe28b851917a903ee64f8511193503e66238511189503d628c851317a503b626380de805b0554181802c81d7145464640e9848a23a2071c5170a262f42070c1a30dc1037e06f85110a1e32a206fcca50a2a329a06dc5190a2631fa06bc5170a32320206ac39707b1034e1cb8348819f07142da40cd87d60b4a064c11f0039031e24f81708187126407440bf878e03da059c245100502b61ff839e8157054437b40a784020a92052c42f1425028e162814119d1026e05b8034811716940ed85a8811303840c5405f89c21bdc55d4043878e260a00ec5e90033007400c8119004e2dcc08c8027003202045ee840f071a0ec45ec83c9017e2f9200ec07d003900ee22882ef06c9007604c8019003a30fc2078019071a0e2c1d8838f124e310a00ec081188200662f4852b003a00640218019003a00ea021c09916f100ee207819f00862ce41c6838b01160ec41958b3b02f20d3c01d87a28087103c0c0807b0086029200ec52b0032007402f8761081e0e341c583c9071e10b45bf8b231706145c058405f81360064207838d012a0ec41e4834f05ce19440e3802f090d007604d8019003a1d845bb840f00870e341d8808e803b006404d840f071a0e2c044809507620e3c1a7892705ce1bc4343868b05f2182c68e8b7d033e286c021814d00be0074570409b8a56006404d80a2814b020460840a381022dea04dc08100322cec03d8c10812b17940bc83b9078615f2048c185106900662f48019012a026404840958032025404cc40f1a5d02562a5807b00fa3212049c3530995024603e8ba881170cfc21983450115023e1a986971a1902362f282a3072e0f0c1ec408b881e028c2f283bf08a627b203fc1831069006600c807f028e022403e8ac116260604207807912522c42044c5e505460ec41c7833c810b0e9c151401980fe04e42f2811905460ec41c780191af501fe03f80810272051c2554081881e338203fc01b008e17a403f8bc301da2caa03fc08100fe2d92040c07b11c501fe0a881390b6e04f203dc181072900e637280390a3230b203bc51700eb080c4b14037806e2fca037c18110a101ae1d3809a80c715cc0aa84ba805f00bc0388c0080bb0ff446f405b83da144c342405780b6015c615405b8a22144c60140598a32144c61540578a322ffa02acc190a322fe2026c3a70649000600088a0809700046c040498002217a023c0010dfd00fe0008220807b00046b1401f8002125200cc2f9003209044178455003d00ee0a88b3c8073145c36b40378a2e2fa2017c5170a1e2ffa016c4770bfa282431e86a5071e165c092402b894e117200cc94710920754115816a8023053400840038002260c0548003105e0a5c00c8213008e0aec182402980a226ca011c3a504e5006e1e3848a802f0ba41e3889b105e260c14b8213002707cc369400d87622242004c1e11671001e001800180020024249800d08ea002400b8205000e004c004811d035e0f040164007802e0024003811d00460f3a00bc00d08da08cc2eb829f002608cc06f4013802e) (q (ReplayFast.packedGroup 6 0x19417e83530a76021425381550059021604c803880e30a8c2f2838f0762249c05e8bfa80cb01945ac405b803e003c0058bf70182322c5aa8181017a21341d885e501d5007e010800f0012016c03e8051010a12fc00f84a70b0200e40358070810b130c00281390096149c04280b3076206042f28b4280cb0604042405b80160024007807d00962ce40328181005601c4426402180160024007802100b6321c002813903f602162bd80b50702193c32682fd0aea340c0a0812702460874067405b801600840078009000a04e402d816d03060d4c0d184cd0af60e04327864d05f633ac30485751a060b9c022814109fe049c09184450a0a153410e83b302b2192c34e405b86a613346424021810a016c28c851700fa01440ef81e5018600845b840c3898214ac3378c24810b087c02dc07d0096016a031cb5d0a222d8202dc9f31099002e011800980960024007806316ee2b840058bf715c20bfc02d8b3680172ddc061800b17f9018e0078009019a2b4403180c1093a021408d899b17510336031800f0aae02f204cc353017a26fc37840638012003c0668ad11762018c4aa8ba901822ecc594850f010206040898bb480c72ec4060809917662eb45da84b90d4a018a066c00f0012035406681a306a60b7c31b815102c502f60d183530a8e0b9c05e8d34819b2c440608b131582143c066409b8c0a026a06ac00f001203540058009001e0d4c0618c9903f609fa005c1830af60e0405a864d001618ca06acb1101be035404c8ce70c4e2c5206fc181158103560f88099162902d61a981a309b215ea031c30100c5020615180b50bc900b606080de8013003c004807d159602040428b850a32056c5bf849d092e2de40168b7c81032e040f68081170a04dc5914081970207b40408b7f01aa2de44b0810f164502065c0851308fd0026007807d00120194042814915d6030401c899a80cb021403282450aae151a032c49d181d002603e800f0012014404081ed0a26019416f84c1081e1794151866f0762022c1c785ad021a14a417286510db5020657482ff00b62d02004c081181607b4289800881030204074851303da01960f08065100503a6028808c8103030404c8071185603a45a0405b83020e02007c00300b631040b9868f18b6003c62e8411004e01e40408c5882e7016c00188f117b9016e02d800316ae06045d5800f192e21f401380c1192a1454426413784be0604688405b8006003c03e805b02e605c409b8b3a82e704dc60c405b80fa000c02d804b1675016e001800f02e22dac662818100b505c628c80e881bb1204594400f81ba003c0018c40801f0374001809917562d5c0c08c8f190615ec327864d0bfe340c0078123044a2c2a00bc339002d05b60c1884c802f068c00b40dd8006037403e852b16f503760018171010a316428984c1034633a411e824317ba10542cd802702da03720b8c085000605c403e852b019a2cea0b8c4d5094e05be028804682db280c436416b856a10da0b4c0b5071505965af850f16b9058e31b82e282bf325c28a8c948103145c16286dd08ee196c6718d2d0b920914041859d0b3206741fb808106461b0a0adc2450a3226d2075c5ab01d5054e33b86ae827f060c25385c2826306045b6411989f2322a08ac1810b19038610681a9054102ee20885ce814f0e641d1402b879202ec01582110536054a049c0a70092012c04980ef02c6038408a40ef81520f24094813f1305024e049804b05be030405480ef02b6130420785e500ba06ec03c808b078605942d384390b7607fc04340ef82c603864848131065903061e480bb0252128c10840b587621562053c0a7018203bc05a811501c22bbc5a28bd9171230bc030841d06a6068c26c40e181c2045608a8c4b003a30ba08ac115003a057a05ac0ef004e104408c8129016a3124625851502d502d60b48519048a02d44018b9482d330f45cb80f702d103be01285e9007a05b45778c4b168a2f6461782ff083a0684329852301dd05b608a80e19212146403e8cdf17ad030642b804b000e03840ad890902da01f45778b8905fe0d4c060857882db219c56e8b7300c20d4c0d184d90af10386260840f0bca017403c83b107860f242d38095069e0b9c34386510c1605b45778b4501c22e220b6ca21090d05ae05a8245030e2e2205ac131159a2c9417f8487139e02d425f8b9082630d4c098416995f62e5c0a5c2ff0295058e624807d17c903be07780b482b7045462540a78126029c61f85170a3231440a38c52814f024c61f80a71862068400e808318a5029e24382c519c61854328807d0dba34b432c8bdb004e1044347811900f231446298c4f048a17240c380830b322e2c0ce80a70101055e013887c82ab12fc01f41538362058a0a8c5a30d0e02f4215414380c20d4c0d188728047127401140938286024a06ac345093212fc15180d308da0352049c49d02a2024c04c885702a631946338b910a2602ca0a9c09902a6144c16284770aea17cc0aa82450166055c0bd415598c62e5c281814082a731ac0a48b9282a3024c6228c4310ea05440b782f90702054a0a8c503188e054404c8c4a82a7215c5c44151897216bc2674093893a024a0a1c177004e0094061832c8127024c61c8143186e05dc01280c3170d050e16f800d0a26338c3228c350a0605040248b868127) (ReplayFast.packedGroup 6 0x266c5cd40bb81562e9c0018b9d01762e6c5cf82fd064a2e641c78519141102ee05d8589001d02ee0558ba7093a2e8c2888003173a03e45d08183074a0e2416289c9076233ac27140ab822e000c06280bb098200140558bb7178603343378bc9081e179459583c3018e2f141458013178e2b5428780d0819b000c24d82a3178a2cac1c780c78a06061419c8316818b02ec055852b133214ac207896b05fa008a05dc147000600645ce8ba5173e031405d8ba2818b127400c8b9f174a2e6c0018019173a0bf44b68517173102ee00c850f12422e6c00c841306a900660048018811f023c099407f841201fa047c49b011d02be1148894815702342f48004812f31e403e8bf4811f057429881f680ff08342984013893601bc2b5818d002611c40b0807f01520834081809680df126c2b440638302287c093814d03d205ac182404d800600c6026803116ad01360188063009a02ac647404d8062018c0648c970a2a3254288804d1925018e0188009188100c6057806f015e018c06488e10762012405d81810062023c5da403180f210441fd83a70a2a21bc06483251802046c0188b12817703245b085150a9101ee2d0839280c702bc031806f809201bc594823116b1018e05780c900c60124021807b01f502be004809280af041402b80ae816f1fbc64e409982ce07d2046c4a1011902462508098810f12fc4f740578a36015a042c6070be601d601a805f816e18ba02bc50f020900a625f83450435008e0b4838c801b12fc2c0803e8013008c000800d001200a4028c6d9191a14446444029801a01d400480290046126c08f8c8d16aa178c0428047939e00f42ae402980a201d2004c0290012003409c80468053015c0018023009600a402f8c971926144435580491755017e024804b00520024011805f01de03b202fc04b0052015c004807f01de053405d86ab05fa2ec410c8bb280af014402b40478f66012400180a9000e06ec077812d02ce021c21b82a9042620bc12083c3018900a627780790122011c0c78a0e8013012402f849f0006008c00680c70052033c0668009191e0f8c1318b0a8013002423b899b0be62b844158b14819f000c56880cf175500a66468c890a2200a2066c7b300bd00260cf8008818f014402fc05f0046003409c80cd191a2ea428f81c3018e3222066c00d0046000402f86d900e9000600080cc80bf015c02580030046017c1f18b0b1756098c647405f827204f402b802300be2b44067c0431335017e09c813d0046067c355800981f6002402f40578096015c066c4ef00f2024413b8a0e80af012c011807500fa015a063c5110d55017e58885111629000603c80010121011e0fe81010121008e08f800d00be008c24d849f000617a402380c7019a144c65e8bc716d2042c66040cd991e2d5c5d5810b1921031e08f849b093e011c2f283b105460e3c0638051124e326a063c50f0a2617941d882a3071e249c20781291939011e00180471906144c65540478bca0ec42f4852b008e32242ef8bbd0486151a023c5e5076217a428985e30c262ea40c2808e801300244dd401b80362c4a011c05f0272000c02e8023081e0a8c1cd80c7008e324c28781291929011e06385e5076217a42958047005e033428780bd1761033605e8bb2818f17a40a380f701c5008e1d380228187000c09484aa816b13044f684530b4d017e2f283b105460e3c20780790bd2130402e800300be126c23b85f3016a030c063819f106a3494320817f047a05342d488ed025d031e59580b11789030e243899d058a33ac173834f090a05e205ac05f093612242f4811f001a05bc042405f8a5617a4001805f0bca0ec429585e9016a098405dc6ab12d5011e02385e50762103c26082c30ac606fc4f68a050afa08f40bc834f06ea0b9c2c884e8816b14ac2f4800d0d562662048c3a7022102162f18ba90122184a014c1390a3e2c2441b8c84804707f44a780c6801b008c06489b30942000c09c8029001901fe0cc813280bf021403e86ab16f5008e2c480490b0e008c00783a5093a0c94076805f00fe138437b8b2e80ff20d4118813080bf17f4681818300fe213c02f4099868a25dc29e80d90b8a063435640858d562eaa03ac2c508ee334c03a4071848a18ba032c10301c1016e06b86e6808703d43ea403b804e02ea016c049000900ae0c282b6801f003c0018093171900860848d2b07bd002668e8008801f000c00280931866003c00e8c5c801f000c0cf80831881002e24e84bf09320d1429e85c506fe034a004c6810d16141a002c00f01260024002800b004200ac5da811b19c6339c0168b770b020372016c249017e2ca2010c00b000a0084253802d0a3203d40aa813f179d00b60028021094e00b2010c00b000a03fc016858101fe11dc2f9807d004100b60ab847700fa0fe4591400b8076001400584a70a56103c02385e508f2171c594400b800a00ec007800900162ea40218bad05fa016c0168bae80b7060c28185331651010e260840f1766011c15185e501162ca429a8043020d00ee295800f001600144cb816f094e130420782a30bca0e3c04585ad0076145c0718b310b7217b408e403b88ee0ac42f98b7d022a2cb2016c0950bca00ec262847280432c8c12f8b84800b055c002401f9936143c64e400580b6007c0108009000a003c03884c30272)))) (q (q (ReplayFast.packedGroup 6 0x26743608a1d006600d41a582cd05a20f7c69884d106da109417d85af07261a646a182ed0ce21d441a880f303460112006c007001e01346398019194214544908c98800f0034004802d001e0034001800700262c2a003c00f001a000c00c800702be00442c38c83097e221c19a8153191d00460038003001a003c008801902bd00460068003000e0f8c00c801b10060042006c00f0019006e047820d007a00e4081809e801b003400180310036001c04b84770be612fc01d804900e22fa2006c00d000600c400d8c2f000e025c28880c0803700b424d801d0ad605fc00d84770be615ec00f401b805a126c00e856b02fe058403784a710fa006c00380b705fa0e040148010803b001c00e8b15005a00945898187003f215c008401d80360bfc4b6802d0936001c00084bf0139006e00d8587191200b40018c85003e322c00e814d02c2010a00fc025005900762c38c85000e01442fe86a50c2a1ac46448c8d005a000c6458119030e15cc25b84db00220ec4100801d0c3a051404f80130c6e05f42af830700a60c4c4ab84b4803b012c584401b801a0004049400d809e161c08f802d001e31b40038c7105fa006c02d8b4f03020e04005800d0ca626742bb82cf066a0e3c25f812a801b0604003803f012e07c40068be88037161c08f802d001e31c463684770b3e17cc19a801b023e00b45a7401b823e00b40038097030207c425f888717d100260078090800f161c00e80070026103c00e84bd018627ba003c52b097a103c2f28009003a27bc003806b05460e3c04584390bd202ac00184ab011e0ab40398055005e003c189801f0036059426480610f9a02e441040558006282400786fc801312f400e849b0a5619bc00485e90bca02ac00783b117d202f4048400780d617a4003404389920862003c0030156010c003801d097a134c24d85e5012a0ec41e1834f063e0d941ba84e902fe15ec3278ce719d60b9c6568cef1955012e0038161093600a2021c01d0012015200ec04f003a00b4021401d828e01ac01680c9097a162c00180770096185435d801d081e179404a82a301160f0c1b2837706e60e3c2d689470a5207b405d404b8192012c03b40558a5625ba027c00f0099012e289850f18ed00fe02680970a2201da01cc17d08fa0192014c1330c3604d403f81450052013c057403799920d2c58f4029834e06a40cd4025894e021a00ec5e9012d003e025800f00fa0074012803700720124004892117d62de40148ae316720c040a1403980fa00e40a382a3074e00ba01cc00f00fa000402c4025801e009401bc9c1073a0e94003883d00d20c841f9838707860d0a012c03700fa00946034037801e01f428c8517001200e45fa8147006d00e600c8c1e804b003c37d8025003a002403e8bef16fa00a40a58ae6805305842c480a2803b01f4001800f00122fb400c8c170a2e304400e808d00ba0a8c20785e5180a0e3c1d380b501a2004c572401d800601f40248b7b0292306200cc049007d003e03e8003001e006400e802d17d90076001801d07c6015466f4019812600b403e800f003200a40a3807917e900a601481e503c63402014c1a101410066016807d001e00a40648037166a006423b4029801e01f401c802908ee00645a14029801e01f4016802900f305c459a4029848a003c03e803919bd003e0168083001e00f40d1800a803318f42f989a903ba02fa007c083003200f40cf800f0052018c052847703da04ec31e865b024e05d40f340198106067400c80ad014e1654377888b05ad0066041819f001e0064052814f00f22b6c0b88aba8107020c05081e503c6335a041c02d010501e600383a700f2032c69040838a56020c04b409180060242062c0031755030600080768177000c39c8c6f133631b2021c003008502ce2e48598812f012c04b409980fa013200ec0090039005604c80148147000c0dd40a18146013204ec66f01d902460268c6e80ef01dc048402385fe008a048cbf1012231d404e803d0015027606d80b318fd02462958bf080ef01f463a40678306019a038c0770015010e0498c3280230044031800100090046002849b018202ac28d804300222b5c30a86b115b602ec16f803f15b217242b984db0aa208041d8809f013a01c4078858506262b4c20f89e6802302ac28d800501220042038c0910009004605d80ab0a36010c0028071090e194430082e50762023c106809f013a0a6c0508011028903060b081990ad502ee001803f1792146c002849b178615cc5d58d370b060014047820d01562f2c35985c90762027c07e887105222dec12389d0811f126c69b8531011d02a6348856880e30bfc1808bb880c7018c0258b8080c701f45d8403f8d1e0302014c0ab0085002e5cc80bb174a02ac5d3851508ee17cc111800b174201c4593400b804e02ac5d380bb174a14540018b9d0016003c25f8029110e2e6c19a859f173d002e1aa8411001601e45d1400b81562e9c0058ba1050e2e62005c4bf00062e7405d8ba501562e9c28a800b1746127401f8b9b0b0217f4681806280170af425f800b174600fc2c08354801702ec5d280ab174e14542fe8d03001604940a680c480c7266c56780a900c62c9a062cb9b01562e9c05d8ba50a2a000c2fe8b9f03a206ec567400b8156002a05dc003173a02ec56780ab174e0c945cc8519074a) (q (ReplayFast.packedGroup 4 0x31ca008c18500260ce400689c90022144c00d82d1062e19ec3018ce70d6e24d401a81090c5e0f7c0dc836f04ce09f41258667075e15ec03684f50ac9006e2898185067214741c8802107be1b1436386050be600d4317825904fa17ec0724011830a0ce400989c9001a11dc23180b1114a181c2f983910b6200d408480e504fa00443114013867200340c2801b003a00d430286c507be108c32981090c5e09f412d802b002616ca00ec01b0672003400e83df0d8a1b1c4ce85f3059a18bc17d8259003d00760d582670672007416682fb003f109403d401d86722674015401b830a0ce400682d10cf626743018ce70d6e00d4084862f07be09f40158267032e004e37a80118cca003c125400d8026061419c800d05a219ec3018ce700e900360088013067200341c783890762006c37982cc8037006c19c818505f6007436383df003e1814329862f047e062a00fc089006900760c2808480370ce40c2850f08de026c23140138026001c00788450101004e0068007001e328a008c01300220064003800f1941004e00882c9002600b40b080a28027004c19c80110032001c00d8653133a15dc01b401b8afe2c4a009c339030a0d2c17f867b0ab6339c02f40118132003404b8147001e31da006c249001a061419c862f0c9e194c32686090c0a) (ReplayFast.packedGroup 3 0x321c64281a306a604844ec84c9002a014200ec1a306a60102008c0110016006e2c4802c80230034008800f0bd23232008c00d000e00440078c86802300340088515001e011c5aa4011801e002c00680191915002e007800b009e00342c48c6c8017004402780490126001c005801b0a22025c2f28067076215ec34a83ac8037001c6718ce700ce15ea008c00d009e01dc24e800f18d900360068011001e2d62009c5af048a02ca008c00d0022003c0268b4e80230bf4008800d001e048442b8b2880230034003800f16b50036009802d0026003c008800d000e2ff40138581082202a40118b0e8027013c0078011000e))) (q (ReplayFast.packedGroup 2 0x12000c011000202ac0058005001a0064009849f001e0d4c0038003190e321407381210e021322009c011000202ac0078013002a143c29383b10bc900560068c8880270034645400180160044002800d000e1624000801500ae338c00e8d2d1752018c5dd8bc100262efa00ac00f094e001400380031752) (q (ReplayFast.packedGroup 1 0xc6488c8316ae005c6474005801e000400380031922320c5ab8c8f030a0ce4063885d071e1b1c1c585f30c5e17a420883e28003002c00880010b12) (ReplayFast.packedGroup 0 0x4004801b0002003c00280c5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21301 : (runProg 6 (evenMask 217) (s21301,get4 s21301 0) p21301).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h67 h70 h74 h75 h85 h89 h101 h105 h116 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s21301 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4819,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1360,Z5859,Z1360,Z1360⟩,⟨(R u101 Z2329 101),(R Z7442 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,Z3357⟩,⟨⟨(R u74 Z498 74),Z5263,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1577 32),Z6409,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2484 112),Z7632,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3641⟩,⟨⟨Z766,Z5444,Z766,Z766⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,Z2840,Z3880⟩,⟨⟨(R u21 Z1101 21),Z5597,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u112 Z2074 112),Z7079,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3099 u116 116),Z4418⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4863,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1426 32),(R Z6032 u70 70),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2359 48),(R Z7478 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3437⟩,⟨⟨Z565,Z5308,Z565,Z565⟩,⟨Z1624,Z6584,Z1624,Z1624⟩,⟨(R u113 Z2558 113),(R Z7725 u89 89),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3741⟩,⟨⟨Z894,Z5477,Z894,Z894⟩,⟨(R u101 Z1906 101),(R Z6873 u116 116),(R u101 Z1906 101),(R u101 Z1906 101)⟩,Z2959,Z4078⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z5671,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z7102,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,Z3141,Z4550⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5072,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u21 Z1480 21),Z6136,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2405 48),(R Z7513 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨Z634,Z5356,Z634,Z634⟩,⟨(R u96 Z1655 96),(R (R Z6720 u70 70) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z7788,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,Z3810⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5522,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1953 101),(R Z6943 u70 70),(R u101 Z1953 101),(R u101 Z1953 101)⟩,(R Z2997 u121 121),Z4234⟩,⟨⟨(R u32 Z1218 32),Z5731,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2227 105),Z7136,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3207,Z4710⟩⟩,⟨⟨⟨Z354,Z5183,Z354,Z354⟩,⟨(R u32 Z1532 32),Z6338,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2461 48),(R Z7555 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3572⟩,⟨⟨Z679,Z5417,Z679,Z679⟩,⟨Z1770,(R Z6782 u89 89),Z1770,Z1770⟩,Z2777,Z3855⟩,⟨⟨Z1018,Z5561,Z1018,Z1018⟩,⟨(R u101 Z2018 101),(R (R Z6991 u70 70) u89 89),(R u101 Z2018 101),(R u101 Z2018 101)⟩,Z3035,Z4342⟩,⟨⟨(R u9 Z1266 9),Z5773,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u48 Z2261 48),Z7406,(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4798⟩⟩⟩,⟨⟨⟨⟨Z159,Z4828,Z159,Z159⟩,⟨(R u75 Z1394 75),Z5868,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u105 Z2334 105),Z7448,(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3384⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5272,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1581 32),Z6440,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2506 113),(R Z7694 u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3649⟩,⟨⟨Z777,Z5455,Z777,Z777⟩,⟨Z1845,(R Z6829 u89 89),Z1845,Z1845⟩,(R (R Z2887 u116 116) u119 119),Z3978⟩,⟨⟨Z1114,Z5611,Z1114,Z1114⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z7084 u89 89),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,(R Z3104 u116 116),Z4490⟩⟩,⟨⟨⟨Z261,Z4903,Z261,Z261⟩,⟨(R u96 Z1440 96),(R Z6064 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2364 48),Z7486,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z5318,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1643 96),(R Z6664 u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2617 113),(R Z7732 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩,⟨⟨Z920,Z5484,Z920,Z920⟩,⟨(R u101 Z1913 101),(R (R Z6890 u70 70) u89 89),(R u101 Z1913 101),(R u101 Z1913 101)⟩,(R Z2971 u50 50),Z4130⟩,⟨⟨Z1191,Z5697,Z1191,Z1191⟩,⟨(R u74 Z2177 74),(R Z7118 u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R Z3156 u121 121),Z4578⟩⟩,⟨⟨⟨Z334,Z5101,Z334,Z334⟩,⟨(R u21 Z1486 21),Z6164,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2428 112),(R Z7520 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3512⟩,⟨⟨Z648,Z5375,Z648,Z648⟩,⟨Z1712,(R Z6726 u70 70),Z1712,Z1712⟩,⟨Z2750,(R Z7835 u116 116),Z2750,Z2750⟩,Z3818⟩,⟨⟨(R Z986 u67 67),Z5534,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨Z1962,(R (R Z6953 u70 70) u116 116),Z1962,Z1962⟩,Z3006,Z4274⟩,⟨⟨(R u96 Z1232 96),Z5745,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 (R u75 Z2231 75) 105),Z7143,(R u105 (R u75 Z2231 75) 105),(R u105 (R u75 Z2231 75) 105)⟩,(R u55 Z3222 55),Z4730⟩⟩,⟨⟨⟨Z360,Z5189,Z360,Z360⟩,⟨(R u96 Z1546 96),Z6351,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2472 112),Z7564,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3613⟩,⟨⟨(R Z697 u10 10),Z5423,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1796,Z6790,Z1796,Z1796⟩,Z2783,Z3861⟩,⟨⟨Z1036,Z5571,Z1036,Z1036⟩,⟨(R u48 Z2045 48),(R Z7006 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3047 u121 121),Z4362⟩,⟨⟨Z1307,Z5788,Z1307,Z1307⟩,⟨(R u112 Z2275 112),(R Z7412 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4803⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4839,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u75 Z1406 75),(R Z5879 u70 70),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u105 (R u101 Z2339 101) 105),(R Z7455 u116 116),(R u105 (R u101 Z2339 101) 105),(R u105 (R u101 Z2339 101) 105)⟩,Z3393⟩,⟨⟨(R u75 Z545 75),Z5288,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1601 96),(R Z6516 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2514 113),(R Z7700 u89 89),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3672⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5463,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1866,(R Z6836 u89 89),Z1866,Z1866⟩,(R u49 Z2898 49),Z3994⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5620,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z2153,Z7090,Z2153,Z2153⟩,Z3112,Z4518⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5007,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R Z6092 u70 70),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2378 112),Z7491,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3463⟩,⟨⟨(R u9 Z619 9),Z5331,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1647 96),Z6684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2647,(R Z7758 u116 116),Z2647,Z2647⟩,Z3767⟩,⟨⟨Z931,Z5498,Z931,Z931⟩,⟨(R u101 (R Z1922 u97 97) 101),(R Z6899 u70 70),(R u101 (R Z1922 u97 97) 101),(R u101 (R Z1922 u97 97) 101)⟩,Z2986,Z4154⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5708,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2189,(R Z7125 u89 89),Z2189,Z2189⟩,Z3176,Z4618⟩⟩,⟨⟨⟨Z341,Z5114,Z341,Z341⟩,⟨(R Z1516 u85 85),Z6300,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2432 112),Z7529,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3521⟩,⟨⟨Z659,Z5383,Z659,Z659⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6737 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2757 u50 50) u53 53),Z3825⟩,⟨⟨Z993,Z5540,Z993,Z993⟩,⟨(R u55 Z1994 55),(R (R Z6965 u70 70) u116 116),(R u55 Z1994 55),(R u55 Z1994 55)⟩,(R Z3020 u51 51),Z4302⟩,⟨⟨(R u96 Z1241 96),Z5751,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2247 48),Z7170,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3256,Z4768⟩⟩,⟨⟨⟨Z386,Z5211,Z386,Z386⟩,⟨(R u96 Z1556 96),Z6364,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2476 112),(R (R Z7582 u89 89) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3618⟩,⟨⟨Z738,Z5429,Z738,Z738⟩,⟨(R (R Z1813 u67 67) u97 97),Z6796,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,(R u55 Z2795 55),Z3869⟩,⟨⟨(R Z1040 u116 116),Z5581,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u112 Z2058 112),(R Z7030 u70 70),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3052,Z4382⟩,⟨⟨(R Z1333 u10 10),Z5815,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2285 112),Z7420,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3322,Z4811⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4854,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R Z6008 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2349 48),Z7460,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3399⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5303,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),(R Z6548 u116 116),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2554 113),(R (R Z7718 u89 89) u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3715⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5472,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),(R Z6850 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R u49 Z2911 49),Z4018⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z5652,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u105 Z2165 105),(R Z7096 u89 89),(R u105 Z2165 105),(R u105 Z2165 105)⟩,(R Z3127 u53 53),Z4534⟩⟩,⟨⟨⟨Z308,Z5058,Z308,Z308⟩,⟨(R u96 Z1457 96),Z6112,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2390 112),Z7498,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3493⟩,⟨⟨(R u9 Z625 9),Z5343,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1651 96),Z6712,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7767,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3774⟩,⟨⟨Z936,Z5508,Z936,Z936⟩,⟨Z1943,(R Z6936 u70 70),Z1943,Z1943⟩,(R Z2993 u121 121),Z4186⟩,⟨⟨(R u32 Z1209 32),Z5715,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 (R u75 Z2219 75) 105),(R Z7131 u116 116),(R u105 (R u75 Z2219 75) 105),(R u105 (R u75 Z2219 75) 105)⟩,Z3189,Z4682⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5146,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1522 32),Z6314,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2436 112),Z7536,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3559⟩,⟨⟨(R Z667 u73 73),Z5397,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6746,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2771,Z3847⟩,⟨⟨Z1014,Z5550,Z1014,Z1014⟩,⟨(R u101 Z2007 101),(R (R (R Z6986 u70 70) u89 89) u116 116),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3031,Z4326⟩,⟨⟨(R u96 Z1247 96),Z5759,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2254 48),(R Z7400 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3262 u119 119),Z4789⟩⟩,⟨⟨⟨Z404,Z5237,Z404,Z404⟩,⟨(R u96 Z1560 96),Z6392,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2480 112),(R Z7587 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3633⟩,⟨⟨(R Z749 u11 11),Z5436,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1818,Z6804,Z1818,Z1818⟩,(R u55 (R (R Z2808 u51 51) u53 53) 55),Z3875⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5588,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2067 112),Z7072,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3075,Z4398⟩,⟨⟨Z1351,Z5834,Z1351,Z1351⟩,⟨(R Z2319 u37 37),(R Z7435 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3335,Z4815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4822,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨(R u101 Z2330 101),(R Z7443 u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,Z3375⟩,⟨⟨(R u74 Z501 74),Z5264,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),Z6411,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2485 112),(R Z7688 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3642⟩,⟨⟨(R u75 Z767 75),Z5445,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1834,(R Z6812 u116 116),Z1834,Z1834⟩,(R u55 Z2841 55),Z3881⟩,⟨⟨(R u21 Z1102 21),Z5603,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u112 Z2076 112),Z7080,(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R Z3100 u116 116),Z4426⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4867,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1430 32),(R Z6042 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2360 48),Z7480,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5309,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1628 32),Z6592,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2574 u116 116),(R Z7726 u89 89),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3756⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5479,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1907 101),(R Z6886 u70 70),(R u101 Z1907 101),(R u101 Z1907 101)⟩,Z2962,Z4082⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z5673,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u105 Z2170 105),Z7104,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3147,Z4554⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5093,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u21 Z1483 21),(R Z6148 u116 116),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2407 48),(R (R Z7516 u89 89) u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3505⟩,⟨⟨(R u9 Z637 9),Z5362,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1656 96),(R Z6721 u70 70),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2734,Z7794,Z2734,Z2734⟩,Z3813⟩,⟨⟨Z967,Z5523,Z967,Z967⟩,⟨(R u101 Z1955 101),(R Z6945 u70 70),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z2998,Z4254⟩,⟨⟨(R u32 Z1219 32),Z5733,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 (R u75 Z2228 75) 105),(R Z7139 u116 116),(R u105 (R u75 Z2228 75) 105),(R u105 (R u75 Z2228 75) 105)⟩,Z3208,Z4714⟩⟩,⟨⟨⟨Z356,Z5184,Z356,Z356⟩,⟨(R u32 Z1533 32),Z6346,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2465 48),(R Z7556 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3578⟩,⟨⟨Z680,Z5420,Z680,Z680⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6783,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2780,Z3856⟩,⟨⟨Z1021,Z5562,Z1021,Z1021⟩,⟨Z2021,(R Z6996 u70 70),Z2021,Z2021⟩,Z3042,Z4346⟩,⟨⟨(R u9 Z1270 9),Z5778,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2269 112),Z7408,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u48 (R u32 Z3284 32) 48),Z4799⟩⟩⟩,⟨⟨⟨⟨Z160,Z4829,Z160,Z160⟩,⟨(R u75 Z1396 75),Z5870,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u101 Z2335 101),Z7450,(R u101 Z2335 101),(R u101 Z2335 101)⟩,Z3385⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5277,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1582 32),Z6444,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2507 113),(R Z7695 u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3651⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5456,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1848,(R Z6830 u89 89),Z1848,Z1848⟩,(R (R Z2891 u116 116) u119 119),Z3982⟩,⟨⟨Z1121,Z5614,Z1121,Z1121⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z7085,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,Z3105,Z4502⟩⟩,⟨⟨⟨Z262,Z4916,Z262,Z262⟩,⟨(R u96 Z1444 96),(R Z6068 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2375 112),Z7487,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3458⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z5320,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1644 96),(R Z6668 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2626 u116 116) u119 119),Z7738,(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z3763⟩,⟨⟨Z922,Z5487,Z922,Z922⟩,⟨(R u101 (R Z1918 u97 97) 101),(R Z6892 u70 70),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,Z2983,Z4134⟩,⟨⟨(R Z1195 u85 85),Z5704,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u74 Z2178 74),(R Z7119 u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,(R Z3157 u121 121),Z4586⟩⟩,⟨⟨⟨Z335,Z5104,Z335,Z335⟩,⟨Z1489,Z6168,Z1489,Z1489⟩,⟨(R u112 Z2429 112),(R Z7521 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3515⟩,⟨⟨Z653,Z5376,Z653,Z653⟩,⟨Z1723,Z6733,Z1723,Z1723⟩,⟨Z2754,Z7852,Z2754,Z2754⟩,Z3820⟩,⟨⟨(R Z988 u67 67),Z5536,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1967,(R Z6954 u70 70),Z1967,Z1967⟩,Z3009,Z4278⟩,⟨⟨(R u96 Z1235 96),Z5746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u75 Z2235 75),Z7144,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R u55 Z3226 55),Z4753⟩⟩,⟨⟨⟨Z377,Z5192,Z377,Z377⟩,⟨(R u96 Z1547 96),Z6361,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2473 112),Z7565,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩,⟨⟨(R u74 Z703 74),Z5424,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1797,Z6792,Z1797,Z1797⟩,Z2784,Z3862⟩,⟨⟨(R Z1037 u116 116),Z5577,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u48 Z2047 48),(R Z7008 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3048 u121 121),Z4366⟩,⟨⟨Z1312,Z5794,Z1312,Z1312⟩,⟨(R u112 Z2279 112),Z7413,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4804⟩⟩⟩,⟨⟨⟨⟨Z185,Z4840,Z185,Z185⟩,⟨(R Z1408 u89 89),(R Z5930 u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u105 Z2340 105),Z7456,(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3394⟩,⟨⟨(R u75 Z548 75),Z5291,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1602 96),(R Z6524 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2517 113),(R Z7702 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3675⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5464,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1867 u116 116),(R Z6837 u89 89),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u49 Z2902 49),Z4006⟩,⟨⟨(R Z1143 u85 85),Z5624,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R (R Z2159 u10 10) u41 41),Z7092,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3115,Z4522⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5028,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),(R Z6096 u70 70),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2385 112),Z7492,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3488⟩,⟨⟨Z621,Z5333,Z621,Z621⟩,⟨(R u96 Z1648 96),Z6688,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2648,Z7761,Z2648,Z2648⟩,Z3769⟩,⟨⟨(R Z932 u66 66),Z5501,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 (R Z1923 u97 97) 101),(R Z6932 u70 70),(R u101 (R Z1923 u97 97) 101),(R u101 (R Z1923 u97 97) 101)⟩,Z2988,Z4162⟩,⟨⟨(R Z1199 u119 119),Z5709,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z7126 u89 89),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,Z3181,Z4634⟩⟩,⟨⟨⟨Z346,Z5117,Z346,Z346⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6306 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 Z2433 112),Z7530,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3524⟩,⟨⟨Z664,Z5385,Z664,Z664⟩,⟨Z1749,Z6738,Z1749,Z1749⟩,(R (R Z2759 u50 50) u53 53),Z3828⟩,⟨⟨Z999,Z5541,Z999,Z999⟩,⟨(R u55 Z1996 55),(R Z6966 u70 70),(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R Z3021 u51 51),Z4306⟩,⟨⟨(R u96 Z1242 96),Z5752,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2248 48),Z7171,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3258 u119 119),Z4779⟩⟩,⟨⟨⟨(R Z400 u70 70),Z5217,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u96 Z1557 96),Z6368,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2477 112),(R Z7583 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3619⟩,⟨⟨Z739,Z5430,Z739,Z739⟩,⟨(R (R Z1814 u67 67) u97 97),Z6797,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,(R u55 Z2796 55),Z3872⟩,⟨⟨(R Z1041 u116 116),Z5582,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u112 Z2061 112),Z7068,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3054,Z4386⟩,⟨⟨(R u74 Z1347 74),Z5816,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2286 112),Z7421,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3328,Z4812⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4859,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1420 32),Z6012,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2350 48),(R Z7474 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3433⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5304,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1606 96),Z6552,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2555 113),(R (R Z7720 u89 89) u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5473,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u101 Z1899 101),(R Z6869 u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2946,Z4026⟩,⟨⟨(R Z1147 u70 70),Z5658,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z7097,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,(R Z3130 u53 53),Z4538⟩⟩,⟨⟨⟨Z309,Z5062,Z309,Z309⟩,⟨(R u96 Z1458 96),Z6116,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2399,Z7499,Z2399,Z2399⟩,Z3495⟩,⟨⟨Z628,Z5345,Z628,Z628⟩,⟨(R u96 Z1652 96),(R Z6713 u70 70),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7768,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3793⟩,⟨⟨Z941,Z5512,Z941,Z941⟩,⟨(R Z1948 u37 37),(R Z6937 u70 70),(R Z1948 u37 37),(R Z1948 u37 37)⟩,(R Z2994 u121 121),Z4198⟩,⟨⟨(R u32 Z1212 32),Z5716,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u75 Z2224 75),Z7132,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3193,Z4686⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5147,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1523 32),(R Z6326 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2437 112),Z7537,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3561⟩,⟨⟨(R Z669 u73 73),Z5398,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R Z1762 u66 66) u97 97),Z6747,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2774,Z3848⟩,⟨⟨Z1015,Z5552,Z1015,Z1015⟩,⟨Z2010,(R (R Z6987 u70 70) u89 89),Z2010,Z2010⟩,Z3032,Z4330⟩,⟨⟨(R u9 Z1257 9),Z5760,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2255 48),Z7401,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3264,Z4790⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5238,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1561 96),Z6396,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2481 112),(R Z7591 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3635⟩,⟨⟨(R u75 Z761 75),Z5439,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1820,Z6805,Z1820,Z1820⟩,(R u55 (R (R Z2809 u51 51) u53 53) 55),Z3876⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5589,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2070 112),Z7073,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3078,Z4406⟩,⟨⟨(R u74 Z1352 74),Z5836,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u105 (R u101 Z2326 101) 105),(R (R Z7438 u89 89) u116 116),(R u105 (R u101 Z2326 101) 105),(R u105 (R u101 Z2326 101) 105)⟩,Z3337,Z4816⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4825,Z141,Z141⟩,⟨Z1382,Z5864,Z1382,Z1382⟩,⟨Z2331,Z7444,Z2331,Z2331⟩,Z3378⟩,⟨⟨(R u74 Z504 74),Z5266,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1579 32),(R Z6428 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2487 112),(R (R Z7691 u89 89) u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3644⟩,⟨⟨(R u75 Z768 75),Z5447,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1843,Z6813,Z1843,Z1843⟩,(R u55 Z2844 55),Z3886⟩,⟨⟨(R u21 Z1105 21),Z5608,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u105 Z2110 105),Z7081,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3101,Z4438⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4875,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u32 Z1431 32),(R Z6062 u70 70),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2361 48),Z7481,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨(R Z590 u11 11),Z5312,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1629 32),Z6600,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2615 113),(R Z7730 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5480,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1911 101),(R Z6887 u70 70),(R u101 Z1911 101),(R u101 Z1911 101)⟩,Z2965,Z4122⟩,⟨⟨(R u55 Z1167 55),Z5679,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z7105,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,(R Z3152 u121 121),Z4562⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5097,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u21 Z1484 21),Z6152,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2408 48),(R Z7517 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3506⟩,⟨⟨Z646,Z5368,Z646,Z646⟩,⟨(R u96 Z1657 96),(R Z6722 u70 70),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,Z7795,Z2748,Z2748⟩,Z3816⟩,⟨⟨(R Z983 u67 67),Z5525,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u101 Z1956 101),(R (R Z6948 u70 70) u89 89),(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z2999,Z4258⟩,⟨⟨(R u32 Z1221 32),Z5743,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2229 105),Z7140,(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3210,Z4718⟩⟩,⟨⟨⟨Z357,Z5185,Z357,Z357⟩,⟨(R u32 Z1534 32),Z6348,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2469 48),Z7558,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3589⟩,⟨⟨(R Z694 u10 10),Z5421,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6784,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2781,Z3859⟩,⟨⟨Z1023,Z5563,Z1023,Z1023⟩,⟨(R Z2028 u119 119),(R (R Z7003 u70 70) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,Z3044,Z4350⟩,⟨⟨(R u9 Z1273 9),Z5785,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨(R u112 Z2273 112),Z7409,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u112 (R u96 Z3300 96) 112),Z4801⟩⟩⟩,⟨⟨⟨⟨Z161,Z4831,Z161,Z161⟩,⟨(R u75 Z1403 75),Z5871,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2337,Z7451,Z2337,Z2337⟩,Z3388⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5280,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1599 96),Z6448,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2510 113),(R Z7696 u89 89),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3656⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5459,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1857,(R (R Z6833 u89 89) u116 116),Z1857,Z1857⟩,(R Z2892 u116 116),Z3986⟩,⟨⟨Z1134,Z5616,Z1134,Z1134⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z7086,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3108,Z4510⟩⟩,⟨⟨⟨Z263,Z4932,Z263,Z263⟩,⟨(R u96 Z1445 96),(R (R Z6080 u70 70) u116 116),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2376 112),Z7488,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3460⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5326,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1645 96),(R Z6672 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2645,Z7739,Z2645,Z2645⟩,Z3764⟩,⟨⟨Z924,Z5491,Z924,Z924⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z6895 u70 70) u116 116),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,Z2984,Z4146⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5706,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u74 Z2180 74),(R (R Z7122 u89 89) u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3158,Z4606⟩⟩,⟨⟨⟨Z336,Z5107,Z336,Z336⟩,⟨(R (R Z1513 u85 85) u89 89),Z6294,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2430 112),(R Z7525 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3517⟩,⟨⟨Z654,Z5381,Z654,Z654⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6734,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R (R Z2755 u50 50) u53 53),Z3821⟩,⟨⟨Z989,Z5537,Z989,Z989⟩,⟨(R Z1976 u70 70),(R Z6958 u70 70),(R Z1976 u70 70),(R Z1976 u70 70)⟩,Z3011,Z4282⟩,⟨⟨(R u96 Z1236 96),Z5748,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2242,Z7165,Z2242,Z2242⟩,Z3234,Z4758⟩⟩,⟨⟨⟨Z378,Z5203,Z378,Z378⟩,⟨(R u96 Z1548 96),Z6362,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2474 112),(R Z7578 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩,⟨⟨(R Z721 u70 70),Z5426,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1799,Z6793,Z1799,Z1799⟩,Z2785,Z3866⟩,⟨⟨(R Z1038 u116 116),Z5579,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u48 Z2048 48),(R (R Z7022 u70 70) u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3049 u121 121),Z4370⟩,⟨⟨Z1316,Z5801,Z1316,Z1316⟩,⟨(R u112 Z2280 112),Z7414,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3318,Z4806⟩⟩⟩,⟨⟨⟨⟨Z186,Z4842,Z186,Z186⟩,⟨(R u32 Z1414 32),(R Z5956 u70 70),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u101 Z2341 101),Z7458,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3395⟩,⟨⟨(R u75 Z557 75),Z5293,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1603 96),(R Z6528 u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u121 121),(R Z7703 u89 89),(R (R u113 (R Z2521 u97 97) 113) u121 121),(R (R u113 (R Z2521 u97 97) 113) u121 121)⟩,Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5466,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1868 u116 116),(R Z6838 u89 89),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u49 Z2904 49),Z4010⟩,⟨⟨(R (R Z1144 u70 70) u85 85),Z5637,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R Z2162 u10 10),Z7093,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3118,Z4526⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5053,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R Z6100 u70 70),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2386 112),(R Z7495 u116 116),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3489⟩,⟨⟨Z622,Z5339,Z622,Z622⟩,⟨(R u96 Z1649 96),Z6704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7762,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R Z933 u66 66),Z5505,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨Z1924,(R Z6933 u70 70),Z1924,Z1924⟩,Z2989,Z4170⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5713,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u105 Z2217 105),(R Z7127 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3182,Z4646⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5137,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6308 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2434 112),(R Z7533 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3525⟩,⟨⟨(R Z665 u73 73),Z5389,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1750,Z6739,Z1750,Z1750⟩,Z2762,Z3830⟩,⟨⟨Z1005,Z5543,Z1005,Z1005⟩,⟨(R u55 Z1997 55),(R (R Z6982 u70 70) u89 89),(R u55 Z1997 55),(R u55 Z1997 55)⟩,(R Z3023 u51 51),Z4310⟩,⟨⟨(R u96 Z1244 96),Z5754,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2249 48),Z7172,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3260,Z4780⟩⟩,⟨⟨⟨(R Z401 u70 70),Z5227,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u96 Z1558 96),(R Z6380 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2478 112),(R Z7585 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩,⟨⟨(R Z746 u11 11),Z5431,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6800 u116 116),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,(R u55 Z2797 55),Z3873⟩,⟨⟨(R u21 Z1044 21),Z5585,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u112 Z2064 112),Z7069,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3066,Z4390⟩,⟨⟨Z1348,Z5832,Z1348,Z1348⟩,⟨(R u112 Z2287 112),Z7422,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3331,Z4813⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4861,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1424 32),Z6020,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2351 48),(R Z7476 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3434⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5305,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1607 96),Z6560,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2556 113),(R (R Z7721 u89 89) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3724⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5475,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u101 Z1900 101),(R Z6871 u116 116),(R u101 Z1900 101),(R u101 Z1900 101)⟩,Z2952,Z4030⟩,⟨⟨Z1148,Z5662,Z1148,Z1148⟩,⟨(R u105 Z2167 105),Z7098,(R u105 Z2167 105),(R u105 Z2167 105)⟩,(R Z3131 u53 53),Z4542⟩⟩,⟨⟨⟨Z310,Z5068,Z310,Z310⟩,⟨Z1466,Z6120,Z1466,Z1466⟩,⟨Z2401,Z7500,Z2401,Z2401⟩,Z3496⟩,⟨⟨(R u9 Z630 9),Z5353,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1653 96),(R Z6717 u70 70),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2712 113),(R Z7784 u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3794⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5514,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1950,(R (R Z6940 u70 70) u116 116),Z1950,Z1950⟩,(R Z2995 u121 121),Z4210⟩,⟨⟨(R u32 Z1215 32),Z5720,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2225 75),Z7134,(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3201,Z4690⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5160,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1530 32),Z6330,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2456 48),Z7538,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3564⟩,⟨⟨(R Z670 u73 73),Z5402,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6779,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2775,Z3852⟩,⟨⟨Z1016,Z5557,Z1016,Z1016⟩,⟨(R u101 Z2014 101),(R (R Z6989 u70 70) u89 89),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3033,Z4334⟩,⟨⟨(R u9 Z1260 9),Z5764,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2259 48),Z7402,(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4791⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5242,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1574 32),Z6398,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2482 112),(R Z7621 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3637⟩,⟨⟨(R u75 Z762 75),Z5440,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1821,(R Z6807 u89 89),Z1821,Z1821⟩,(R u55 (R (R Z2810 u51 51) u53 53) 55),Z3878⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5591,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u112 Z2071 112),(R Z7076 u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3081,Z4410⟩,⟨⟨(R u74 Z1353 74),Z5837,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u105 Z2327 105),(R Z7439 u89 89),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3339,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z4826,Z158,Z158⟩,⟨(R Z1385 u11 11),Z5865,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u105 (R u101 Z2332 101) 105),(R Z7447 u116 116),(R u105 (R u101 Z2332 101) 105),(R u105 (R u101 Z2332 101) 105)⟩,Z3380⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5267,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1580 32),Z6432,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R Z7692 u89 89),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,Z3645⟩,⟨⟨Z774,Z5453,Z774,Z774⟩,⟨Z1844,Z6815,Z1844,Z1844⟩,Z2866,Z3974⟩,⟨⟨Z1112,Z5610,Z1112,Z1112⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z7082,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,(R Z3103 u116 116),Z4466⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4900,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u32 Z1432 32),(R Z6063 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2363 48),Z7482,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3454⟩,⟨⟨(R Z591 u10 10),Z5317,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),(R Z6656 u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2616 113),(R Z7731 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5483,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u101 Z1912 101),(R Z6888 u70 70),(R u101 Z1912 101),(R u101 Z1912 101)⟩,(R Z2970 u50 50),Z4126⟩,⟨⟨Z1180,Z5692,Z1180,Z1180⟩,⟨(R u105 (R u74 Z2172 74) 105),Z7106,(R u105 (R u74 Z2172 74) 105),(R u105 (R u74 Z2172 74) 105)⟩,(R Z3153 u121 121),Z4574⟩⟩,⟨⟨⟨Z328,Z5100,Z328,Z328⟩,⟨Z1485,Z6160,Z1485,Z1485⟩,⟨(R u48 Z2411 48),(R Z7519 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3510⟩,⟨⟨Z647,Z5373,Z647,Z647⟩,⟨(R u96 Z1658 96),(R (R Z6725 u70 70) u116 116),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R Z7834 u116 116),Z2749,Z2749⟩,Z3817⟩,⟨⟨(R Z985 u67 67),Z5531,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u101 Z1958 101),(R Z6950 u70 70),(R u101 Z1958 101),(R u101 Z1958 101)⟩,Z3005,Z4270⟩,⟨⟨(R u96 Z1229 96),Z5744,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 (R u75 Z2230 75) 105),Z7142,(R u105 (R u75 Z2230 75) 105),(R u105 (R u75 Z2230 75) 105)⟩,Z3211,Z4726⟩⟩,⟨⟨⟨Z359,Z5186,Z359,Z359⟩,⟨(R u32 Z1535 32),Z6349,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2471 48),Z7560,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3595⟩,⟨⟨Z695,Z5422,Z695,Z695⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6787 u116 116),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,Z2782,Z3860⟩,⟨⟨Z1029,Z5564,Z1029,Z1029⟩,⟨(R u48 Z2041 48),(R Z7004 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3046 u121 121),Z4354⟩,⟨⟨(R Z1276 u17 17),Z5787,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2274 112),Z7410,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u112 (R u96 Z3306 96) 112),Z4802⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4837,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u75 Z1405 75),Z5872,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u105 (R u101 Z2338 101) 105),Z7452,(R u105 (R u101 Z2338 101) 105),(R u105 (R u101 Z2338 101) 105)⟩,Z3392⟩,⟨⟨(R u75 Z544 75),Z5287,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1600 96),(R (R Z6512 u89 89) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u113 Z2511 113),(R (R Z7699 u89 89) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5462,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1865 u116 116),(R Z6834 u89 89),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u49 Z2895 49),Z3990⟩,⟨⟨Z1139,Z5618,Z1139,Z1139⟩,⟨Z2136,(R Z7089 u116 116),Z2136,Z2136⟩,Z3109,Z4514⟩⟩,⟨⟨⟨Z267,Z5001,Z267,Z267⟩,⟨(R u96 Z1446 96),(R Z6084 u70 70),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2377 112),(R Z7490 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3462⟩,⟨⟨Z618,Z5328,Z618,Z618⟩,⟨(R u96 Z1646 96),Z6680,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2646,(R Z7757 u116 116),Z2646,Z2646⟩,Z3765⟩,⟨⟨(R Z930 u66 66),Z5492,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 (R Z1920 u97 97) 101),(R Z6896 u70 70),(R u101 (R Z1920 u97 97) 101),(R u101 (R Z1920 u97 97) 101)⟩,Z2985,Z4150⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5707,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u74 Z2182 74),(R Z7123 u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3163,Z4614⟩⟩,⟨⟨⟨Z340,Z5111,Z340,Z340⟩,⟨(R (R Z1514 u85 85) u89 89),Z6298,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2431 112),Z7528,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3519⟩,⟨⟨Z658,Z5382,Z658,Z658⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6735,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2756 u50 50) u53 53),Z3823⟩,⟨⟨Z992,Z5538,Z992,Z992⟩,⟨Z1977,(R (R Z6960 u70 70) u89 89),Z1977,Z1977⟩,Z3018,Z4298⟩,⟨⟨(R u96 Z1238 96),Z5749,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2243 48),Z7166,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3249,Z4767⟩⟩,⟨⟨⟨Z379,Z5208,Z379,Z379⟩,⟨(R u96 Z1549 96),Z6363,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2475 112),(R Z7579 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩,⟨⟨Z724,Z5427,Z724,Z724⟩,⟨Z1808,(R Z6795 u89 89),Z1808,Z1808⟩,Z2786,Z3868⟩,⟨⟨(R Z1039 u116 116),Z5580,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u48 Z2050 48),(R Z7028 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3051 u121 121),Z4378⟩,⟨⟨Z1329,Z5813,Z1329,Z1329⟩,⟨(R u112 Z2281 112),(R Z7417 u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3320,Z4808⟩⟩⟩,⟨⟨⟨⟨Z187,Z4848,Z187,Z187⟩,⟨(R u32 Z1418 32),Z5970,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2348,Z7459,Z2348,Z2348⟩,Z3397⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5298,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),(R Z6532 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2553 113),(R Z7704 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3710⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5467,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1869 u116 116),(R Z6842 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u49 Z2908 49),Z4014⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5649,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u105 Z2164 105),Z7094,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3121,Z4530⟩⟩,⟨⟨⟨Z300,Z5056,Z300,Z300⟩,⟨(R u96 Z1456 96),Z6110,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2387 112),Z7496,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3491⟩,⟨⟨(R u9 Z624 9),Z5342,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1650 96),Z6708,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7766,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3773⟩,⟨⟨(R Z934 u66 66),Z5506,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1937,(R (R Z6935 u70 70) u89 89),Z1937,Z1937⟩,Z2991,Z4182⟩,⟨⟨Z1201,Z5714,Z1201,Z1201⟩,⟨(R u105 Z2218 105),Z7128,(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3184,Z4650⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5143,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1519,Z6310,Z1519,Z1519⟩,⟨(R u112 Z2435 112),Z7534,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3528⟩,⟨⟨(R Z666 u73 73),Z5390,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6742 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2764,Z3832⟩,⟨⟨Z1010,Z5547,Z1010,Z1010⟩,⟨(R u101 Z2004 101),(R (R Z6983 u70 70) u89 89),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3030,Z4314⟩,⟨⟨(R u96 Z1245 96),Z5757,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2253 48),Z7398,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R Z3261 u119 119),Z4785⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5231,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1559 96),Z6384,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2479 112),(R Z7586 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3632⟩,⟨⟨Z748,Z5434,Z748,Z748⟩,⟨(R (R Z1817 u67 67) u97 97),Z6801,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R u55 Z2807 55),Z3874⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5586,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R u112 Z2065 112),(R Z7071 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3067,Z4394⟩,⟨⟨(R u74 Z1350 74),Z5833,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2295,(R Z7434 u89 89),Z2295,Z2295⟩,Z3333,Z4814⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4862,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1425 32),Z6024,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2352 48),(R Z7477 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3436⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5306,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1608 96),Z6568,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2557 113),(R (R Z7722 u89 89) u116 116),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3735⟩,⟨⟨Z883,Z5476,Z883,Z883⟩,⟨(R u101 Z1901 101),(R Z6872 u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2958,Z4058⟩,⟨⟨(R u21 Z1160 21),Z5663,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u105 Z2168 105),(R Z7101 u116 116),(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3133,Z4546⟩⟩,⟨⟨⟨Z320,Z5069,Z320,Z320⟩,⟨(R u21 Z1474 21),Z6132,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u48 Z2402 48),(R Z7512 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3498⟩,⟨⟨(R u9 Z631 9),Z5354,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1654 96),(R Z6718 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 (R u101 Z2713 101) 113),(R Z7785 u116 116),(R u113 (R u101 Z2713 101) 113),(R u113 (R u101 Z2713 101) 113)⟩,Z3799⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5520,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 Z1951 101),(R Z6941 u70 70),(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R Z2996 u121 121),Z4218⟩,⟨⟨(R u32 Z1216 32),Z5728,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u105 Z2226 105),Z7135,(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3205,Z4702⟩⟩,⟨⟨⟨Z353,Z5164,Z353,Z353⟩,⟨(R u32 Z1531 32),Z6332,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2457 48),(R Z7552 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3566⟩,⟨⟨Z671,Z5414,Z671,Z671⟩,⟨Z1765,Z6780,Z1765,Z1765⟩,Z2776,Z3854⟩,⟨⟨Z1017,Z5558,Z1017,Z1017⟩,⟨(R u101 Z2016 101),(R (R Z6990 u70 70) u89 89),(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3034,Z4338⟩,⟨⟨(R u9 Z1264 9),Z5767,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u48 Z2260 48),(R Z7405 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4792⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5253,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1575 32),Z6400,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2483 112),Z7631,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3639⟩,⟨⟨(R u75 Z763 75),Z5441,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1822,Z6808,Z1822,Z1822⟩,(R u55 (R (R Z2813 u51 51) u53 53) 55),Z3879⟩,⟨⟨Z1095,Z5592,Z1095,Z1095⟩,⟨(R u112 Z2073 112),Z7077,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3094,Z4414⟩,⟨⟨(R Z1355 u89 89),Z5849,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2328 105),(R Z7441 u89 89),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3352,Z4818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21301 ok21301)
