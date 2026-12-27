import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33389 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 1126007667169984538) (lf 57349)) (node (lf 11068532865974057410572) (lf 7600842268271616311320) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 42336231399437) (lf 88520619261960) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500509225) (lf 8707610877302113878028) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293049483) (lf 927831143637172248) (lf 108862791794726) (lf 95118293049483)) (node (lf 103366442524820) (lf 9372080982320913285148) (lf 103366442524820) (lf 103366442524820)) (node (lf 14027448525) (lf 10804936730) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955257345633878072) (lf 7453232281387094294542) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 117110136316053) (lf 981879287706239020) (lf 137452510462026) (lf 117110136316053)) (node (lf 4094124061) (lf 8043618178033072422952) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1108000967859552338) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 135249863295012) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853224596) (lf 1144027565989544014) (lf 111058459885642) (lf 990895282853224596)) (node (lf 1614019) (lf 9372080996614564446262) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 747672312719130632) (lf 1826911) (lf 1826911)) (node (lf 3277107) (lf 108861718052886) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 91262820859940) (lf 1543577607)) (node (lf 11879702671) (lf 9298086838244058185752) (lf 11879702671) (lf 11879702671)) (node (lf 130306155323589) (lf 141296639705100) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399366828) (lf 1125976880844259340) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 43432789794823) (lf 900809546141335580) (lf 882796793409601574) (lf 43432789794823)) (node (lf 135802102669479) (lf 6862972508620426952734) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698586323) (lf 6979616801) (lf 14698586323) (lf 14698586323)) (node (lf 140204713140411) (lf 909805195020877838) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 12282175639) (lf 900818892459933748) (lf 945863679390810162) (lf 12282175639)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 16711884953) (lf 630578721601978376) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 1212532) (lf 3375377) (lf 3375377))) (node (node (lf 855771900802154638) (lf 1144052854756982908) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 954875284611965122) (lf 9372062984415078187066) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587295) (lf 1125974681821003784) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 882787998121885718) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 16509747236) (lf 40134926082057)) (node (lf 7583703057) (lf 6420223628153316507676) (lf 7583703057) (lf 7583703057)) (node (lf 43435743043599) (lf 1157532865903755278) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279994892218925104) (lf 747678911533727758) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9346855575561) (lf 900809546275553310) (lf 1107976775717945382) (lf 9346855575561)) (node (lf 8120639541) (lf 8043618172535514284062) (lf 8120639541) (lf 8120639541)) (node (lf 121510330785989) (lf 13557309514) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672121417788) (lf 909805197839646734) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119307280490633) (lf 1080963977066709046) (lf 7785480242) (lf 119307280490633)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 81372987555848) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 107762072584260) (lf 3244315) (lf 3244315))) (node (node (lf 1315079681447624741) (lf 9372026932528314974224) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 9372062994310682837068) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 78074720927756) (lf 1810649) (lf 1810649)) (node (lf 3162443) (lf 294938) (lf 3162443) (lf 3162443)))) (node (node (node (lf 5033287691) (lf 981874338628845584) (lf 111057654333476) (lf 5033287691)) (node (lf 168229171806259) (lf 7822257242551085383708) (lf 168229171806259) (lf 168229171806259)) (node (lf 14966972615) (lf 111061480144970) (lf 14966972615) (lf 14966972615)) (node (lf 8523817079) (lf 78072305106958) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674566190327676371080) (lf 918826693899681832) (lf 129755526299716) (lf 7674566190327676371080)) (node (lf 33539064487963) (lf 9298113863140357341214) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967005383) (lf 1157533969039278148) (lf 14967005383) (lf 14967005383)) (node (lf 17114783967) (lf 1107967981638303766) (lf 17114783967) (lf 17114783967))) (node (node (lf 10404369013426501156891) (lf 981894680869027912) (lf 1126007667170279492) (lf 10404369013426501156891)) (node (lf 1564861) (lf 8855392017465150701620) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 74773770223624) (lf 8389369941) (lf 8389369941)) (node (lf 3260709) (lf 909809593067274262) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241161) (lf 7822131139562495524888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 9298276025712291807322) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 76968230076428) (lf 15906676933) (lf 15906676933)) (node (lf 3293523) (lf 13288128538) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335435) (lf 3277173) (lf 1107994367903711258) (lf 1335435)) (node (lf 130304812884109) (lf 7379517368183718068248) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 10805641224) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 111060070252556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112710479126669) (lf 1080953530968047640) (lf 129753513033766) (lf 112710479126669)) (node (lf 65424767508503) (lf 6862945487022662680606) (lf 65424767508503) (lf 65424767508503)) (node (lf 14027432137) (lf 115459526115354) (lf 14027432137) (lf 14027432137)) (node (lf 1153058410315055288) (lf 9076545759876487626766) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 954862087250813074) (lf 810743601377476654) (lf 135254024044626) (lf 954862087250813074)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 8120901705) (lf 141303753916520) (lf 8120901705) (lf 8120901705)) (node (lf 3326211) (lf 882796796362391590) (lf 3326211) (lf 3326211))) (node (node (lf 17044242358287) (lf 1135023665269669972) (lf 1108000964973756498) (lf 17044242358287)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 107761266884616) (lf 8523604047) (lf 8523604047)) (node (lf 3391797) (lf 10067279894) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 1062940778772611108) (lf 2617368583)) (node (lf 12819226767) (lf 6346391615862070296604) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 891801246301208588) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114734799) (lf 882782500563746828) (lf 17114734799) (lf 17114734799))) (node (node (lf 81605370723245044522893318) (lf 981874339434151964) (lf 891803992664358950) (lf 81605370723245044522893318)) (node (lf 855785096552431766) (lf 7379508364282998194206) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 8929206032956583854226) (lf 11141390374) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1144052860663513306) (lf 1107963581577969678) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 819742003801809042) (lf 981883685752750132) (lf 945864778902454322) (lf 819742003801809042)) (node (lf 4228341807) (lf 7527109346167288709164) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905947) (lf 5534662808028219293704) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490065) (lf 108861583835186) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843072142) (lf 8043483056850111528976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 761945) (lf 909801898499457032) (lf 761945) (lf 761945)) (node (lf 3178821) (lf 9076689879462610255894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 110511187435657) (lf 734173610343907344) (lf 6979731492) (lf 110511187435657)) (node (lf 11879702673) (lf 6862963500321660567580) (lf 11879702673) (lf 11879702673)) (node (lf 12322848423588720623630) (lf 141296774479886) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1153054011597390000) (lf 945837295138390030) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 82209907356971112272592904) (lf 954852741804097566) (lf 13288128562) (lf 82209907356971112272592904)) (node (lf 12416639157) (lf 9371783745845017919518) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 17248698450) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153060609606779068) (lf 9076743918260092289038) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7969822190145161576584) (lf 900822190994817082) (lf 137447141703730) (lf 7969822190145161576584)) (node (lf 12819226783) (lf 9371765743541136310324) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 882786899952435208) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375389) (lf 1107996568940625994) (lf 3375389) (lf 3375389))) (node (node (lf 1368103) (lf 6862891440528599253016) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9372026966613175435342) (lf 114912455614661) (lf 114912455614661)) (node (lf 1777873) (lf 9076437672385918910476) (lf 1777873) (lf 1777873)) (node (lf 3342667) (lf 6979616794) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 734172511369134104) (lf 115455700910116) (lf 13624270987)) (node (lf 33538661834789) (lf 9297996768450533867548) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 9933168756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204444672183) (lf 9529753614) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10134659219) (lf 1080956280485314600) (lf 111063962566726) (lf 10134659219)) (node (lf 67623924949019) (lf 9371927861033094037534) (lf 67623924949019) (lf 67623924949019)) (node (lf 14161600663) (lf 909835987185123398) (lf 14161600663) (lf 14161600663)) (node (lf 1056895) (lf 129752305074202) (lf 1056895) (lf 1056895))) (node (node (lf 33537051025421) (lf 1135017068199903304) (lf 9224480030123436720196) (lf 33537051025421)) (node (lf 2105535) (lf 9298140896832749518900) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 882780298319003656) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 1107967979624366102) (lf 3391789) (lf 3391789))) (node (node (lf 89464347826477860678582280) (lf 9297870665461944008728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486237360156401674) (lf 9372081028500401651824) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 860199) (lf 945832893064888332) (lf 860199) (lf 860199)) (node (lf 3359067) (lf 15838576666) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106663500726410) (lf 3375481) (lf 115455700910106) (lf 106663500726410)) (node (lf 1062952877965025420) (lf 8043618169236979400728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130306155323595) (lf 909815644542287880) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091597) (lf 9396191244) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095555379338) (lf 734173611149213724) (lf 882796790993535014) (lf 918820095555379338)) (node (lf 30239992635415) (lf 9150341752166807830558) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027399313) (lf 17247928346) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 111060204470286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30238650343447) (lf 918829992434565166) (lf 16509747304) (lf 30238650343447)) (node (lf 12685107381) (lf 9371864816135868874792) (lf 12685107381) (lf 12685107381)) (node (lf 1777865) (lf 1157562559697469558) (lf 1777865) (lf 1777865)) (node (lf 3482023) (lf 1107976777731325990) (lf 3482023) (lf 3482023))) (node (node (lf 52228882915343) (lf 1135026963804553306) (lf 135247850012776) (lf 52228882915343)) (node (lf 1459212463857270853) (lf 9298113878533520130106) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 9127657480) (lf 14967070927) (lf 14967070927)) (node (lf 3506487) (lf 945838390623223830) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3473789) (lf 409636) (lf 1122313)) (node (lf 3288719401) (lf 6862900449926877265948) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 141296640360460) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17047617742) (lf 909804098328018956) (lf 17047617742) (lf 17047617742))) (node (node (lf 113811198713999) (lf 1134996726765027356) (lf 909818391979180070) (lf 113811198713999)) (node (lf 1107989974220062870) (lf 9297969747952281223198) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51132995625029) (lf 909818394999078950) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144052310303523002) (lf 882783600075374606) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 10330573028833030774806) (lf 1144013272338382900) (lf 945866977925742642) (lf 10330573028833030774806)) (node (lf 4228309023) (lf 9371864818334892130348) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 78074452492296) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 129752305074226) (lf 3293463) (lf 3293463))) (node (node (lf 270361) (lf 6862900443329807499280) (lf 270361) (lf 270361)) (node (lf 113263121064130) (lf 9371927884122838220872) (lf 113263121064130) (lf 113263121064130)) (node (lf 1056857) (lf 1062924286098735112) (lf 1056857) (lf 1056857)) (node (lf 3342661) (lf 945838392099880982) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109961364504713) (lf 810737552788455440) (lf 945863679390810148) (lf 109961364504713)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 14027448519) (lf 10805739546) (lf 14027448519) (lf 14027448519)) (node (lf 68727597867093) (lf 82472901722126) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 1134996726899245086) (lf 15838576690) (lf 79724190736521)) (node (lf 12416622761) (lf 7822338308443889827870) (lf 12416622761) (lf 12416622761)) (node (lf 990909030104334484) (lf 1319028) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 14093889002893577470014) (lf 1125977980356329486) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 32437539397643) (lf 981886984287633466) (lf 909834883848290372) (lf 32437539397643)) (node (lf 516153) (lf 9297996781644673400884) (lf 516153) (lf 516153)) (node (lf 1126020867820241098) (lf 675614713312362504) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3490077) (lf 135249863295080) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 6346391613663047041048) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455598217) (lf 9298140914424935563348) (lf 114912455598217) (lf 114912455598217)) (node (lf 1712289) (lf 9933258764) (lf 1712289) (lf 1712289)) (node (lf 3490125) (lf 11140382746) (lf 3490125) (lf 3490125)))) (node (node (node (lf 24740957921293) (lf 774708756306296856) (lf 7785480228) (lf 24740957921293)) (node (lf 64325524299813) (lf 9371864809538799108124) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 17248206870) (lf 7583965263) (lf 7583965263)) (node (lf 17114783927) (lf 909805195020763150) (lf 17114783927) (lf 17114783927))) (node (node (lf 86321931657363) (lf 783720904101576748) (lf 13288505414) (lf 86321931657363)) (node (lf 137451705696443) (lf 6641611585233067819048) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577716375) (lf 141300532576326) (lf 16577716375) (lf 16577716375)) (node (lf 2105599) (lf 9932521508) (lf 2105599) (lf 2105599))) (node (node (lf 10478164998020239958042) (lf 1080976071694614604) (lf 945864780378947654) (lf 10478164998020239958042)) (node (lf 2105533) (lf 9298276004821570879540) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 91268592222216) (lf 14832853149) (lf 14832853149)) (node (lf 3522861) (lf 7231871356900223533078) (lf 3522861) (lf 3522861))) (node (node (lf 101166882300070) (lf 7379454317788934766616) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410416439435) (lf 17247830049) (lf 120410416439435) (lf 120410416439435)) (node (lf 8121098345) (lf 909804095509135372) (lf 8121098345) (lf 8121098345)) (node (lf 3408225) (lf 6979731482) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 2483134469) (lf 3473785) (lf 7785480218) (lf 2483134469)) (node (lf 11142112670088899641358) (lf 9371864807339775852568) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 141297177427980) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 909804095509250060) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 783715955829489692) (lf 1107976775717503014) (lf 1171471)) (node (lf 65424633159703) (lf 8043555122140730982430) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 2105380) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702428837122097210) (lf 9530408974) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1252030385236402182) (lf 1116988376039227438) (lf 16509747316) (lf 1252030385236402182)) (node (lf 12685058221) (lf 9371927866530652176424) (lf 12685058221) (lf 12685058221)) (node (lf 16711885013) (lf 76974940848136) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 13557203018) (lf 3178761) (lf 3178761))) (node (node (lf 52231030431759) (lf 1144046257687216240) (lf 52231030431759) (lf 52231030431759)) (node (lf 1459212463857246212) (lf 9371927876426256826426) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 2089183) (lf 882780298319118344) (lf 2089183) (lf 2089183)) (node (lf 3350935) (lf 1125982378402398230) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338245) (lf 3383707) (lf 14093533220) (lf 40133315338245)) (node (lf 3288702993) (lf 8855148809891132719132) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 747686058359308302) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1974385) (lf 1062926485658894348) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414786698) (lf 810737553727979550) (lf 9076743931454231822374) (lf 927837190414786698)) (node (lf 3825655833) (lf 9150404802561591132190) (lf 3825655833) (lf 3825655833)) (node (lf 12544308438262711230546) (lf 2105394) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727732084797) (lf 891790799330131982) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101715094462613) (lf 927841589735833654) (lf 1126010965704917042) (lf 101715094462613)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357895706) (lf 7748272096877392019464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3473689) (lf 909834886801080388) (lf 3473689) (lf 3473689))) (node (node (lf 1319065) (lf 9297933711458680799248) (lf 1319065) (lf 1319065)) (node (lf 57729259987013) (lf 9371900864724097204300) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827033) (lf 9224479997138087886856) (lf 1827033) (lf 1827033)) (node (lf 3424585) (lf 1107967979624923158) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006739467) (lf 900827137522073616) (lf 909835981346619428) (lf 1006739467)) (node (lf 32439284441139) (lf 8043600157037493141532) (lf 32439284441139) (lf 32439284441139)) (node (lf 13893198023) (lf 1319060) (lf 13893198023) (lf 13893198023)) (node (lf 1675407239156768820) (lf 78068681228302) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 114910844559503) (lf 810740302842593320) (lf 108864805060676) (lf 114910844559503)) (node (lf 16711622825) (lf 9298077834343338311710) (lf 16711622825) (lf 16711622825)) (node (lf 14564352151) (lf 16778535034) (lf 14564352151) (lf 14564352151)) (node (lf 17114816759) (lf 10067542038) (lf 17114816759) (lf 17114816759))) (node (node (lf 50031738740763) (lf 1135009371618508858) (lf 9076743947946906239044) (lf 50031738740763)) (node (lf 499761) (lf 7822347327737772490804) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 675614717875765256) (lf 6241869901) (lf 6241869901)) (node (lf 3473695) (lf 882787994900316182) (lf 3473695) (lf 3473695))) (node (node (lf 1384489) (lf 6862900447727854010392) (lf 1384489) (lf 1384489)) (node (lf 936859236700815496) (lf 9372081013107238862932) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1876131) (lf 1107966881589805068) (lf 1876131) (lf 1876131)) (node (lf 3162451) (lf 91266444738586) (lf 3162451) (lf 3162451)))) (node (node (node (lf 42334217805837) (lf 837759151089598488) (lf 137447141703716) (lf 42334217805837)) (node (lf 103366442524820) (lf 9150566931048665137180) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436448785) (lf 10804822042) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393817) (lf 91268994875406) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 117108525670547) (lf 900814494413422636) (lf 13556842570) (lf 117108525670547)) (node (lf 16778772667) (lf 7379517376979811090472) (lf 16778772667) (lf 16778772667)) (node (lf 1108007568621060246) (lf 141300801011786) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3162371) (lf 115458653700132) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 1144026468625399884) (lf 1062958370959196230) (lf 121506572181645)) (node (lf 1450145) (lf 9298113876334496874550) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 7453232278088559411208) (lf 16980353229) (lf 16980353229)) (node (lf 3326257) (lf 9076545764274534137878) (lf 3326257) (lf 3326257))) (node (node (lf 101166882300040) (lf 7379472332187444281368) (lf 101166882300040) (lf 101166882300040)) (node (lf 981897982089117834) (lf 725156514947497992) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7047028777) (lf 91268860657676) (lf 7047028777) (lf 7047028777)) (node (lf 3514795) (lf 945863679390810138) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 909835981346619418) (lf 90117)) (node (lf 11068532865973856010252) (lf 8043564126041450856472) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59929625469003) (lf 88519813054472) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 9395650572) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 927848735823216664) (lf 111061815083046) (lf 112710479093899)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 17247387674) (lf 14027448521) (lf 14027448521)) (node (lf 136905775325369) (lf 7748380186566983991310) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117110136348821) (lf 1080958479508570156) (lf 14093713490) (lf 117110136348821)) (node (lf 8389107771) (lf 9297996775047603634216) (lf 8389107771) (lf 8389107771)) (node (lf 5973385289) (lf 1157562557281550418) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 137448886583332) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853224588) (lf 981901277938794580) (lf 1062960570519355466) (lf 990895282853224588)) (node (lf 1630403) (lf 8043681238323460374586) (lf 1630403) (lf 1630403)) (node (lf 6376087631) (lf 9076545756577952743432) (lf 6376087631) (lf 6376087631)) (node (lf 3309875) (lf 111060741341206) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3244411) (lf 882796790993436708) (lf 2617319431)) (node (lf 105015105872015) (lf 9372026936926361485336) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724033677) (lf 10805673996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994217999302828) (lf 7453367388276404027404) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 43433863667727) (lf 918823944650850332) (lf 9076680881059448520742) (lf 43433863667727)) (node (lf 105015642742935) (lf 7379481342685233922078) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 10805379108) (lf 14698569875) (lf 14698569875)) (node (lf 139105067032763) (lf 945833992576712718) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100615985488019) (lf 918833290969448500) (lf 107759119401010) (lf 100615985488019)) (node (lf 16980091037) (lf 7822230229749414133804) (lf 16980091037) (lf 16980091037)) (node (lf 1794139) (lf 8707493781512778776584) (lf 1794139) (lf 1794139)) (node (lf 3408145) (lf 16509993078) (lf 3408145) (lf 3408145))) (node (node (lf 999887088878010510) (lf 1144052856904466556) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1026932878649893058) (lf 9372080998813587701818) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 778333) (lf 7453367386077380771848) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 9076680872263355498518) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 16778215460) (lf 79791760605864921497911300)) (node (lf 91882494582086001678942224) (lf 6862945485923151052828) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232104534031) (lf 945844441963970574) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175177937) (lf 9933275150) (lf 16175177937) (lf 16175177937))) (node (node (lf 26939175854093) (lf 900827138461597726) (lf 1125991174495862822) (lf 26939175854093)) (node (lf 3825541145) (lf 8855274911780210950174) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785941) (lf 17248632906) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792886373586534460) (lf 9076707889463073259534) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6789122479188201341064) (lf 1116992774085738550) (lf 135247849914418) (lf 6789122479188201341064)) (node (lf 12819292335) (lf 7822239241346715402292) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 747678911131074568) (lf 138003676356819) (lf 138003676356819)) (node (lf 3277083) (lf 1107993270405742660) (lf 3277083) (lf 3277083))) (node (node (lf 1315075283132653572) (lf 9372080975723843518480) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57729796874249) (lf 9372081008709192351820) (lf 57729796874249) (lf 57729796874249)) (node (lf 1810641) (lf 639588116256112652) (lf 1810641) (lf 1810641)) (node (lf 3244363) (lf 107756703219738) (lf 3244363) (lf 3244363)))) (node (node (node (lf 5033385995) (lf 1080953530431176720) (lf 1062960569982205988) (lf 5033385995)) (node (lf 1482805) (lf 8043618171436002656284) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 10805739624) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 78073110413326) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 7674638256168252850316) (lf 927833893154439208) (lf 13154287684) (lf 7674638256168252850316)) (node (lf 67624059232283) (lf 8855419026968287068190) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577716435) (lf 141300398358596) (lf 16577716435) (lf 16577716435)) (node (lf 17114783935) (lf 1125982380147818518) (lf 17114783935) (lf 17114783935))) (node (node (lf 10404369013426366930954) (lf 1080973872671359048) (lf 1062957271984472132) (lf 10404369013426366930954)) (node (lf 1564857) (lf 9150539922645040398388) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 747672307484622856) (lf 6241820701) (lf 6241820701)) (node (lf 3309861) (lf 945838390623109142) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 8043492068447412797464) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033081294923) (lf 9372063002007264231514) (lf 50033081294923) (lf 50033081294923)) (node (lf 15839568068) (lf 9395453964) (lf 15839568068) (lf 15839568068)) (node (lf 3342675) (lf 13556596762) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597579) (lf 3309941) (lf 1126008766681628698) (lf 1597579)) (node (lf 103365905588364) (lf 7600878297068635340824) (lf 103365905588364) (lf 103365905588364)) (node (lf 100344827939109294114947084) (lf 88519813251080) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 115458116829196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552868493) (lf 1116982327987077144) (lf 11141021734) (lf 112711552868493)) (node (lf 34638307680295) (lf 7379454321087469649950) (lf 34638307680295) (lf 34638307680295)) (node (lf 16174948557) (lf 141301337702426) (lf 16174948557) (lf 16174948557)) (node (lf 140754200232120) (lf 9529868302) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 954862087519248530) (lf 819750800632234030) (lf 137453047332946) (lf 954862087519248530)) (node (lf 4094009373) (lf 9371846801737359360040) (lf 4094009373) (lf 4094009373)) (node (lf 5973286937) (lf 141304022384744) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 945847191145693222) (lf 3350935) (lf 3350935))) (node (node (lf 34636696870935) (lf 1144030864524427348) (lf 1126015363751673938) (lf 34636696870935)) (node (lf 46734412161093) (lf 8043708259921224646714) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 108860778528776) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 135249997512726) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 91267250044964) (lf 4764852231)) (node (lf 855780697969049742) (lf 6420178592157042720796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130305886822541) (lf 88520082128908) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114734767) (lf 9224254819355742208012) (lf 17114734767) (lf 17114734767))) (node (node (lf 87420906365067) (lf 981891931620196380) (lf 891803993469665318) (lf 87420906365067)) (node (lf 1107989974287311014) (lf 7822230222052832739358) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1744981) (lf 17248337958) (lf 1744981) (lf 1744981)) (node (lf 1144052860663513274) (lf 1125977980355887118) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1253401) (lf 1080962877555081268) (lf 108858631045170) (lf 1253401)) (node (lf 4228341791) (lf 8043618180232095678508) (lf 4228341791) (lf 4228341791)) (node (lf 52232909840411) (lf 639585915622244360) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522833) (lf 111060607123506) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 9371648630159615164432) (lf 1318945) (lf 1318945)) (node (lf 5302198343) (lf 9150539933640156676168) (lf 5302198343) (lf 5302198343)) (node (lf 761937) (lf 909801899304763400) (lf 761937) (lf 761937)) (node (lf 3227973) (lf 909809595886157846) (lf 3227973) (lf 3227973)))) (node (node (node (lf 110512261177481) (lf 756694357259911184) (lf 135247849472036) (lf 110512261177481)) (node (lf 16174686383) (lf 8043555121041219354652) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720590862) (lf 1157554856136638478) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846348531) (lf 81373390766094) (lf 16846348531) (lf 16846348531))) (node (node (lf 82209907429036952849072140) (lf 981874339568369694) (lf 13556596786) (lf 82209907429036952849072140)) (node (lf 12416639145) (lf 7822320294045380313118) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573217476) (lf 1319016) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9445872513899808129212) (lf 9224317870850037137422) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7969822190145161560200) (lf 918836589504331834) (lf 1126035154961088562) (lf 7969822190145161560200)) (node (lf 17114325167) (lf 7822257255745224917044) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 891794099207192584) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391773) (lf 1108000966987137106) (lf 3391773) (lf 3391773))) (node (node (lf 30239724216359) (lf 7379400274593406222360) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 9298276019115222040654) (lf 119310502125765) (lf 119310502125765)) (node (lf 2105561) (lf 675621317361451020) (lf 2105561) (lf 2105561)) (node (lf 3375437) (lf 129749620129818) (lf 3375437) (lf 3375437)))) (node (node (node (lf 111060205011083) (lf 734173610880778264) (lf 1062964968028782628) (lf 111060205011083)) (node (lf 64325524299827) (lf 9371783744745506291740) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 17248190580) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 78068681310222) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 1116985077504344104) (lf 115462009143366) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 9298239963929923944478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577618071) (lf 945864784204152902) (lf 16577618071) (lf 16577618071)) (node (lf 1056893) (lf 135249863295002) (lf 1056893) (lf 1056893))) (node (node (lf 51129237069837) (lf 1144024267454660680) (lf 7748542346939895201862) (lf 51129237069837)) (node (lf 1548473) (lf 9371927873127721943092) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 891787497707962376) (lf 14832853205) (lf 14832853205)) (node (lf 3440941) (lf 1125982378402283542) (lf 3440941) (lf 3440941))) (node (node (lf 97318121824393) (lf 9371657641756916432920) (lf 97318121824393) (lf 97318121824393)) (node (lf 1486237360290619402) (lf 9372081032898448162936) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 974919) (lf 747674506507878412) (lf 974919) (lf 974919)) (node (lf 3539291) (lf 950298) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 872488965) (lf 3408249) (lf 115456506216474) (lf 872488965)) (node (lf 129754989961356) (lf 7600959361861928157208) (lf 129754989961356) (lf 129754989961356)) (node (lf 114912724082829) (lf 74773770280968) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 135249326424076) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401546) (lf 878288799225069596) (lf 891803990382493734) (lf 918828891648401546)) (node (lf 65424633258023) (lf 6862963501421172195358) (lf 65424633258023) (lf 65424633258023)) (node (lf 16174948497) (lf 141303753916442) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 115458251046926) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30238650327047) (lf 927837191689322542) (lf 16778215528) (lf 30238650327047)) (node (lf 12685107373) (lf 9150512894450206359592) (lf 12685107373) (lf 12685107373)) (node (lf 2040025) (lf 5239505895649074839560) (lf 2040025) (lf 2040025)) (node (lf 3514795) (lf 1212466) (lf 3514795) (lf 3514795))) (node (node (lf 52231030431771) (lf 1144034163059310682) (lf 1126035154961088616) (lf 52231030431771)) (node (lf 11953868503918762827780) (lf 8855419042361449857082) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587355) (lf 9127755784) (lf 17114587355) (lf 17114587355)) (node (lf 3522871) (lf 82470351814678) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13153894436) (lf 13745036271623)) (node (lf 3288719377) (lf 7526983236581629083676) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 88520619311118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17047617710) (lf 945832894541742092) (lf 17047617710) (lf 17047617710))) (node (node (lf 113811198828687) (lf 756694358199435294) (lf 9076707902657212792870) (lf 113811198828687)) (node (lf 1515577) (lf 7379517371482252951582) (lf 1515577) (lf 1515577)) (node (lf 64327135158341) (lf 945847192018108454) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 9076680867865308987406) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210760) (lf 837769597188259894) (lf 111057654333490) (lf 84628054252200188107210760)) (node (lf 8523341879) (lf 9150539918246993887276) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 639585917232857096) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375385) (lf 9933062194) (lf 3375385) (lf 3375385))) (node (node (lf 270353) (lf 7526983229984559317008) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 9372026963314640552008) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 74774576168968) (lf 1056849) (lf 1056849)) (node (lf 3211591) (lf 8707809041183276679190) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109962438246537) (lf 819744752043212816) (lf 107759119400996) (lf 109962438246537)) (node (lf 11879653521) (lf 8043564128240474112028) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 10805739556) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 7748308128972945932302) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 97316511015053) (lf 1144003926154002462) (lf 950322) (lf 97316511015053)) (node (lf 12416622745) (lf 8043699237328807100446) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573102740) (lf 2105460) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 115457138711704186634616894) (lf 9224480000436622770190) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738724379) (lf 981891933633462330) (lf 9076707919149887209540) (lf 50031738724379)) (node (lf 516145) (lf 7822320306140008218676) (lf 516145) (lf 516145)) (node (lf 1126021967331868874) (lf 6124994647185017716744) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359007) (lf 129752305139820) (lf 3359007) (lf 3359007))) (node (node (lf 95668787273890) (lf 6420178589958019465240) (lf 95668787273890) (lf 95668787273890)) (node (lf 119310502109321) (lf 9298239993616737894484) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 81373256105996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539277) (lf 882796790993436698) (lf 3539277) (lf 3539277)))) (node (node (node (lf 42333143965709) (lf 783715955561054232) (lf 135247849914404) (lf 42333143965709)) (node (lf 11363464596172608782372) (lf 8043708243428550230044) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465169) (lf 141297311350806) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822262) (lf 945833992576598030) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 99516071190675) (lf 810742501865848876) (lf 135253218738246) (lf 99516071190675)) (node (lf 137451705696443) (lf 9150368779262130241576) (lf 137451705696443) (lf 137451705696443)) (node (lf 16577519767) (lf 1107994370789785670) (lf 16577519767) (lf 16577519767)) (node (lf 2105597) (lf 107762072191012) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280076) (lf 1117004868713644108) (lf 945864781184254022) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 9372080995515052818484) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 747672308289945608) (lf 14832804045) (lf 14832804045)) (node (lf 3359023) (lf 7748380190965030502422) (lf 3359023) (lf 3359023))) (node (node (lf 96768366002312) (lf 7600815246673852039192) (lf 96768366002312) (lf 96768366002312)) (node (lf 981897982156300482) (lf 141303082745889) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7584161865) (lf 945832893064970252) (lf 7584161865) (lf 7584161865)) (node (lf 3440993) (lf 135247849472026) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 4630618117) (lf 3506553) (lf 129750157590554) (lf 4630618117)) (node (lf 1360121175480778766) (lf 7822347312344609701912) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 130306960629963) (lf 1157507577001721868) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307497500845) (lf 76972793675788) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 7305793449980110340134) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 8855211861385427648542) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 22683484243) (lf 108862456250404) (lf 22683484243) (lf 22683484243)) (node (lf 1702429936633724986) (lf 135249460641806) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10268893331) (lf 1135002774548742190) (lf 16778215540) (lf 10268893331)) (node (lf 12685058205) (lf 9372026945722454507560) (lf 12685058205) (lf 12685058205)) (node (lf 14564368537) (lf 630578717978099720) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 14094073938) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 1144046259834699888) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 117111747322053) (lf 9298239979323086733370) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 891787497708077064) (lf 1826975) (lf 1826975)) (node (lf 3375425) (lf 7748515298953851863062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 852004) (lf 22541666230281)) (node (lf 7583703085) (lf 9150296715071022415900) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 10805690382) (lf 1695823) (lf 1695823)) (node (lf 13577380161132188991568) (lf 9224434963340837355532) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 927837191354318991) (lf 819744752982736926) (lf 9224317884044176670758) (lf 927837191354318991)) (node (lf 8120639543) (lf 7379535385880762466334) (lf 8120639543) (lf 8120639543)) (node (lf 12544308438262711230532) (lf 13154656324) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727732019293) (lf 9076689875064563744782) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101715094462601) (lf 927848737836482614) (lf 115455700910130) (lf 101715094462601)) (node (lf 12819325111) (lf 9298276000423524368428) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 639585920856735752) (lf 121510733439179) (lf 121510733439179)) (node (lf 3490073) (lf 945863683820109892) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 9371720687753653223440) (lf 1319057) (lf 1319057)) (node (lf 40136939708425) (lf 9298140910026889052236) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827025) (lf 639588114645499916) (lf 1827025) (lf 1827025)) (node (lf 3457353) (lf 1125982378402840598) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1812045835) (lf 918823943845543952) (lf 945864778902454308) (lf 1812045835)) (node (lf 1378133375436881971) (lf 7379535384781250838556) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 113813078204559) (lf 2105492) (lf 113813078204559) (lf 113813078204559)) (node (lf 1675405039931916340) (lf 891790796242763790) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 97316510998665) (lf 819747502097350696) (lf 111063828348996) (lf 97316510998665)) (node (lf 16711622809) (lf 8043708244528061857822) (lf 16711622809) (lf 16711622809)) (node (lf 16577667271) (lf 17249026170) (lf 16577667271) (lf 16577667271)) (node (lf 140204578889951) (lf 82473304604694) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 50031738707979) (lf 1144016570873266234) (lf 9224317900536851087428) (lf 50031738707979)) (node (lf 466993) (lf 9150512901047276126260) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 9076473698983914684424) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 747680004066017302) (lf 3490079) (lf 3490079))) (node (node (lf 26940786663461) (lf 7379409281792660979736) (lf 26940786663461) (lf 26940786663461)) (node (lf 972888033719779464) (lf 9150666044325327929434) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990819) (lf 1125981280099319820) (lf 1990819) (lf 1990819)) (node (lf 3195219) (lf 91267250044954) (lf 3195219) (lf 3195219)))) (node (node (node (lf 86321394720907) (lf 878304192119652376) (lf 1126035154961088548) (lf 86321394720907)) (node (lf 12617973941) (lf 9298140883638609985564) (lf 12617973941) (lf 12617973941)) (node (lf 7583965257) (lf 17247272986) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393785) (lf 747675606824828942) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 117110136283283) (lf 918828892922937388) (lf 129755928952906) (lf 117110136283283)) (node (lf 1548349) (lf 7600878305864728363048) (lf 1548349) (lf 1548349)) (node (lf 1108004269683425430) (lf 141300801110090) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3195139) (lf 9932963876) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 981897979403911246) (lf 1107994367903989830) (lf 121508719730837)) (node (lf 2105521) (lf 9372026953419035902006) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 7748380183268449107976) (lf 14832738461) (lf 14832738461)) (node (lf 3162419) (lf 9224119716864478986262) (lf 3162419) (lf 3162419))) (node (node (lf 1417261) (lf 7600833261072361553944) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 630578723279699976) (lf 1679437) (lf 1679437)) (node (lf 66528037642313) (lf 747674507313201164) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539297) (lf 107759119400986) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 141837671120900) (lf 3539313) (lf 945864778902454298) (lf 141837671120900)) (node (lf 90673421238059478307602444) (lf 7379508360984463310872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551710733) (lf 88519813136392) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 107761535320076) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835723) (lf 954852741401444376) (lf 115459861659686) (lf 112711552835723)) (node (lf 31339772796967) (lf 6641584558137745408030) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948559) (lf 141300532297754) (lf 16174948559) (lf 16174948559)) (node (lf 140754200477912) (lf 747675610448707598) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 810733705035423890) (lf 1116987276527599660) (lf 129756465823826) (lf 810733705035423890)) (node (lf 4094074925) (lf 9371783751342576058408) (lf 4094074925) (lf 4094074925)) (node (lf 8120901717) (lf 141303082745960) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 11141283878) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615890572) (lf 1080980469741125716) (lf 1062964968028962898) (lf 8117414157133615890572)) (node (lf 1663171) (lf 8043699252721969889338) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 9224119709167897591816) (lf 8523604059) (lf 8523604059)) (node (lf 3326259) (lf 115458787917846) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3309947) (lf 945847186716147748) (lf 4764803079)) (node (lf 12819226791) (lf 9372080980121890029592) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 9396297740) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399170220) (lf 882782499758440460) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 81604190059559036492267526) (lf 927831143905607708) (lf 9224254833649393369126) (lf 81604190059559036492267526)) (node (lf 135802505322663) (lf 8043564129339985739806) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309182611) (lf 17247830052) (lf 16309182611) (lf 16309182611)) (node (lf 140204578857179) (lf 78072305303566) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10671546515) (lf 927840490224205876) (lf 1062957271447273522) (lf 10671546515)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 51133398212635) (lf 9224002615577585745928) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440913) (lf 16778428538) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609750) (lf 5829873768000938803216) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026937276696404162) (lf 8855355999663247949896) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778329) (lf 882780300735184904) (lf 778329) (lf 778329)) (node (lf 3522881) (lf 9224254824853300346902) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760605869319544422404) (lf 734170311808974864) (lf 108856349179940) (lf 79791760605869319544422404)) (node (lf 11879702701) (lf 7379454319987958022172) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720623686) (lf 1157540562485264398) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16175177905) (lf 882786900355088398) (lf 16175177905) (lf 16175177905))) (node (node (lf 26939175854089) (lf 918823944785068062) (lf 9224480013630762303526) (lf 26939175854089)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 117112149942421) (lf 14094180434) (lf 117112149942421) (lf 117112149942421)) (node (lf 139105067180253) (lf 9224281842053018107918) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7969714099905612644488) (lf 1135007172595253302) (lf 137447141605426) (lf 7969714099905612644488)) (node (lf 12819292319) (lf 9150404814656219037748) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 9933225992) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293467) (lf 108861584212038) (lf 3293467) (lf 3293467))) (node (node (lf 1315079681179164676) (lf 5829873772398985314328) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 99135754527527676485877768) (lf 9150539936938691559502) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 8707502790911056789516) (lf 2105565) (lf 2105565)) (node (lf 3260747) (lf 111055640756250) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9597722763) (lf 1116982327450206224) (lf 111058459639844) (lf 9597722763)) (node (lf 31339638579237) (lf 8855274910680699322396) (lf 31339638579237) (lf 31339638579237)) (node (lf 13893165199) (lf 17248190568) (lf 13893165199) (lf 13893165199)) (node (lf 140204444672243) (lf 1125977980355690510) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7674638256168252850312) (lf 954855490918711336) (lf 135253084520516) (lf 7674638256168252850312)) (node (lf 34638576115739) (lf 9150566932148176764958) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967005335) (lf 141300398456900) (lf 14967005335) (lf 14967005335)) (node (lf 9445881521099733975230) (lf 9932406810) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10404369013426501148682) (lf 1080973874818842696) (lf 9224434994127162933316) (lf 10404369013426501148682)) (node (lf 1564849) (lf 9298113875234985246772) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9127100424) (lf 8389369933) (lf 8389369933)) (node (lf 3326245) (lf 82470351699990) (lf 3326245) (lf 3326245))) (node (node (lf 57727649128457) (lf 8855148807692109463576) (lf 57727649128457) (lf 57727649128457)) (node (lf 1486237360290627659) (lf 9298276037806919712880) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 974953) (lf 76969169600524) (lf 974953) (lf 974953)) (node (lf 3424597) (lf 14093533210) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335443) (lf 3342709) (lf 111057654333466) (lf 1335443)) (node (lf 129754989985965) (lf 7379535382582227583000) (lf 129754989985965) (lf 129754989985965)) (node (lf 100344827939109294114897932) (lf 1157532865501102088) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104396091621) (lf 9396092940) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112711552966797) (lf 1134996726496591896) (lf 135251071254566) (lf 112711552966797)) (node (lf 34638307680279) (lf 7822176178857304195102) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432081) (lf 10805379098) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 107761669537806) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519273109) (lf 837765199141748782) (lf 15838576744) (lf 954862087519273109)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 8120901657) (lf 141303082811500) (lf 8120901657) (lf 8120901657)) (node (lf 3416479) (lf 91269398069286) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915351) (lf 1080983768276009050) (lf 1108000964973854802) (lf 52228882915351)) (node (lf 42336097181701) (lf 8043735281518988918842) (lf 42336097181701) (lf 42336097181701)) (node (lf 8523603999) (lf 111059801817096) (lf 8523603999) (lf 8523603999)) (node (lf 3506485) (lf 137449020801046) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 1107976775717404708) (lf 2617434119)) (node (lf 1450033) (lf 6641539521041959993372) (lf 1450033) (lf 1450033)) (node (lf 130306960629901) (lf 141296640262156) (lf 130306960629901) (lf 130306960629901)) (node (lf 16174932143) (lf 891789699013197836) (lf 16174932143) (lf 16174932143))) (node (node (lf 96217938927759) (lf 1080953531236483100) (lf 9076689888258703278118) (lf 96217938927759)) (node (lf 1107989974287310998) (lf 8043591150937750011934) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369477) (lf 891803996489564198) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144052860663316666) (lf 7748515294555805351950) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10330428900450345598984) (lf 1116991674574110772) (lf 108859436351538) (lf 10330428900450345598984)) (node (lf 8523341883) (lf 9297996777246626889772) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195803) (lf 639585916293333000) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211543) (lf 115458653700146) (lf 3211543) (lf 3211543))) (node (node (lf 270367) (lf 6198817656675055681552) (lf 270367) (lf 270367)) (node (lf 1468216364308684806) (lf 9298113886230101524552) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1056861) (lf 9224281838754483224584) (lf 1056861) (lf 1056861)) (node (lf 3260741) (lf 9076707893861119770646) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110512261243017) (lf 774708755769425936) (lf 137447141163044) (lf 110512261243017)) (node (lf 11879686313) (lf 9297933718055750565916) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 141296774578190) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880275) (lf 81373390864398) (lf 16577880275) (lf 16577880275))) (node (node (lf 82209907429036952849072136) (lf 1080953531370700830) (lf 14093533234) (lf 82209907429036952849072136)) (node (lf 12416639129) (lf 8043681222930297585694) (lf 12416639129) (lf 12416639129)) (node (lf 990910679573217428) (lf 2105448) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153060608667254972) (lf 78073111052302) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 32437673631771) (lf 927843788759089210) (lf 891820485338775620) (lf 32437673631771)) (node (lf 17114325151) (lf 8043618184630142189620) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051474) (lf 81372988112904) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3440925) (lf 129752305074280) (lf 3440925) (lf 3440925))) (node (node (lf 30239321546759) (lf 8043483061248158040088) (lf 30239321546759) (lf 30239321546759)) (node (lf 110514274869385) (lf 9372081009808703979598) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 81373255991308) (lf 1777825) (lf 1777825)) (node (lf 3391821) (lf 135247849357338) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 878288798956634136) (lf 1108000964973576228) (lf 1155085)) (node (lf 64324987412517) (lf 8043681221830785957916) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 88520752660502) (lf 5436465229) (lf 5436465229)) (node (lf 17114783987) (lf 882783596853886990) (lf 17114783987) (lf 17114783987))) (node (node (lf 14161207443) (lf 1134999476013858856) (lf 13288407110) (lf 14161207443)) (node (lf 11585104751533025091610) (lf 9372026940224896368670) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577716423) (lf 1157540566243360838) (lf 16577716423) (lf 16577716423)) (node (lf 1056889) (lf 91269397528612) (lf 1056889) (lf 1056889))) (node (node (lf 10478020867438799962124) (lf 954875282128011340) (lf 909835983359918150) (lf 10478020867438799962124)) (node (lf 1548465) (lf 9298239976024551850036) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 909801896485879816) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 91269531746326) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335497) (lf 6420223625954293252120) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 88520082333708) (lf 120410416455883) (lf 120410416455883)) (node (lf 974887) (lf 9395535884) (lf 974887) (lf 974887)) (node (lf 3318163) (lf 16509747226) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483101701) (lf 3424633) (lf 1126015363751493658) (lf 2483101701)) (node (lf 1062952877965025420) (lf 9150485864056349065240) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793849541) (lf 88519813693448) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057627309) (lf 137448349712396) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453707914) (lf 756694358065217564) (lf 945847186716246054) (lf 918828892453707914)) (node (lf 65424633258007) (lf 7527046288075924013086) (lf 65424633258007) (lf 65424633258007)) (node (lf 8855378520966094717072) (lf 141304022384666) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827243499579) (lf 9530310670) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10256632915856673923078) (lf 981880387217866798) (lf 15838642284) (lf 10256632915856673923078)) (node (lf 12685107357) (lf 8043735271623384268840) (lf 12685107357) (lf 12685107357)) (node (lf 1777817) (lf 630578717038575624) (lf 1777817) (lf 1777817)) (node (lf 3547567) (lf 13154549828) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 1117024659922944112) (lf 1126029657402933356) (lf 34636696838159)) (node (lf 1459208065542299652) (lf 9150566947541339553850) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14967070879) (lf 135249057988616) (lf 14967070879) (lf 14967070879)) (node (lf 3359035) (lf 82471157121046) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 13288128548) (lf 13745036271621)) (node (lf 7583703087) (lf 7600770212876601507868) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 88520215707662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16107815086) (lf 8707809035685718540300) (lf 16107815086) (lf 16107815086))) (node (node (lf 783713206245908618) (lf 774708756708950046) (lf 945847188192903206) (lf 783713206245908618)) (node (lf 3825655861) (lf 8043600158137004769310) (lf 3825655861) (lf 3825655861)) (node (lf 64327672045637) (lf 91266444738593) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084845) (lf 7748524301755060109326) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330573028833030774792) (lf 900819991971561526) (lf 1062960569982206002) (lf 10330573028833030774792)) (node (lf 4228243487) (lf 9298113870836938735660) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 7231763262812585050120) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408153) (lf 135249863295026) (lf 3408153) (lf 3408153))) (node (node (lf 1319071) (lf 8043492064049366286352) (lf 1319071) (lf 1319071)) (node (lf 44535120453701) (lf 9298276015816687157320) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194915959185433296928) (lf 1107960283043528712) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3342663) (lf 9076743922658138800150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109962438312073) (lf 837759150552727568) (lf 1062957271447273508) (lf 109962438312073)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 14027448463) (lf 17248190500) (lf 14027448463) (lf 14027448463)) (node (lf 66528305913909) (lf 747675606019424270) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059469) (lf 774711505823563816) (lf 16509747250) (lf 114908697059469)) (node (lf 16711622837) (lf 8855355976573503766558) (lf 16711622837) (lf 16711622837)) (node (lf 14564352199) (lf 16510099574) (lf 14564352199) (lf 14564352199)) (node (lf 14093889002893577273406) (lf 82473304490006) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 32437673615371) (lf 1080966176089964602) (lf 9224281871739832057924) (lf 32437673615371)) (node (lf 1056831) (lf 9150485879449511854132) (lf 1056831) (lf 1056831)) (node (lf 1810525) (lf 82472499068936) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 82465788215318) (lf 3408159) (lf 3408159))) (node (node (lf 100066833784994) (lf 6641539518842936737816) (lf 100066833784994) (lf 100066833784994)) (node (lf 972891882211819716) (lf 9372026969911710318676) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 81373256548364) (lf 1990885) (lf 1990885)) (node (lf 3359055) (lf 891803990382395418) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217707533) (lf 810737553325326360) (lf 137447141605412) (lf 42334217707533)) (node (lf 11363716799950966136882) (lf 8043735265026314502172) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436448841) (lf 88520753315862) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 78072305188878) (lf 2039929) (lf 2039929))) (node (node (lf 117108257235091) (lf 819749701120606252) (lf 137452242026566) (lf 117108257235091)) (node (lf 137451705696443) (lf 7379508369780556333096) (lf 137451705696443) (lf 137451705696443)) (node (lf 1108007568621060294) (lf 945866983227408458) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2105593) (lf 108861583835172) (lf 2105593) (lf 2105593))) (node (node (lf 10478164998020239958028) (lf 1135019267223158860) (lf 9076743949046417866822) (lf 10478164998020239958028)) (node (lf 1515681) (lf 8043618185729653817398) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 7231871349203642138632) (lf 16980353237) (lf 16980353237)) (node (lf 3457327) (lf 747680008495218710) (lf 3457327) (lf 3457327))) (node (node (lf 101166412513416) (lf 7822176175558769311768) (lf 101166412513416) (lf 101166412513416)) (node (lf 927853687049044106) (lf 17247928353) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121032777) (lf 76972793561100) (lf 8121032777) (lf 8121032777)) (node (lf 3473761) (lf 137447141163034) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 4630814725) (lf 3539321) (lf 137447141703706) (lf 4630814725)) (node (lf 97318524477583) (lf 8043708241229526974488) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793849485) (lf 88520081489932) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 1062926485121548300) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 819744752848519196) (lf 7453367402570055188518) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 9150359766565317345310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823505580115) (lf 111061479538724) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204713140467) (lf 137448483930126) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100615985504407) (lf 819754099167117364) (lf 137455463252086) (lf 100615985504407)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 16711885001) (lf 7231754255613330292744) (lf 16711885001) (lf 16711885001)) (node (lf 3211535) (lf 1212520) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550798350) (lf 1135043456478969976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 125907840344261) (lf 9372026955618059157562) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 74773770420232) (lf 17114587343) (lf 17114587343)) (node (lf 3408193) (lf 882787997316579350) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 15838576676) (lf 40133852274697)) (node (lf 3288670225) (lf 9297870667660967264284) (lf 3288670225) (lf 3288670225)) (node (lf 44535523139655) (lf 17248141326) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188794928) (lf 1125976880844800012) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 927837191354310794) (lf 837759151492251678) (lf 1062940778773151782) (lf 927837191354310794)) (node (lf 3825639465) (lf 7527109338470707314718) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530437) (lf 13288874054) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 7748542316153569624078) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 119307280507017) (lf 954863187500105782) (lf 1108000964973576242) (lf 119307280507017)) (node (lf 12819325103) (lf 9372080991117006307372) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 639585921662042120) (lf 138003542139091) (lf 138003542139091)) (node (lf 3522841) (lf 107762072485956) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 8043618164838932889616) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 9371927886321861476428) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 639588115316588556) (lf 2105567) (lf 2105567)) (node (lf 3490121) (lf 1125982378402938902) (lf 3490121) (lf 3490121)))) (node (node (node (lf 5033271307) (lf 927831143100301328) (lf 108858631045156) (lf 5033271307)) (node (lf 168228903354419) (lf 7527109337371195686940) (lf 168228903354419) (lf 168228903354419)) (node (lf 14966972619) (lf 17248190514) (lf 14966972619) (lf 14966972619)) (node (lf 1675407238955171892) (lf 909805195020681230) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 114908697043081) (lf 837761900606865448) (lf 115461874925636) (lf 114908697043081)) (node (lf 9150418326558640242840) (lf 9298086841542593069086) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564253847) (lf 141300532297778) (lf 14564253847) (lf 14564253847)) (node (lf 17114816735) (lf 882788000269369366) (lf 17114816735) (lf 17114816735))) (node (node (lf 10404224882845128286218) (lf 927851487487967304) (lf 107759925002308) (lf 10404224882845128286218)) (node (lf 1056817) (lf 9298086853637220974644) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 9127018504) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 10066624534) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 7526983234382605828120) (lf 22542605918217) (lf 22542605918217)) (node (lf 972891882211819656) (lf 9298239996915272777818) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1597603) (lf 82472767504396) (lf 1597603) (lf 1597603)) (node (lf 3227987) (lf 409626) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95117487743115) (lf 900809545872900120) (lf 11140481062) (lf 95117487743115)) (node (lf 12349513876) (lf 9371927859933582409756) (lf 12349513876) (lf 12349513876)) (node (lf 5436416017) (lf 1318938) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445950812216) (lf 7231871352502177021966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339658901) (lf 927836092177694764) (lf 13556940874) (lf 99516339658901)) (node (lf 4094124085) (lf 7379535391378320605224) (lf 4094124085) (lf 4094124085)) (node (lf 1108007568620961942) (lf 1157562556744679498) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3219847) (lf 129752305074212) (lf 3219847) (lf 3219847))) (node (node (lf 846764701413179532) (lf 1080977171206242382) (lf 9224480031222948347974) (lf 846764701413179532)) (node (lf 2105505) (lf 9298276005921082507318) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 747672311913824264) (lf 16980353181) (lf 16980353181)) (node (lf 3195187) (lf 10066739222) (lf 3195187) (lf 3195187))) (node (node (lf 59926672416805) (lf 6862972505321892069400) (lf 59926672416805) (lf 59926672416805)) (node (lf 51132458688581) (lf 1157502079175065608) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642281) (lf 7453232280287582666764) (lf 66528037642281) (lf 66528037642281)) (node (lf 3285391) (lf 1062957271447273498) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1204363) (lf 3178869) (lf 108858631045146) (lf 1204363)) (node (lf 130304007577741) (lf 7600869289869380583448) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 747672307484598280) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 108861046964236) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 981874339165716504) (lf 11140923430) (lf 95118293082253)) (node (lf 31339772796951) (lf 6715371534432717832222) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448465) (lf 141300800765978) (lf 14027448465) (lf 14027448465)) (node (lf 140754200477880) (lf 747675611254013966) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 954848893111279762) (lf 1135001675037114412) (lf 14093811794) (lf 954848893111279762)) (node (lf 4094074909) (lf 7822320299542938452008) (lf 4094074909) (lf 4094074909)) (node (lf 5973385241) (lf 17247928424) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 91269397626918) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1117009266760155220) (lf 115456506396754) (lf 1302559)) (node (lf 1728707) (lf 9298077849736501100602) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 9127215112) (lf 6376087583) (lf 6376087583)) (node (lf 3375413) (lf 10067181590) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1543626759) (lf 3342715) (lf 91266444738596) (lf 1543626759)) (node (lf 11745419407) (lf 6198817663272125448220) (lf 11745419407) (lf 11745419407)) (node (lf 130306960629957) (lf 17248124940) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413527748780) (lf 8707745985290935238668) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 81605370651179753903570950) (lf 954852741669879836) (lf 7748524314949199642662) (lf 81605370651179753903570950)) (node (lf 135801968320663) (lf 9297942726354516951070) (lf 135801968320663) (lf 135801968320663)) (node (lf 133605361344659) (lf 135250735710244) (lf 133605361344659) (lf 133605361344659)) (node (lf 140204578857147) (lf 78073110609934) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 12282224791) (lf 954862087988478004) (lf 1107993268392067122) (lf 12282224791)) (node (lf 4228341815) (lf 9297969755648862617644) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 666610819303325704) (lf 67626206978075) (lf 67626206978075)) (node (lf 3457297) (lf 107762072191026) (lf 3457297) (lf 3457297))) (node (node (lf 999903581619609742) (lf 6862891436130552741904) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1026937276964839618) (lf 9298077857433082495048) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 778321) (lf 891787499989942280) (lf 778321) (lf 778321)) (node (lf 3547567) (lf 891795196571336726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92919001391241) (lf 734172510832263184) (lf 115454224252964) (lf 92919001391241)) (node (lf 11879702697) (lf 8043537106642709839900) (lf 11879702697) (lf 11879702697)) (node (lf 100948774286038799349235726) (lf 88520216346638) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16174948529) (lf 891794099609845774) (lf 16174948529) (lf 16174948529))) (node (node (lf 44531361898505) (lf 927831144039825438) (lf 13153894450) (lf 44531361898505)) (node (lf 8120639513) (lf 9297996769550045495326) (lf 8120639513) (lf 8120639513)) (node (lf 119311307415701) (lf 14093918290) (lf 119311307415701) (lf 119311307415701)) (node (lf 139105067180221) (lf 945833994053369870) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7969822190145161576596) (lf 1144014371850010678) (lf 135247850012722) (lf 7969822190145161576596)) (node (lf 17114325175) (lf 9297978767246163886132) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 81372987670536) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326235) (lf 111060607467594) (lf 3326235) (lf 3326235))) (node (node (lf 1315079681447600132) (lf 6198808653873847435288) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 99135754527527676485861384) (lf 9298113889528636407886) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810593) (lf 639588120685297676) (lf 1810593) (lf 1810593)) (node (lf 3293515) (lf 115454224138266) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624254603) (lf 1134996725959720976) (lf 1126010965704917028) (lf 13624254603)) (node (lf 64325255864371) (lf 9150422815860589019164) (lf 64325255864371) (lf 64325255864371)) (node (lf 14966972559) (lf 10805739636) (lf 14966972559) (lf 14966972559)) (node (lf 17114800375) (lf 747675606019506190) (lf 17114800375) (lf 17114800375))) (node (node (lf 7674638256168252833928) (lf 981877088682983464) (lf 137452107808836) (lf 7674638256168252833928)) (node (lf 67624193450011) (lf 9298140884738121613342) (lf 67624193450011) (lf 67624193450011)) (node (lf 16577618119) (lf 1126007669787672644) (lf 16577618119) (lf 16577618119)) (node (lf 2105473) (lf 1212442) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 1117002669690388552) (lf 1107993268392460356) (lf 1286173)) (node (lf 1564833) (lf 9150566944242804670516) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 74770146426888) (lf 6241755165) (lf 6241755165)) (node (lf 3522857) (lf 82471157006358) (lf 3522857) (lf 3522857))) (node (node (lf 89464347826474012186542088) (lf 9150296712871999160344) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1486230763086635018) (lf 9372063014101892137072) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 860231) (lf 882782497342177292) (lf 860231) (lf 860231)) (node (lf 3539285) (lf 851994) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 111058459639834) (lf 1597587)) (node (lf 129754184654988) (lf 7600896311467144855576) (lf 129754184654988) (lf 129754184654988)) (node (lf 114912724082885) (lf 1157533965012746248) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823949) (lf 129751768203276) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 774704907479523466) (lf 1144003925751349272) (lf 137450094542886) (lf 774704907479523466)) (node (lf 65425170161715) (lf 8043537107742221467678) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948553) (lf 17247830042) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 108861181181966) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1237015) (lf 900815593925050414) (lf 950376) (lf 1237015)) (node (lf 8389107741) (lf 8043699242826365239336) (lf 8389107741) (lf 8389107741)) (node (lf 1777877) (lf 1126029660020228204) (lf 1777877) (lf 1777877)) (node (lf 3449251) (lf 91269398167590) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 1117012565295038554) (lf 129750157590632) (lf 34636696870927)) (node (lf 46734143692805) (lf 9150539925943575281722) (lf 46734143692805) (lf 46734143692805)) (node (lf 1827035) (lf 115457848393736) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 909809593067388950) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 1125991174495322148) (lf 4764917767)) (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 1157554856002420748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114456239) (lf 7748542315054057996300) (lf 17114456239) (lf 17114456239))) (node (node (lf 113810124972175) (lf 1116982328255512604) (lf 7748542329347709157414) (lf 113810124972175)) (node (lf 1107986675685179542) (lf 9150395795362336374814) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 64327403610195) (lf 1157533967026012198) (lf 64327403610195) (lf 64327403610195)) (node (lf 1135045111048782010) (lf 882783599270068238) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10330573015638421454856) (lf 1135006073083625524) (lf 1107994367903711282) (lf 10330573015638421454856)) (node (lf 4228309039) (lf 7527172396562072010796) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 6124958618387998687240) (lf 67626072694859) (lf 67626072694859)) (node (lf 3277079) (lf 9932963890) (lf 3277079) (lf 3277079))) (node (node (lf 270365) (lf 6346391609265000529936) (lf 270365) (lf 270365)) (node (lf 13893181639) (lf 9298140907827865796680) (lf 13893181639) (lf 13893181639)) (node (lf 729169) (lf 945830695518486536) (lf 729169) (lf 729169)) (node (lf 3293509) (lf 9224281846451064619030) (lf 3293509) (lf 3293509)))) (node (node (node (lf 92369178460297) (lf 783715955024183312) (lf 909834881834975268) (lf 92369178460297)) (node (lf 11879686289) (lf 9371720694350722990108) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 1157560353694859278) (lf 14027448523) (lf 14027448523)) (node (lf 16846315731) (lf 1107966881724022798) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907429036952849055752) (lf 1116982328389730334) (lf 852018) (lf 82209907429036952849055752)) (node (lf 16711622839) (lf 9150485867354883948574) (lf 16711622839) (lf 16711622839)) (node (lf 972894631594852500) (lf 17248911468) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2089087) (lf 1107963581578412046) (lf 2089087) (lf 2089087))) (node (node (lf 50029859676187) (lf 954865386523361338) (lf 7748542345840383574084) (lf 50029859676187)) (node (lf 516157) (lf 9150422829054728552500) (lf 516157) (lf 516157)) (node (lf 1126021967399051466) (lf 81372988211208) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3473693) (lf 9933062248) (lf 3473693) (lf 3473693))) (node (node (lf 3691307015) (lf 6198817661073102192664) (lf 3691307015) (lf 3691307015)) (node (lf 114912455614601) (lf 9150566961834990714964) (lf 114912455614601) (lf 114912455614601)) (node (lf 2105553) (lf 747678911399510028) (lf 2105553) (lf 2105553)) (node (lf 3457357) (lf 137447141048346) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957888523) (lf 756694357796782104) (lf 1126015363751493668) (lf 24740957888523)) (node (lf 64325255864357) (lf 8043699236229295472668) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 10805755926) (lf 5436465225) (lf 5436465225)) (node (lf 16577880247) (lf 891790796242845710) (lf 16577880247) (lf 16577880247))) (node (node (lf 115458788458643) (lf 1144006675268616232) (lf 129755660517446) (lf 115458788458643)) (node (lf 12752224443) (lf 9372080983420424912926) (lf 12752224443) (lf 12752224443)) (node (lf 14966907031) (lf 108862456528966) (lf 14966907031) (lf 14966907031)) (node (lf 1056881) (lf 1212452) (lf 1056881) (lf 1056881))) (node (node (lf 10478164982626875817996) (lf 981896879892283468) (lf 9224281872839343685702) (lf 10478164982626875817996)) (node (lf 1548449) (lf 9372026952319524274228) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 74773770305544) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 747680004871340054) (lf 3506477) (lf 3506477))) (node (node (lf 828759099802173576) (lf 6641584554839210524696) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 113813212455051) (lf 88520216551438) (lf 113813212455051) (lf 113813212455051)) (node (lf 581671) (lf 891789696731217932) (lf 581671) (lf 581671)) (node (lf 3375457) (lf 16778215450) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 4630585349) (lf 3449251) (lf 129749620686874) (lf 4630585349)) (node (lf 1433647) (lf 9371846792941266337816) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 141296371826696) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 891789696731332620) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828892453732493) (lf 774708756574732316) (lf 91266444836902) (lf 918828892453732493)) (node (lf 65425170161687) (lf 7822194193255813709854) (lf 65425170161687) (lf 65425170161687)) (node (lf 1728595) (lf 1318948) (lf 1728595) (lf 1728595)) (node (lf 1702429936701104218) (lf 129751902421006) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1252017190694215686) (lf 1080959579020197934) (lf 137454792163436) (lf 1252017190694215686)) (node (lf 16980091067) (lf 9298140890235679752232) (lf 16980091067) (lf 16980091067)) (node (lf 14564368585) (lf 6124949611188743929864) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 13288767558) (lf 3383707) (lf 3383707))) (node (node (lf 52228882882575) (lf 1135039058432458864) (lf 52228882882575) (lf 52228882882575)) (node (lf 1459212463588810756) (lf 9298140900131284402234) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1827023) (lf 137448081276936) (lf 1827023) (lf 1827023)) (node (lf 3391803) (lf 1107967979624480790) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293829) (lf 3359103) (lf 13556596772) (lf 22541129293829)) (node (lf 3288703017) (lf 8043492070646436053020) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 141296773840910) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047339182) (lf 945832895347048460) (lf 17047339182) (lf 17047339182))) (node (node (lf 927828394321764490) (lf 783715955963707422) (lf 945847188998209574) (lf 927828394321764490)) (node (lf 3825655849) (lf 8855256897381701435422) (lf 3825655849) (lf 3825655849)) (node (lf 12544200349672429731908) (lf 1318962) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727732084829) (lf 891790798524825614) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84122774184073) (lf 918834390481076278) (lf 1107996566926999602) (lf 84122774184073)) (node (lf 8523341871) (lf 9298140892434703007788) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 7305550239107557474312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424537) (lf 891820488291565636) (lf 3424537) (lf 3424537))) (node (node (lf 1319069) (lf 9297870661063897497616) (lf 1319069) (lf 1319069)) (node (lf 48933166964805) (lf 9372081006510169096264) (lf 48933166964805) (lf 48933166964805)) (node (lf 1827037) (lf 1125974681821446152) (lf 1827037) (lf 1827037)) (node (lf 3408201) (lf 82471157563414) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1138699) (lf 900809545336029200) (lf 1107993268392067108) (lf 1138699)) (node (lf 16174686353) (lf 6863008536317934354460) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 91270270844966) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727329169461) (lf 9529671694) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697059465) (lf 783718705078321192) (lf 16778215474) (lf 114908697059465)) (node (lf 12416524441) (lf 9150503881753393463326) (lf 12416524441) (lf 12416524441)) (node (lf 16577667283) (lf 17248993398) (lf 16577667283) (lf 16577667283)) (node (lf 14093889002893308837950) (lf 747680011448008726) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 50029859659787) (lf 1116994973108994106) (lf 945863680867319876) (lf 50029859659787)) (node (lf 499769) (lf 9371864822732938641460) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 675614714251886600) (lf 6241869909) (lf 6241869909)) (node (lf 3440927) (lf 10066542614) (lf 3440927) (lf 3440927))) (node (node (lf 100067236438178) (lf 6715326495137909162008) (lf 100067236438178) (lf 100067236438178)) (node (lf 7969930299079227113608) (lf 9298276022413756923988) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1876163) (lf 81373256646668) (lf 1876163) (lf 1876163)) (node (lf 3457359) (lf 945847186716147738) (lf 3457359) (lf 3457359)))) (node (node (node (lf 42333143932933) (lf 819744752580083736) (lf 135247850012708) (lf 42333143932933)) (node (lf 11363716799950966136868) (lf 8855419025868775440412) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965261) (lf 141297311449110) (lf 7583965261) (lf 7583965261)) (node (lf 66528440393833) (lf 1107963581577854990) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339626131) (lf 837764099630121004) (lf 115462277578826) (lf 99516339626131)) (node (lf 16778756283) (lf 7600869298665473605672) (lf 16778756283) (lf 16778756283)) (node (lf 999917878626533526) (lf 111061479784522) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2105585) (lf 111060607123492) (lf 2105585) (lf 2105585))) (node (node (lf 103914386137229) (lf 1144026466477916236) (lf 9224317901636362715206) (lf 103914386137229)) (node (lf 2105529) (lf 9150539923744552026166) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 7305658325498614562824) (lf 14832803997) (lf 14832803997)) (node (lf 3506479) (lf 747680009300525078) (lf 3506479) (lf 3506479))) (node (node (lf 828759099802173576) (lf 9371702677753190219800) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 981896882577490058) (lf 137449759055994) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121032745) (lf 1062926485121433612) (lf 8121032745) (lf 8121032745)) (node (lf 3490145) (lf 909834881834975258) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1006706695) (lf 3187075) (lf 11140382756) (lf 1006706695)) (node (lf 11879702695) (lf 9150512885654113337368) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871693) (lf 88520081571852) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366860) (lf 76973598982156) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 43433863553039) (lf 837759151358033948) (lf 7748515307749944885286) (lf 43433863553039)) (node (lf 101717107859607) (lf 9297933719155262193694) (lf 101717107859607) (lf 101717107859607)) (node (lf 22683533395) (lf 115459526115364) (lf 22683533395) (lf 22683533395)) (node (lf 140204713140443) (lf 891790796242960398) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 10671562903) (lf 837768497676632116) (lf 891820483057057842) (lf 10671562903)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 14564270233) (lf 7305541231908302716936) (lf 14564270233) (lf 14564270233)) (node (lf 3244303) (lf 15838904428) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550765582) (lf 1144050655733727352) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377247941) (lf 9298276008120105762874) (lf 125908377247941) (lf 125908377247941)) (node (lf 14966972575) (lf 1107960283043086344) (lf 14966972575) (lf 14966972575)) (node (lf 3440961) (lf 8707745990788493377558) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 950308) (lf 40134926016521)) (node (lf 7583703081) (lf 9371657643955939688476) (lf 7583703081) (lf 7583703081)) (node (lf 52232104534087) (lf 88520215904270) (lf 52232104534087) (lf 52232104534087)) (node (lf 13577380161131920359472) (lf 81373390209038) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1187857) (lf 878304192522305566) (lf 91267250585638) (lf 1187857)) (node (lf 3825639449) (lf 7600896314765679738910) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530389) (lf 17248600134) (lf 119311307530389) (lf 119311307530389)) (node (lf 114852675792889672658288700) (lf 909805197034340366) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094446217) (lf 981884785264377910) (lf 1126015363751493682) (lf 101715094446217)) (node (lf 12819325087) (lf 8043618181331607306286) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 9076437670186895654920) (lf 138003542139083) (lf 138003542139083)) (node (lf 3195163) (lf 1062957274131955780) (lf 3195163) (lf 3195163))) (node (node (lf 29140078370853) (lf 9371864802941729341456) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 9372026965513663807564) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 6124958620587021942796) (lf 1826977) (lf 1826977)) (node (lf 3539273) (lf 91262015537178) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1812062219) (lf 954852740864573456) (lf 945866977925742628) (lf 1812062219)) (node (lf 168229171789875) (lf 7600896313666168111132) (lf 168229171789875) (lf 168229171789875)) (node (lf 13893197967) (lf 108862456889414) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 945833992576516110) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559497) (lf 900812295390167080) (lf 13154189380) (lf 114910844559497)) (node (lf 1531963) (lf 8043735266125826129950) (lf 1531963) (lf 1531963)) (node (lf 16577667223) (lf 17247830066) (lf 16577667223) (lf 16577667223)) (node (lf 17114816703) (lf 82473305145366) (lf 17114816703) (lf 17114816703))) (node (node (lf 10404368998033204142090) (lf 954873083104755784) (lf 1107993268392362052) (lf 10404368998033204142090)) (node (lf 96718788214909369626001440) (lf 8043735278220454035508) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 74770146344968) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 82466727821334) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 7600770210677578252312) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211803272) (lf 9372026973210245202010) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 133056209371298) (lf 8707538819708075819020) (lf 133056209371298) (lf 133056209371298)) (node (lf 3277139) (lf 13153894426) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112709673787531) (lf 918823944382414872) (lf 107763280150566) (lf 112709673787531)) (node (lf 12617949332) (lf 9372026939125384740892) (lf 12617949332) (lf 12617949332)) (node (lf 7583965201) (lf 2105370) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 7305658328797149446158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 117108525703317) (lf 954857689941966892) (lf 135253487173706) (lf 117108525703317)) (node (lf 4094124077) (lf 7600896320263237877800) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568218308758) (lf 115459526295634) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227907) (lf 9933062180) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 1135020366734786638) (lf 8707809069770579001418) (lf 990879889489035404)) (node (lf 9445588753034933305504) (lf 9372062982216054931510) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9298154428528259072156) (lf 8707610875103090622472) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227955) (lf 107762206408726) (lf 3227955) (lf 3227955))) (node (node (lf 59926403915789) (lf 7379481339386699038744) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551710789) (lf 725157614459142152) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129453998121) (lf 7748380185467472363532) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457393) (lf 1107993268392067098) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p33389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c04c876d034127a6904835e93cb06f40f741a3836a068a4f0c3cb08d127761488f1093a3481c3a4486d8e2a1fea40ac1d105511fde5048a0504e628323b6c36323e91dae0ea822a8ed31ba43768b1c8e7f1c3c40a416f82de1bf62da874b105a1fc20a2d1eb02d9050e416876881ef043c01c8035006e03140d98099002a000c0008189028603dc1b191f5028a273c16882cb05b227544eb89e70dda1bf4139c32704e505161ba82b3021e0054018800300020b4c16b82cd05b6289c5458a87150a2a4428f814501fe2a3432a8505052e0bf437ec6fd02b90a5e37682770f121c343ce881306be0a5c33e40f7806200dc01a81890b5a068456580f6840b1c4c3fb85b481ef062401a8031002a004c00b80c7018a00dc0a185ad034227140db89cf0e7e0c6c07b81810af615f48fd89dd13d22744186920a81ef062401a8031002a004c00b80c7018a00dc0a185ad0342271439f831b036e273c435886d013203dc08189e123f62744102837f04aa27943b591e913ba15ec3b68182a3d3157c30492048edb020c008476b806200d401c810f006e273c4e2831b23f6274417f91e8840b1bcc37a86f713d2279c4f28561061a19442828607097608143f288170ed51cfe01880150026005c0d980c7018a00dc01a8189028616b40d089cf138a275439f876d23e606dc0c0837f0af615f412689dd13d22744184920a8edb062401a8031006e16b40d089cf23e61db2905c5650c164816102840d0ede1f463fc87d08edb06cc06280350312050c0188015002600dc01c85ad0342275439f89c5036e276c4e7810f06fe093412a824713a227944e983050dde027c4ef8597240a060c2aa85770af615f44f089dd13d2195c30582050d861db44008830a40b06dc0bc9204a4131e6c903c839106d481624185110ba527ae1f6854a8e7f005400180010dce1bc437986f513d627a44f383090ca60b0413b87890e1a1e741af832d0666057408a873f0e5b208439641a1806200dc01a85ad021e02640da81a103460d141a4859f240a27b404f89f2a40b0d94018920383de075e0de81d6a0cf41bc298906684e70bf415a825906be09cc3c4882d0f3947f624e880f82ca1f743a0c80f0e8147e624786488287005400981431bd947ce1b681f8984327a432989e6959f308460f837e93fb093418c820a8b5b043c50e41438312043c01c8035006e03140d980990026005401891f30b5a02fc0b38007011e06cc04c89fd159e0d9c0a18acb939e2aa61b281f88287050c8ef8acb01e6147c1838aa8a3db06e48ef85cb06fd2b3e8f6830123fa2b2e0dc814323be03cc07a851f0a422aa45658acf0582158c32a878b82ea09dc3a688170f15280e32585de93fb02640da89fd034116b6159836306d647d41778a89060247e44e782d1059627542d689d693fb27f40a98a02a3ff0c6413d51f382ce06240878035006e03140d98099002600548f9836306d647d41778a8923f2273c16882cb020a27544eb82591de147e618082b305a60b5c1668a85150e16b612c83270b5a09ca8f9c0151dde059c0c4810f007200d401b80bf013200c48fc809723e60d84900836706ca043c8ef85b90a3e068c0fc8a8aa3e7059c8fa8a1d23e547e604c91f906c247fc900c27b020947fe8ef851b04f6042a8fcd1f523f247f64e791fb849a07e28fcc1b923be172c28d851f02162a2c8fbc319049a0dfa8f6d1f523d20c4c8f64a1d8a2a477a501c3670132068c1a485b90b2a167c8ef8a03013e28728fac1b5034147ce08389db23e3145c24491ef87360f7a4fec3670132068c19f83490b72167c8ef8a0f013e27f28f4c2ef23d206848f6c9d902922aea544ca8905ae27628f5c75106be1c4c3d151e9836a06e44ec51e78af21b328f2ccb9196e0dfa8f1c6df0c6532ae6548cab06fd2a8e19d82ee93a72a8c0a489d2a3670e048d947c3893e1f0c3964c5b98b2316c1bf51e18bc2177a0a4c1b90a3e05228efc1b9029147761c08010a3b70fa48ecc7650fb9475e00181650d321d143f68824a39f0c3c8e751d5901e1c7a3cac8390f29474e36c86308dfb1cfc37e872d022d1b5e37485890dad474637486d6a39f1bac2b4835f02ea1e748e6c82d0e95472e377863f23930d7c3ff88010f4146ce26284a88e07000c0b287430e061f141f54d098fba208e40788228fc317a486747d590721f52383c7e10cba1c1c40545ad8f121e2c386870f0f3a1d341af85ad02e91cbe3fe872e8dff1bfc0024ceda3561d02382c0050e0e1c1266ec1c90dee1bd437986f10b8a16f4684864b0d521aac8d986310ce6148c16f854b0506116466e91b70bde33b266ec5ef19b934262f68d08a38f06240b280a90e7e1c76410871c9a1317a468451c58b9e16f42a384e908d11ece3d987c390421f6a3b2c80f0f851c2e3858764a3871ea43ec51a1800a46840e351c18ca619448dfc25f236a12728dec7ed0fc146ee3fe87dea37303a400851b7893e09848dac7e10fda1e0a8d9c6f50de20ddc1b4867309d60aa28d8c77b0ebf207c3af51af84da097a3c0c7fd0f0146b61f480050f8646ae40786fea35300740e147c18f820e523e3c7ed0f8d1f063e087a9903e1ea28d3c06501a202e28d2c1c5234700148d0c75f103e1be28cfc0650021467641087b2a33706f4115519988f608fc2ff863ea32f0dec1bb81d103e1) (ReplayFast.packedGroup 6 0x1cea57fc06900212bf637b86f1044e18ca57dc6f70de218c2538c12123bd2856187817493a7194c4e94a07942a281c67083bd19c5290637b86f1148217ec5384a418dee1bc45208bb295f32bd43f74af78b6a1c9e39b88170fe51c4638887268fd71c543f54af590721d4a579c5cb0b7a03ac07484f695530e042f083a6952304d451081749517126c544d1b504b9286e0de81f0942b281c1e08a14941f1bdc37986f1141e286c5f44a718c022c6a520c5fd1615286e3048b3c941f1bdc3788a0e942b0eec6784a0f8c0a182c59c49c78ca60c2413a86810f1220b440949bf938e0712395c7150e5525e60c48c488d7b25e450a89790de21bd45e086f317861bdc5df85c506fa0dec1bb83711662181c68285fb0bfa2ea458881f90062012c4df8a0f14e2060c37b86f1177e26fc23f89790de62f0c598860717e60c3411d86e700da024c52080cf00ce1c8c50d870d10561af2543c5fd19991e2e0d7878a950b173c1be837b0096039a4bcc979142f1bcc37b8a170c4929361ca8a19938e070a4bcc6f70de21bd45e08bbf00da25e40188a41148a2d5c1608d0717ea17ec2fe8ba91622012c02689bf1432090423f850d13dd29161bb837104f5290637a86f117821bcc5e1837706e2194c3288b5717720a04081810114e228640d78569061e05d428682c7026a28863a5882d0e6925e637a86f117821bcc5e18a210ca625e45ab4a218dee1bd43788bc1177e0dec1bb81f9162217f46834a1f8e221ffa4bcc6f30dee189403686f112f225dc37a8bc117860ddc1b8865105022ee407d8103020229c450c81af0ad20c3c0ba850d058e1d2c3868735026a27cc588803b137e01f40084a1b8d1a1bc43798bc30b8a16f41b8836905ea153c5c486931779285e1bd8371041528561bd83710419283e0b381fb0c0e01c404b8c2e94171bd43788672940f303c60683b9182d1d9e38a8766940b194468649fb81d600424fbc067002127ce1bd837703f127c638988030c7927be06789ed8e4a1c3c39b81348fef1bc437a8b7f0de62e041bb83710fee341c329827b1691279e34682f493b7090423f864093a70c2436149cf9026272e416882a938f1d8c3d7c7ed0f5d220e38a873c8fef1bc437a8b7f0dee17c45bd47df8b8a0df41b881828ed71bdc379861e8e33127c2d6c0050fbe1ff43804045800a011437c881f0e310a5e297849c85131bc42ce85d284e715c40c141a1867e069a0a2c14506060bfc526414594920c3453440f78912285a063c6fd02e90236378863280730da42de81a6806f00e401a8037018a005c00a803101ee06840638289138e1dac4e381b305a20b2c16c85ad013a023450a86ed15061fda046c145163a0b6416582d106e60dac1598883140e282c50f8a1b0a0a195414b8305061227ec0468a20828b145c0a282d905960b445038a0b143e1bb41398a83141d16b616c82cb05a206cc4ea89d70b5a279a046c20b041a023430c83a71f85271e0d982d305ae0b3416d89c7013a272c57a8af916121bb41398a8315f9272e16d82cd05ae0b4c28f814516262bdc57d86ed04e62a0c57f49c785b60b3416b82d3150a2a1c54885ad8dda09cc5418a888513068401c8035006e00c414485ad0ed7273c04e89f3163a27c2144c1a1007200d401885ad051200c401a8039034216b4546876a83ef091c0e881f68ed7043c58e89d282df0c540b6c1b7030105162418aa8818f068407b8039006a00dc06281b30026031c159814502da27c45458a4505a60b6c0ca8af502de2c220b6c2b305a20b5c16c8a0513b6272c5838a14828b031c1b983630566068407b8035006e03140d98099002605b452089cf10de271c04d8195013a27b44f989f7028a0c1c4f782c90ed527de374862f13ed2906159809905a60b3416d8a4115e20dcc1b1876a95e30dcc1b1919a95070dac1b182ee948306cc541809b032a2bc4520816f15e52a0e5138a8515222a1c54183070dda0cbc0a2416d81ee05b47734b07832a05be18386ed028905b606382d705a203dc05f8013002a00c4082810d000e47c40488de0818f068407b810f007200d401b80c70366004c018816d18f627c45458a4523be065c280851b0a422c1c58485630dda05ba63dc16d0342043c01a8037006205244e7809d163a27ca63cc24504212c76241851115530ebc1ee4a1787360f5a4efc5170999274e4e989de9427373c2f48dd493c30e04241859113fe27842e983ed0a2e0e9a506c6f723f128262de85bf06fd28061cd85730861192637b864893a7027c04e89d293ff15ac2b683a693f33154629837e82db2c740d08039006a00c40b6828993b6026c54689fe82db0a240b649df93be026c50048378f3a0d7a0b6c16d000e03dc05f8013002a20dc63d8c79141920de07b80151dca0054009801701ee02fc0b680071f862c74086839b0122378a0b6c16d051300c4554416d963a068407b8039006a03140d98099002600548f989db1396026c0ca8197013a27fc50991eb02da27e463d8c7882db091c185816d0e921d2c38b870d106e1e7411581d10c5e282450b86e923a20a241af51f3963a03dc0098015006247ca4f0c48313c2174a8f9d1eb1dce041c63d80bf18f247c404b8de098f331e48fb51eb820a3b928f4c64f0a9d2c7601885ac95970fb421a4a8d848e07e2506c08f1bc11db61c083a48343)) (q (ReplayFast.packedGroup 6 0x1bcc5f4830f0ad206bc16f818117aa19440b8874d19061c3c8db80fb8fca12e2062c6f70de203ec5ea83690b7a030c087837d034a2bb40a68b9d031a0dc44f380c481f71bc437b80c3021e0df42e583770302288c0a386f10dee0da42de80c3021e0df40d28aed0302288c0c487b701f601a462640fb81f61bc437b8999133600420c0c6f10dee16f4061810f0de62fa437a8be70dce172c2e2850d058e128427c854d0cbe1a3413a8653030109d618785690d7e273c33e40fb8de21bdc1b485bd0186043c1be81a515da05345ce818d0de62fa418785690dea2f9c37385cb06e20bcc346854701de03145ea80fb01ea2dbc51186530582143435f882b09f20666386865f102619f2062c6f30de21bdc5f4830f0ad206bc03e86f517ce1b9c2e7837d06f6194428286bf105620bc419870d0e1e1c4c39a87f10fca1d442da84bb142a101c35e83ed179211cc23789c11766039c542804900622c6c51182c50269030e37986f10dee2fa42b480c30e1a1b9c37a8be71056031430189d3030329145b740c580fa309c66786f10dee01f41b8837b042a2ce40ff8c9881871bc437b81af00fa1bd45f385cf06fa0dec39a80c31446143416381330062039c4e0803b0189030e2e5837d06ee030c0a387b718ed049609b8c6481871bc437b879d0de62fa418781af00fa1bd45f386e70b9e0df41bd811f02422bb43fb82bb06620d7c061813701ce270411e80c593e62c6a061c6f10dee030c5b786f517ce172c1be8377029603144e0818118c9031603e86f70de208f411c8b1b13fa2ce2061c79d0eaa1cd437986f10dee2fa418781af00fa1bd45f386e70b9e0df41bd8653058203e451181250b4a14245d98c77023e048457687f706620d7c0cf809901c6270406286f70de2172c1bb8353047a030c58d819f009a2bb408f91de818b1bc437b86f517ce04942848bb30b4a1cd407c8a2305821e743aa86f317d20c3c0d7807d0dce306c08f812115da1fdc198835f033e08f40628b1b009a2ff20c0c04700922902092c6f10dea1bdc5f382c10de62fa432986e710261a0439a80f9144631ac09286f30de21bdc5f486f517ce194c63b86f10dea1bdc5f3826302ce01f42e7837d06f60ddc09b80e901ce270403986bd030207e452041818b9e172c1ef839b0215049637886f50dee2f9c16086f317d2194c187856900fa0dec1bb8c1918361e2c09b8bfd03f2078c58d40f9858206bc286813080fb1bcc37886f717d21bd45f3806d00fa288c0d8850d058e03e451085c506fa0dc40c080f90de61bc437b8be90dea2f9c5228b6f0ca626644cd8199002203a463b40f98de61bc437b8be90dea2f9c5228b6f0ca60494576807d14460b1c286806d0dce0ddc1b4810f02221fdc156865f0cfa204c386874b04ea03e453f4275836215a450a40f98de21bd437b8be700fa288c163850d0dce1bcc5f48a4516de194c087812515da04443fb837706d20ab432f867d10261c344158789061226644cd85c506fa0dc40c082750332004407c8c9117aa158435f868d05d21daa0ccc6f30de21bdc5f486f517ce29145b786530102020c59c862503321af2548c1b115212c4e01881f89623172c2de84f88f3f0d7c099879f0e6f205c39b4125940a1bc437b8999133604940084a2194fe15a450a8a210261282e3cf835e824b16f41be8369024a0692502c37d00ca00e24f7c5c506fa0dc40c0476b85e62e723a9c6f70119046e0d889ee81e71cdc40b872480fb01b403e811b021e1bdc378899913360df4008876b00ca019c079803914fe2bb43a987b78de61bc437b8be90dea2f9c328865317aa04045b747938e2a1e4a3b5c07d021e01b437b86f11332266c1be801100ca019c079803914fe2bb43b5875396221bcc37886f717d20c3c2b481af0dce17142de83310f6e05cc3a487510e2e1c4c3a9883303361afc2c3868d0a9e2f7a3dbc6f10dee0dc41b4814d05de2e723c7c8390f1d1dae37886f70de62fa437a8be70b9617143288bd5099a1bc437b837d00722bb42e785bd094213a45ef8469029e2f2461b8c870882321203ec37b06ee0dc41b4807d23d903ce37986f10dee2fa437a8be70b8a0df41b880830102060435e8625167203fc3058a0517a901f603686f70de226644cd807d00220df41bb85cb028e1bcc37886f717d21bd45f386e70b8a16f41b480eb01ea03cc07881a517aa2dbc53f8aed0ac219441848bf5142a32443a8814f0e262f7c419854d0d1a1afa03ec37d06ee172c0a386f30de21bdc5f486f517ce16f41b4806503522bb403e8a7f01fe020c0408bd50d7a189459c86510333182c686407d835a01b437986f10dee2fa437a8be70dce0dc42b4830f142a1d2c386879d00fa2ce40cc8b1b058a08dc1af833106561fdc5518b9c83331bc437a86f717ce01340238bb3138208e40cc407d8de61bc437b8be90ad206b40368a150ea21c4c419874b0e1a1edc391830f00ce019401886f517ce1b9c2e785bd06f60dc41b4807d010a270435e8479019e0324119823d013a2d0458d8bc90456013423481d117660ea41068509078a180c3b580c70d8617540c886771416324a0ccc6f70de21bcc5f4856908fa1b9c28481af0fe216d43ce8723061e172c1bb80cf019600c401e819914460d7c8ef82bb162304843fb46fd835e053c2c386fd02e52c2e40d8b078ff2) (ReplayFast.packedGroup 6 0xe941e282710de61bc44d089a300210f165798c64874b01fc01c80990de61bc437a8beb00fa173c2e585fb0bfa2edc58f83dd0736012c01883c7009a2f0c4e18a2508ee06a60d981a884e301fc01c80990de61bc437a8beb00fa0df42e785cb0b8a0dc40328183150206bc66685fb0bfa2edc58f83dd009600c41e3804d1386289423f81a9858e14344f680cc824b0e841d285e1086901fe03f807d0de61bc437a875117d501fe1e686f30de21bd45f5807d06f60ddc0fc8a87163d00e637986f10dea2fac03e837b06ee00e403f8125189217ec2fe8bb7163e065e1e681f8824b01fc01c86f30de21bd45f5812509ce1cf20caca19072d049603f8c41189a1bcc37885cb0b8a16bc622407f832a1bcc37886f517d601f40cb85fd163e01f41bd837703f200e41e686f10de6012c4e183c7024a00c437a8beb009a289428682c7023601fc37381b3026a27c439d41979a0e329437986f106ee0dc413d8cdf04da2dca0cac03907521bcc37886f517d601f45db847b0bf614243b583c50f76200439c8bf1032a28941638134832b1bc4379819516e601f437a8beb176e17ec3b58c6517e2305c23d850900720ea41e287b9102e1fcc373837d0b7a0da409b810101fa06a46398bd915022bbc0cb85630b6906563b5807d0de61bc437a8beb176e17ec60b8c6517e2341c652847b0a1200e41d483c50f76200439c87bd0ff21e8c4d089a30dce0df42e785bd06f60da4160865504e204d45ec8a2501ea04dc00881a918e61e24577819501c60d7c12089c28ed71bcc3788bb706fa173c1bd8377006203944e1803f0ed51cf66268c490cee313a2d7c4cb09662f6203fc06d0de61bc42e785c50c061f7c21c8a8100e62f0a01cc5cf00fe172c1ee80390de21bcc2e7837b06fa01fc07289c30dea2fac03e8bb70bf6312460b80c1185900e601c85cf06f60df403f80e50de61bc42e585af096a0f5c5038bb68b5f1bc42e786f70b7a11a431844b588320666033809080731bcc37889a1134612d401c8aef0332004201cc37d007112d625a89ef00fa1bcc37886f517d62edc2fd80e90f6d066637886f30b9e0dec1be807f01ca270c03e86f70b7a019c040808308d22cf43128bc3179a18240cc44b58b9e01fc2e583dc80ff1bcc37886f517d601f4018807f0bf617f45db8b1f078e01340258a2513860b1c286847f023601b403e86f10de61bd45f5807f0bf62edc2fe8b1f0096270c02685cf0b960f5414084b5148a1f7c08644b580da1bcc378837d0b8a0dc41cd8bc300e60ff60c18a8085031bcc378837706e231ac1408c5516e609b462e412580621bcc37886f517d601f41be85cf06f616bc2d5847f08ee270c5e180e300960124045808900da2c7c5128b3d15020b141858a9080ff01fc1e3807d0de61bc4373837d0b9e172c2de837b07aa049431f847f08e211dc4e18bcd1786038c20c8468824b00c437986f10ffe20041fe8a25024a1eda1fec73910322fc437986f10dea2fac37385cb0b7a0b1c286867f0266197c08784fc878f01f437986f1047e090458f804b138501fe37986f10f6e01fc0928a2480ff1bcc37886f517d61b9c1638bb70a1200c43db810f036204cc03e847b0e7a1e9c3fd837d0b7a0da403f85b5078e069c57743c798920644647407f80fa1bcc3788bb708f600c437a8beb0a12043c0d882c702661cf43d387bf078e0e24373873b0ff2206c340812b1342268c1be85cf0b9617141bd84b517b2134c07480510022038c03f806717860ff467c47b78de61bc42de836906fa06a45778c4918e60624647479d90061ca63fc87288f17090423f80ca8f131bcc3788a0500ca2bbc4bc8c8e8ed707e458f475595e600423a8cbb70bf633323a5c569142a1c5c36140c58dee1bcc06286bc8e2f20cc38ac7f90ea11c4e1b8836905dd09d613a8a7d14d6056451f427584ea2b240a78b988e1f12842a5470d98fe336c1748cb88cdf1bcc37885c50b7a153c2a5864f0d5514e638a875c81871bdc37986bd0c4a283c06144bb8bfa0b1425cd1c90c81101e03e86f50de22e842fe8b0484eb054c0a68ae883030ba48db40c38de20dec1b88c2f0422030c4d580791375030e0398075149d01f637b86f10b8a0df41b8807d0186060c53f40fb879a0142062c625141e30ba061c6f10dee03ec5ea8c7f018a030c087807d0dee1bc42e785cb0b8a16f41be837706d20694576814f17be152c0c08a23028e1edc2628c3119ca33ec21884010d7903ee06280c3021e1bcc37886f717d20c3c2b486f517ce1b9c2e285bd06fa0da4328850504ea0694576814f17be153c2a5868d092e1afc417870f01f509d637886f50dee2f9c28286f317d21944062830f0ad206bc03e86e70b9e17140b8874d0ea21c3c38987e5106612ec361838908621af42048c308333027462540c587c21bdc37880c517be1bc437b83690b7a030c087837d034a2bb42c3814f0de62fa41878569035e0dc40b887490e2e1fa429c868d0d261daa062c0c3021e1bc437b85cb06fa0ddc06281991446051c3db8c908333031437886f706d216f4061810f06fa069457686f317d21bd45f385cb0b8a04443fb827503322f54250854d09f219bc3554199858e14341878569035e1b9c1bb83690ca205c43a58199055909d606186f10dee0da42de810f06fa069457681110dea2f9c28680c50a46))) (q (q (ReplayFast.packedGroup 6 0x305e1a481a6981f013416b814a981b0b341554a05842e28125fec9cb106d2fd61ff839907d212ac29184a897e70a0c0ea4bf1867e0bba5f5c01b17512fa618882ee97cf0c64122837e97c7007c5d44bdf991632241bf4bd9844a478a5eac48b0c912f362598f0e9793146c0a34bc38a2a13d25e0c13702112efe24283b0977b27a436a4bb98eca0fa259cc5ed16712ede291849c97670ffc1cc4ba98dfe2cdc3b283e6974f09845d2c7810e012e8e6a080171de52e8632784a909aa2cf25cec45115f12e6635886a917130c5c3664b87863a1b325c0c2cf0d112dce5b980909683193c25483a10a862d025bfc29504c12dee2f29068965f2cbc1d842b18bca461a157c2b106c60aba5b9c31f04192dbe29184a9095629ae535839896af03ac26184a893a7179481343e793a60f9a5a4c2931aad2d0628884fc967b14f42a185d2967317ac2f290a88723126c3ee87d90eca1ea41f389d307212cde535839496630fac8ec849c965f118427c4b1f86461aba4ffc53113fd2c7614a8a7c963716b424d4b19853200b408c4b11879a1db2582c2c70f492be61e483b093df00544f74af38fb62bbe396811895db46ec24f4a878eb60d7a542c7d70f452a06291849e94ff04dc02a4a7d84da0972535c7a90009293e14181d903a9291633b865a9483007c3824a3f8e0a1e0c12e4a2585960ab2511c5210211288634e85de94331b7431848139026272c35f4a178cb61fbc3bd4a1588520e9a507c78504b9281e24282550c91281614181d6940314c41d8843b13ff0fac4fed1d9100127c61e683a093df008438249ed844e074a4f3c4650761276e19086cc93a70ecc4e7c43b0761271e8d881c6838700640e1482d8966126a410c137020d207e1028840902b126c8e1839890131e143e4480788760faa400c531093d1ff631e87fb943e1e8a3fcc56d0a990f1e0d683c6897708fc25d40c7835e031a3ddc47d0f7504961c08124818b06c4062474b835e1d2a3fac6eb138d1bf62ae86fc8fdb06bc8e745af8abe16ba39ec6eb0e791e9e0d78a148f330b2c40a46818dda1a0233fc6ed0cfd05ce0d7817282e306bc0b84175835e05d2369c6e90da51b5637486d48da31ba436840c98366032233ec6ed0cf9033e0d980ce819706cc065463b8dde18ea320c6ef0c8104d60d88134825f06c40974131836204c2096c1b1025904ce0d881328d7f1bac35f46c38dd61b0a360c6eb0d8118f6377863c8ee31e9c3b8475b8ff21d6a121c79904851c263cc87088f0b1e643c247478f321d1a3a2c7ed0e891cc63f687308faf20043eb47cf90021f3a3bac8010ee91f3641687cc8f2f20b43cb47f38ffa20223a1c7fd0e851c6e410871a8fdf207c40345b58ff616d23d1c7f50b691e863f985b48ef31fbc2da435f8f460d7a37cc7a106bd090e3bc8242800b1be400247098e12001237dc6fb0009270e1c0919e833706b40cd419d835a0672066c1b30199067e0d6819e8f7311ec3dc47558de61d523aec1bb0eb901fe0dc807e8e4f0e04393428186120a023c5c1b30f150ff62ae83fc93831bbc4ed49bb870227fa07bc51701ed09ce0db8272834306d40d049ab891228024d1c6f323cd266e16891fe81cf06ec07340e183760382072c1bb01c90e8e1c083a281c706ec071417f836e05fa0bec1b702f9060e0db818287eb0e141fa41a5836a06921d0c38107410e9e1c083a690db1bbc8cc43b187060ec2254c38709510fce1c283f287f30e141fc414b8372052a0a3c1b9028d074e0de81d287ef0e141fb46cd8de61b32345c6f50d1507560de81d48d131bd434446878dea1a1a342c6f50d09069e0da81a68dcb1bc437246cb8de61b2a364c6f30d910f6e0dd83da8e7706e439d47a586be16d443687a48f371e6c1af499986be1e9c3d2497980ca0344049483981a202d238fc05f0e3d1dce41c8772905719cc15384f68e031c0400242118de61bc410841c184da070240bc6f30de2151c35447ff8dea1bc403e8be30bfa2c623fbc6f70de601f45ee869117251fc6031853507d51fae34d8d09093d1fa634a869300711f9637986bd170e1a3c5c247df96561a4459b47bf813a027c55247bd974e2cbc3038ba48e3f062401380a9000a46ac38f47bb807a08e4038811a8f731bbc11f85ff0c811ede2cc84f48f1304fc08443db8926095c07243d987b217241ed476b891215b42e9463f8dde18fa3aec49101c51d562ba86c88ea31bcc16a8688830b06dc0c2473d861e1b0239dc121059a01fa393c5e107451b9e28885970906174a2d7c38b08ea103229bc5b515f2067a21ac1590d2609647fa43fd835e0c040a98170878f066c29b87eb0eb90f160d980730ace05d21d2c1af061601c40ba437d86de0db4246808901cd0a0637585610cae1b0a138c26d1e5105760028ced02b90316163850d0b6a1c9c098407f8a2a051a01cc07f050200e403286f30de226844d1837106d209c4008407f8b8a173c03f80c5086200e403486f30de226844d1837106d20044140827181d203ac1778ba30e1a2c44108c64b0d55031637986f106fa17141bd83711786285c1088b3d018a01e41fe407f8072026437986f10dea2fac03e85cf0b9601fc1d28bd90a0a09c42fd85fd176e2c7c1ee804b009a00c41e389c3144a06cc23f80cd058e27b2138c27100fe1bcc37889a113461d5463243a580fe) (ReplayFast.packedGroup 6 0x461e0ee87129f8733040318c7c9e5332f41dd8c089b9f04c4688c73714150bd61b7836705e91afe18786be9a1b117c05b4d0b86ea0de40fc4d0785a20b240ea4d058baa0c6418e86268e1f15ac2c7870e842714cc24f420f841e0db41094d0380aa013c288849105f133f6120847f0c7d13fe163850d026603cc06644fb89fe16e427d4cfb8ba217341ea4cf98a2213d20fbc2cb03ed33c6163867c871f0e3c24d4ced8a661272672c55109c2153a671c67309b61a2a670c49b19bf470c1cb4755863a1d5266ec065044602d41a281d699b701a422d83f499af28345df864899a70ec428883de999f117c1fa4ccd8a261a12664c2a303ad330e24880e4997f0b340ea4cb9869a16840d34caf87720e52652c4b317c1326636686ac992b0d1c3724c938c62324631b8c8f84961922645c3b118bb163c62e4c89859a0aa2643c59b182d1bce24e86f3148932163a387c8990703040214c7f844e075a21bd12b0776448a219c4370b8610ca63cc047029531de3398c718a261a2a635c2d70251319629783ea98bb144437343eb87d6313e8ec849e987b0a8417b4be7882a0f2c17c4be58b3e168431b4be187322f768e1849c97b7166c0d14bbb8a1e2ec62cb82f8940f18cc31b8a0703a52ebe2a383f6832b00740ca4ba18c6202c43194b3d8cd62e02596c50f094213e2581c2d90d152bf619382b5106d050e0a1820095f70b04329867c952716645494a998176049e2cd8127068a0692549c3470ce21b924f9c41707e927860bb81048a43148434549bf8a8e193c1fb8007095120661a586308fef15b42b984a88fd317040bc84c30216041c16991de8fcb019c20e83f4807300e45f3476b80722e8237bc03916791b9e01c876a8ba700e4373437f8072278217cc0390ba50bde01c837e84ff0bdc1b082f884fb09fc1b5827c8073319401c408d811a2b9a37ac14f14d11bce8de880a8de31e1412f45cf803a26fc1cb45c591da23a430388d48b7b0ce436a454989662052203c58d06721e921b8d2070da90da65378ad3029a2e12108ca291532054c549403998ba00e42e285bd04220da4641854a86d31bcc378837106d20bbc35642118422336a1bdc0d100a105ce0b9878b0e221d3a1bbc2c70a1a19fc31f8a1f1031084662e821109ce2ec46664211999a084466780390fd2171434685bd0a92330c62e82110b9e33242978c77080e1fdc5d783770c0a0dec21783cd13e50dde37b86f50de60dda3efc63f0f3a033235ec29104b902365cb814d14f500e60468039198517ce07591b286ef2f842f88bdc807300e404685c50b7a0dc41b4837718fe336c2a782f50a6a1fdc1bd8afb175e17cc666437b8de61af45dd86910fc900e61088ccf011a1bdc37985c50b7a0dec1b8836900720834669837719b61ad42a782f518fe14d45ee86090fbd0dde37886f30baa1aac16f86a90a461bdc31982170c6210ec04685c50b7a0dec1bb837106d233742a58c7f19562bf461e8b6b16052ca6298849c95f7023410885cf0b8a0e74217482b8eca205e03183ea8ea700741ca41818f020972046c08d0baa1bdc3788c4f0c6632fc63581810bd6335a2e5c5d90bae46e20c0c6f50de2172c2de882a80fb14cc0c0403980fa181401c470d80d202f2046cafb1652148c21d808d102e2cb43a982170e1a31c463f8b6b80be009c8e34b29811a205c37986f10b7a0dc41b481a505ea1c345968cdb18fe31c40c48b28965b2bec22f8c3c96532b0456383f18d1e2b221e3c05f166d02360468afa8187019c20c83f4811b03b40878817092e17642eb82110dee1bcc2e785c50b7a0dec1b8836905e20044034806707de0fc4386808d034e038c63c818301862f945948b2d14922cac54985650b0a1a3c0a78339078d2936106808e8fd31bdc37885cf0b7a1fa4318846915fa179c2f48cae8fd32dac3f48bdb09ce29325edcb6b0fd2340c2e285bd0a9233f42fa86f70dea17cc5ed853119291fa63f4864b176128060318a009907193c3f4c3830fd231ee0de85de9863197c3694c278c9613e25f2cccf193207fc6134b6b8d1a17cc03e8b6b0d1e17d437b86f50b8a16f42a78bda96d717cc37b86f50de62daa5cdc19b0a7216d25b5c5f517c92c5e00e8398949b2c5c685421184223332389c01d149919be8e1849a842331946618bb117361c4c10887530cde31ec5b58cdb232e101a5b5c71304221bdc37a86f30de219cc2ea864d0c42336c203899b19a6332437a86f30a5e2dac5ca8653172d2dae37a86f30de22d9c5b48c3116d531ee5d8871304221c32337c71318ca19ba5cdc37b06ee0dc41b491e4962f17946884b03a38a31c23ffc01d0f81101e58184068fd31d4c37b86f106f60da411584650c61101e20387e90ffd2c0e37b86f50de62c5c3f4868f17362e7c2fe8b02962f1bcc3fb8c7b0bfa2c5c3488b0098f71bd43798be10d222e5263bc37106d20bd25d8c5e519ad2ebe37986f117062ec43488bae98e730bc31e4c6b8dee1bc41bd83690456117c3184c65989e317665f85e71999205e327881698ab06f45014a8984da2a22627c6f70de211643184aed95da1eb2626c78304c1312e25084ca9893017c3824c45a37a310625984988247048c0d247f585821fd261bc9c10f3a1e2a618c691238130be50f883e985b019c20f83f4983705fc0c1831b021130662bb83150305)) (q (ReplayFast.packedGroup 6 0x63c13a86e902d6161c40e82e30b9a0dd40d5836f0b8e1b54420878b0d961bd42ad82050a1a1a2c533478b86de171c64c418f836e02ec0a785d106f2063c3248a64831f05ac05d818f0fce06ec0db814f134e294404d847f04821bbc2c3881d035614343c582050eee200c10c85e90c7d063e05d81bb036e053c4d38587103a18bc52f809d0f16063c3f3c52d14cd063e286818e8f1706dc1b785c70ab61b34534418f837606dc4d3847f04821bbc2e681ab0ba208143bc85b510061f54395863f089603342fd83a900620f7452d416b837606dc05d814f134e20740da83530672063c0c58335066209d45288a570c5619a45328a6708fe13fc01d87e7148502ee05d85d106f205ac9124681971618b459f45bd8b1a16f20c9c8130d0105ae0dc80bb14221ae45ca850d058e34440db8a63037626f40da8ac103560dbc1bc824108fe064c0b5830b041a2caa0c9c1b9142206ec4de81b51582063c0c58335066213fc59f8b75006200ec0fb8b0082d7064c23f82410f4a0d7c0b58729160e1e2c0c48130832709040c94dcf84821434163830f2436064e0c9818d1b9d486e187856908fe090428682c70f4a062c0624d11817617441bc86ef244929e60da8ac1036e0ce419882750cd22dd225bcb070a1629ea05dc2e3037606d40d581b713c629e40a68301136a02ec2d285b10a1a2b940a8852d04ea2fbc16184b713310b0e2e681b505862c0c5474bef8b9a0dd442182158da6197c3444151836a06dc193832d156a19a413a40bb836a29e40a681bb136a0c044f181b702a22a3c01d823d0586344413a80bb15c611fc08d81b5036e0dbc1bc806d00e2085410840bb837606d44da81ab0c5218ac56d80bb154a11cc3df832917de486a688c9e3058606ec0da814d136a0c040d586e9065a34420a8c1b514f205344f1815105720b1c55a8ae5141719ac2e683750d1119a62e683750cd21a220a8ca79029a06d40a88329064e2a9455a87e783a20dd41bc81f082a329e40a681bb036a26d40a884b7848212da0a8c1ab14f205343f3830114161cdc4f18151026948b6303820d042129ee01e81348fcf06d437784b7a43a2b8a0a8c1b514f205342e8837902a21bbc3248ae282a329e40da814d13c606ec4da803302a200d438487e3007a2b3401883010b9a06ac0db85d113320d7c3f38715078a0da425b91ef15bd12de2e885c70ac605d403684390712127c25b4a79836e0dbc2e38a790d9a29ea589cb130269344601d823d1a2204d2914c03107b9488633086d294f306d40db8a370656278c18186b914f20b1c0db81bb135206ac2e883790c9229dc120847f239606dc1bc85d10c9217c453b46b98b9a0dd4345452d8b9a0dd4293c6670d110b8e2df83670d1a4884372866705c50d560da81b70a4d0b8e91085c706de1a3436581b5036e0b8c1aa852782b2054c3498a3c86ab1a342df83670dca197c0dd81b714ce0d5429389c9029e269c23f847314ca18a452f4527903a143416385c706de1a3436586f50dd614b429381bb035606dc2e88379040a206c324867d0d721e944ec814f134e090453249d9837606d44d8824115850d562e3836f0d1a1b2c37a881d0b7e0d9c372865f13b20d52533c1b5036e2b140a78a668deb06d40db86f493b306ec0db89c9029e0cd44d38a5108fe18ac53249c9837606d44d8847f08e62b0c3148abe903b06d40db81b91392053c4ec435586a60d441aa852d0a4e06d40d581b70ba20de428682051036200c324867d0d6a18f4561814f14c90b8e34685bf06ce4884372865f0b8e0dbc36581bb036a06ac2e883790372192491582e3158226f45cb8a11172a2e4c375830f058e1434120847f103a220c4cc818b02610b8e0dd81b503560b8c17389e3029a2b9457389b524522b8a915c1bb035606dc0dc8a6314f629e44d489cd14ee0b8c17392298dd60b1c286824108fe266440ec81d100a19f435a863ca44f29e40a68ae4a44705342b48ae693c706d40db81b913c605344e652218b8e0dbc34686cb037606d40db85d106f209d490b9215137a48841209224a44306dc53185c706de1a343658b970ad20c3c0da8ac10b1a0ce437481ab0ba20de491089991086474432f9223244b19245c95223835606e450881bb137a17341ba847f0f4a14343448b94a44306e450885cd243f0dd415c82c716ea2e543358688a43b17441bc8648a437033490cc7110df12a1e08882b9150e067a90bc1b5036e1a54348808ca42b06d40db868f0deb1bd456352138db231da908c41901860fdc66d837f0745483e2b9850f05f129361bc836f036e06ec526520d8ae205b2905c3b10766338265accb51dfd20ae41587dc996b12cc7794c13836206b408b4c07996a304c0ef8c06996b07740f18cb4a4130154072520585aa1a2a8fdc24f01cd47e602f8708a3ef105c1fb51f3854e31fa4ffc06313fd09e618c8278a3e30c84122820aa3db192c358480f842614cc40751eb87ee12041fc51e78efe1f7412f849d04c612ac08551e3841e23ea8ecc5a10dc9473e1e5876c9777120432787f70c9e2eec2544d09893a342434c51c793e616441fb413f827e013a8e2c5e71855070e0ff81c2a38306ec0dc8050988312cc66f8c40994b000c65251b38966319a8d8c291236d46ae0dd81b5016d32ce2f78cb2a33706ec0da919988b602da8cbc1d9009d) (q (ReplayFast.packedGroup 6 0x50c531808d06061bac0c781b5146e0cac0dc89cd037626a463e81ab03ee1a4413a816914e602742c58a870fce29643348ae882d31a342df8367036a06dc63e808d0286298c34882750dca197c2e6837502d21a2c91541f7836e050c53183030dd606d451b832b0372273463e80bb0c0617341ba81ab0d8220a441a920713320ae41638a5915d219a413a858d0429063e0db814314c606d451b832b037227340dd89a918fa02ec30185cd035616cc2d5847908fe11cc1b48a7714e61854308808d028a05a4360883513320ae416385a914b105a663e81b5036e1a440a8c62904e9050e63e80bb0c0606d40b489e3029a063c161814306a20b9c0a88ae90a1a110c04692230e7a20bc39b813518fa05a40a681b5037626d44f1818f0586050c1948aa5064e07dc55a444398fa05a44f1814d031e0b0c0a1815115d214340da81b7065a09d41948aa5064e2ad40dd89b5060202ec30181ab0c5629dc23f852d0422187456980730ace1a0440187290fa20814065840b088618bc56d4681837606d44da85b188fe204a296c47f00e208043b78729019e07de018803b03ee2a3a161c1bb036a31f40b4814d136a02ec0db86ef0dd629dc57386110c262b4c04b807317d9063e0dd81b518fa05a40a689b5046609045528a770c5606ec0da8c7d02d205344da824114ee02ec0db82390422184c04686ad031e33620a1c1b518fa05a40a6830113c606ac0db836f0b8e050c2d2850d15d214b4161827513322fbc34686c9242d050e0da8c7d02d205344f1814305720b1c55a8a0b15d10e962e6836f0b8e1d448f686c8828706ec0da8c7d02d205344da830113c617340d581b70ba21be44cc883706be287c41a91cd160e12dc56681430b620e943d285670ac60da409a874f15bd0e9663e8169029a06d40dd89b5060202ec30185a30c7a29dc1d2808d0d82063c314862b0f7e2b6a1d2c1bb036a31f40b4814d136a02ec0db8613074a08422d8c1ab02d20c0441b81430df2287c38881bb036a31f40a689b50176180c0db80cb00e201cc10883690c2a204c53b4143837606d463e8169029a26d418080bb0c0606dc23c847f06d229dc30a821100e2050a0b4c1b91422173490f81688b532cf457443c58c9e177a0b4c1bb137a0f14595823902d206e45088c7d03561a042d885a90a1a0e94574871514f20d7a340c1bb137a0f145958071047206e45088c7d0b9a06d40db85d10f762e0c34085ab0ace158c08d8369171a1d3e01891ee8d0306ec4de81b914220f145958071047205a40da8ac118fa17340d583a515221d3438a803b0e6e2c040988b0303162ba4376835e878b05a40dd89bd037228440da8ac118fa02ec2e68375169a02343758569078a0d6c1208b930d1618545748b850a1a11e40398175018e1d340c6873702610f165a6808d037626f40da8ac101762e2c5c98615170a11e403983c50e22032c04d809d0d010f160dd89bd01762d340468b8b172618545c281690e9e0f125c5c6eb037626f40dc8a11036a2b0463e85cd06ea06ac6e78b758d162ba25a6c169037626f405d86130c3a2e4c5c280730ace2d343a78174969b06ec4de847f048202ec3018b05943e18f20b4cc7d01760d5c1ac830b02d20c1c1878b2b169a2e5c3098b93160a06ec4de847f037228442e6811b0a1a48145744b05837626f40dc8a1106ea0de4018803b03f22c0225cc24108fe12e257dc1b7037626a45318c7d017608e41208a4b0c2629da3fdc47f0ff6270253bc1b5036e29dc0a68ae295d331f45748b94811b31f40da81b701192ba60da81b7244d1c1e1368707093528b603383f694431b6435846178c2e2882513c6110c61204e120863c8ffb090423f87fc8fcf1434582478b870e177a35cc067083e0fda05dc0bb18f90fc660183c119190b8e62783e8831f063c349869115d1063e1f88ac082d701948d540bb8b9a0dd40dd81b5035606dc1b785c703720b8c05d816b02b2054c4e289a5243a28e4377847f031e1ae413a878b065a1b2c36a8a3d240e156c3bc850d0d1628ea35cc18f036e02ec0b58159037606d40a989a5243a28e423f86ef03560dbc2e387e7102633f440182050ab61ae2409c0bb02d605640a987e7031e06dc0dd81b5134a487451c847f0dde0b8c2e6837503560dbc2e388130cbe1b643658d0f147a156c30387a104221cfc3458a3b0bfa2bec513899b1459204e0db81b50b9a0dd434485f114751f9e0db81b503722714286852d1475063e0db80bb02d6054c0ac81b506de171c0c783030d731b3451e418f82d602ec0ac8153036a06dc2c282750b0628d43178a2b065206e44e2852d14760b1c0dd89a5243a28e423f8241035617c48e5416b837606d42e8837902d626c43f3921d0176207435c8a670a1a06ac0da81b702d628c42ae818f102609d42c28205100606ec4d88ac319fa06d40b580bb0d72299c2f88ac2902717441bc8649036a05ac0c780bb103a1ae4533850d036e28c42ae81ab102608144018ac313b217c431f4a57910604d2409c0bb0d72299c0da81b702d60b8c1b785c706f214ac2c18abf0c522b0c52888130d96343c91686f490271b644094a51836a0ebc22c8abb0bf633da409c5cd0b7e0dbc2e384f50c9e1b34357418f836a05ac2e883790dde063a3f3c47f031f1924561416b837606dc05d814f134e4874532847f036a) (ReplayFast.packedGroup 6 0x180c0a28a3d02d3184c3fe8a3882a30bfc11c8998828b00d463e8033011a054c0da81b9036e05644e282c70a1a06ec4d286ed0176180c0d583030d82266441982410472081451c821108f218545194143806a31f4019808d02a606d40dc81b702b22714163850d0376269437680bb0c0606ac34a8585065a050c51e855b06061b044198835040a266423c847f047228cc51c86150421050e046832d0066161434a803518fa054c0da81b9036e05644e282c70376269437680bb0356050c2ac8a330c22187451c821104820bfc5de4143817631f4019808d02a6056407b832d0b0a1a5401a81b5037206dc4e2850d0dda06ac3bc9207244103de0db81bb036a269423c847f1466184451c408d836e00cc63e808d029e20740a185590aae29840a280bb18fa00cc046814f036e06ec4d380f714ca11fc1208035103a0b1c286860302a206240998b050e7105160db814514b905460dd81b7134e11fc12081a8828b06ec0db89a70b9a1744018803d23de296a0a1c1bb036e00cc63e808d029e269c07b8a650b0e00d440e850d0dda02ec30181ab0be21fea07bc1b7006631f4046814f0b0e00d440e850d0dda02ec0d5818f01ee290c0a185b511062074163850d06ea0de45894143806631f4046814f036e06ec4d38035103a0b1c37680bb036a11e42398a5d14be18545248629047209d419c814302d103de05d8c7d0066053c0c781bb036e269c2c38035103a0b1c28686ed036a06ac07b847908e6297452f86110dea05143478150828b053c0db81bb134e06ac40e8587031e03dc23c8a5d0c221bd430a8145007608f430181690d82062c41787370265063e0db855b0ab21bd43088a5c81ef00ec11e80f70b6a1cac0664169837606dc4d38603035616ac23c8a5d0c2a18440a286f5133220d4360408d836a06ec4d88c7d017606dc04689d9047208cc1088aa10c2a2af423c862b02d1023601981b5036e28c42ae81bb136200d463e881d058e1bb405d86030356023413a814302d211e423f8473157a2b0c55f86150c2218b410886f515420c2c360833717f905a663e8033036a06dc13a81430b0a28c42ae8035103a143437680bb0c0617342df81ab06de171c10288330e7a1bd436491ed0d62193c062810f09f1050e1b785c70d1a1b2490a408d806606d40db8a310aba00d463e881d058e143437680bb011a06d40dd89b10b9a06ac2e88143158618a44e4862b157e1de42da8aa10faa220c52b809f089629ec01883a907ba2aea0a1c60303561ff2046c1b518fa00cc40e80350176180c2d3852b0b062afc3148ac3036a06ec4d882c70a1a17342e88a511026200c40284b714ae48a455d4035806631f42e68375036a00d40a781530d162b1201ac03318fa17341ba868b036a06dc5338159147500ce2e6837516ea050c01981b7037626a401a823d148e08cc529835b036a28dc0dc89cd06ce14340468133021e04443cc8a58811b050c0198afb011a06dc0dd89a90472292c05d8c7d14c6090453b861514de159423c835906ba06d451b860303561cd439b89cb0f421b042c5816914e503de0c4819115ee04ca01ac1b7037626a411e818e806706d40db8143146e06e44e681bb1352298c63e837506f200cc07b8189013602745298a730c5e00d41ab82fd14aa0e94574850d03ee0b0c09941f7836e050c07b81b5146e06ec4d4809b14a60274539862f14c631f413a82bf03220cac1b88732806b06d40db8c7d028600cc07b8a37037626a404d8a53013a29cc31782750dd20afc0c8818914c60cac0dc89cd0b9a0dd40d581f705ce2ba401a879b240e0852173c50d058e1e7a0fbc1b7028606ec4d481b903ee2732161c031007607e452342bf80660dbc2e382be81ef00cc1b785c701ee0afe34686c881ef06e40db8143139a06ec4d480f703ef00ec0c7ca470062342a07bc5cd06ea03dc1a881b70376050c4d4818f036a28dc0dc89cd06ea0d9c27f810f02220ab452c40f7836e06ec0a189a9031e033439092070e52298c0da8a37065606e44e68c7d0cbe03dc57484ff0222063452c86d30ce209d207bc033036e050c53181b5146e0cac45488ab017606ac01a80f706be0bfc17e8a4b14aa18641d286650bbd03de0db814314c622a44558c7d017606d437786e917ee29dc13a869d0c1a177a01ac1b9036e050c4e682b9057e296452a8669074900ce0c781b70286298c63e81b5146e055419581bb135202340fb85a30aca15841b48a75058603dc13a86ad05ce00cc06687210886481c6184033837206dc4e681bb135200f401a803314da2cdc1cd8ce6888706dc0a18a63011a0c0c37581b5146e0cac0dc89cd0b9a0dd40d5872906be0b1c1a8c68915d10b9e0a181b7036a28dc0dd89a9013a29cc04d8a5318fa03dc13a81f70586063c53180bb0c0618b42de8c7314ed03de0db81b5028628dc0dd89a905ce29cc07b809b0c5e294a07bc143036e0b9c539808d03ee158453a81b518fa15941b485a314c60c0c375818f146e0cac0dc89cd037626a40d58a8714b219a457482c70df21c440668031007a29b41d780f685cf06dc0a1808d03ee158453a81b518fa15941b485a314c60c0c375818f146e0cac0dc89cd037626a40d5809d150e29643348ae9058e1be438887d7019a032c018803d00da29b44d580f707c20ea422342c3811a1adc66841f7836e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a6241bc42d02f202522d6c5ad1c96139c2f28e4e90531bd436984ab0baa29cc41b810b021205e40bb82c314f220a4254858f14c614542a782f914be13f253cc8370ff620a2539c83701d620a6539882914ef12cc7494a7587762cda3d9c49f0f660eb2539ceb909663ad2537c5d50ce21ac43548317154529b619d82f6883b104c20e4a258c5e075c51281d28b5b16b47244a67879e014252bc33b14ad29961b0836d06d60ab40fc81d494c704dc09c812103aa298654681d694bf175432186d917b218cc339821f187929761fc91eb1761296e14f8c6b03a9296655182ef14af0cf40eb4a558b8617242694a538db21aa2528c1ed03a9292e1a48636949316540d14a478baa18c430686aa948703ac2618a3d82f2042a51dc4510c8618d251ac1b9036e04122d1cea50bca3aa20a0c5a30282283e27388319d2a17d62f28e9a854339d42f28e7683ef092407241418b461de441b86f5106207dc51c826d003a17d441881f7147209b41418a0f146e007458b839707f60ecc51a82a1054e0a9407591c10282074c0f582f702ee08244f08047012d050607585d70bb200441aa805300aa01ec06e81410216130c27182f88beb07540ec81c50b9e1d843f9865b0bea3a5251cce9f0bce3a920c0c1c503021d82507ca0f0f6128de51b8ebb0bca3ada51bc5eb0bce3b3a103c209040e0bda51aca351a6e085475b4a358bce0eec69d4a2b8d9e19ca2d1c779137a168c74949cd8e161e1444145a39cd200742d189cd1d82398c505c531140212744ecc3b319bd27362d18e69003a0e242ea85e313b21ec43d6870b0f0a46ec3f989cd04da46bc24e865d038a196c16f86930a461acc2fb86af1da127364e6849c93b3007458b839707f60ecc1d88a0b04da2762505cea1140239624fdc01d162e0e5c1fd83b3076227664ec89e38fb2126a4ecc75f0fde07140e3865d03b207ec35981d30c5a18924e6cea10a6239622d1ce69003a168a4e4c26d110527163af87a90fde07141cb86010cb526f64558e8e936b1b6433949ab8a620fa24d4c763134f1e0c441c883038922ae2f38e94912709b400e849b0e0e1f643af87a9038e182c58b488383b22fcc12e48379c8e179c72548319d7220a62f38ecc83ef07dc737481d8baa0a9c36c81d50ce6137c58148138fc6126a3fec3cf07611fee03385d90bae27ea3f3c56b0ae60fda3ebc7a70f7f1f8c40047bb8a321a123d3c0630e111e663cc85ed0bca3a123ccce890bd23b3a369c4ab0da512663cc84988f43019c227841307e91e7e2ec85d700211e663ec87a9162d1e3e2a38baf17760fe23bcce790edf17a474a47518a6239823a7ce811cfe007424d87d90f520e5c1d98a011ca91d2e2f48ebe8e7b1d7c3bd91ae8e67399c2f48e748d7b14c403191ac89a309b435e44cf89a2170426746f58712178a369c1b9036e0434619441d883a0be235fc54d00651a06136866985d214cc8df4665883e178a30cc4591859185e125822a8be330b42f145b389663b322d6c4b31c99154e29185528b5711642d4c3f50b4f322c1fc45a388b2482a2a9c3fb07ed15461fd83b3166d14b62d6849c880f1ba4203452b83622a1a25cc1b3097114860d987fc89771bb425d40bb864e02ea0a8c1b302a1147e0339210896f0bf457e444b87922f9a062c6ed0189111e187874a835712040d5419184820642221c02f18250e9620b91c681ef0b6407b40358a1a00d20fac5690d7d07ce0fa837303e50dc62868cf086d301a48cc435d8b1e2cb21acc5690e790d5e2b487a686ab0d0c3cc43518a3248121a7c06923350cb61a691d885cf147458142c385b6148215fc513167909d628f8c0e842b005c1e0839684230b5c0a34201870631ea0fbc5e71ce906ae2e185c9090613341d041a986ca0dcc154419188fe032c3ce8812831f154c2db85508317087c0eb4169854e075a0a2c5090bf619fa0a1c245045503de28c868a81770bf415a86f8811b04cc14e878f0e6500d6163867e806706d40db80bb0c0631f4019808d02a605640a1827501ee00d42d185a70b0628d40a28a3d06061b044188a1f036e06ec0da89a50c52204c51c4145836a06dc63e814304ea00cc046815902a602ec44881bb134a224c0a2869d0c2e177c51986190422025c03a8c22828b0dbc2e386c881ef0dbc2e3868d0d920d5201ac1b5036e31f40a18275006a00cc0468153037205644e2850d0376269437680bb0c0606ac0a2834f065228ac0c580f7147a1b04419820508fe18ac51c40f7817600d43768c7d006602340a98159036a06e40db89c50a1a05141a7814304ea062c0c7877106a606ec4d28603035603dc3d18a1f032228cc0d48169042106a603a8200832303dc30181b5036e06420c5c1b5036e2244449836f0b8e156c2ac8a3d1466185c3644145836a06dc63e8035006602340a981b902b2271428681bb134a1bb405d8603028a20140c5821105fe08e40c785ab0ab6156451e8a330323184431e8a38831f20d430181b5035606dc2da86c101ee28f20c5c1b7037606d44d281ab031616d423c847f1466185451c418b836a06dc0c54145806a31f4019808d02a606d40dc81b702b2271416381bb134a1bb405d81ab02a208440a2818b8ab6156451e861d1465051663e81b7036a00cc0468159035600d43768153037626940dc89c5058e0544108850d0176) (ReplayFast.packedGroup 6 0x463c7ed52178bd23f6a54cc465241517c6232822718fe27b402585f11531012e232822718fe27b454c804b076127f61ff89fd1355485600e903aa4231d0c0b2519ba33643e2546c3f9151a0fda8f7c22b0c69476e1a1822aa3b3179487951c7a33a26a28dac5e92161169e1a785a6a35700dc8784e6f88be39ba5dbc02700be2eda8cec0070f5e46f458b85530939466e2f49082a31f001c1138c7f08ca049c05e515d804e47e2886c0372069405e17490f482af055c24f4a4d800e11642d583f50b8e174452684389e9b00dc8764f2b98a616aa76dc0371fc1319e63385aa8b4f336c22d85a69da72f940d24ecd8b1e152a4d5c06313552fbe12b825500a5293e1ff8ece92f33e3c0748f2a806f179c01b90ce8f4b433407680eb1db500de01b8af6887f10fc0768ed2887f3e1421ec0eb1db100de01b8c3c88073c640748f8285c33d5c0748ee683833c840748f88806f00dc1708bef0bce0702172c2e521b907060e0915701d63cf20e0c5e11e9900de01b82e117de17bc83f85e1211100de01b82e1005e2fbc2f3840304da10f403188010a6227fc3ee87d90fc61c6422087650ebe1e1400c801507d209741fd828303aa07640e081fb087e12be2f0910c887f381474689791b1110f67fd85e1202d100e8ae85e1231d096e527825a806f00dc5f782e121f6178486d42e18bce0b847b342e581d63c52170cecd1fce018c64c826d0bde14c440089ff0fb61f743ec87e3087a10fc39687650ebe1fbc3c2844307d246bc12e840305c20b941418287095e07040ec81d5210d12be13681fd0c161c1c32c84af0dda1e92078c0d101e20dea585c035161604ca8ccd19901d603a47b151999daa03b477c51859df603ac8344bef97de007457b4f4d9e9a03ac8c24ea5a37a26a25f7cbef0bce00dc87c8ea509663c740748fe700c6283c7c34ea59e9e03a480c8ea50fad404629887189ecf3c7477fc0eb22053bc60768f869da703a478d4ecf80c614c48ed8b2989662ca2766c0371d513aee00e801b1be13ad677b80eb20bd3aa62f390f89d4b00bc7c34e898bce3e1a743c59f034939fe0758fe49cef00647794e6189662e5201bc03719e1393602d87089c9737b400d90329c93089c503475d809e1d7402a4e4784a219226abc6d9140d00de01b8af6976f001c535870907f61f8c5db83f6806f355c00c80371b9f179c7064d5797e62fb407480370bce355c7068f8700b6290a6abc5e70bde443c843880584da26a20f4c1e90ece2012688c26d1e41343e2598f209a1705943a2878299e3179c8674ce7850631fa64cc5e7221d32462c9854c98e7179c8084c6b803a3bb208ac12b0229312600e8efe976300945d84bf78bce41a201bc03717df2fb40758afc97db179c78e4a2d8056312201bc0370bce2fb2407c5e721bd00de2f380368ccb075c16581d2806f00dc1d489bc8be3094c5ec438f85d2203a01bc5ef1e3a17c4332843b145a16447c38a2d0a4600ac1c7806d093e1f6c8ce871d0e5a0eb41d98c6b00be06245fb8bef0152029c08c8117212e00dc23e8233050e142c08d4c6b800e3fec64683a10f421f9c26382f8981f00ac8fc4b95972a3cca3d9cef101d23d7a1c7cc0f000e19941fa843b145a148c1d489bd00560e3c3d94c3d8bce30c678e8c1381d23e1a607c3a9137a19945168523003a2fcc5fbc02b00be1c625f9c5e71fcd2e4e0748ee495d32e4c77f466f8cde2c5a1c7c3ab077200ac5748efb01d23f247b2805f03122fbc3ed838f0df52fbe38e872d0152281408c4aed95da1d4a5f6c0e91e392f9e2598aa097c30ee46b74bd983a6075c16581f8977341240f09020976300bc6ab4b9581d23e52449c4b311252e4e0748f669717014402783b303b21c4a5c2c113236d2e0e15381d4969b001c06e8b4d01e303c404849bd800e26f43328cce96eb179c8ab4b4d81ba120c0284b3d800e2932596c785104d2cae2f39150962700bc3eb4b05877612cc6704b038bce460257ec5e722052bee259852d8a62018c2964af78bce40ea574c5ef0bce409a108c21100a52b9e00a8d4895b71b6464891d28ccb106433245f1818617c2569c34903492b3622f8aa1800e0fe41fa852307f62f82507c02f16351eae5dc87aa9413093c10645f98b6e170427b45b385ee28242e684f68107020c4de85b3141e17e252fc42d05f127ee76885e51da5205e0318e568bf3297c37a8e6904c617e47494751990e04a23a7cec70bca3b222fcc9e3003a1d7c3d481c513f60e5c2fc8ecc87cf1ebc3e383e70ea51cce8de849a8b6726f42d987330bda17a42738ece8e673a142f284e71d1116ce4de8733154217a42d98ec68e671ccc56683a90e9e17a47638ebf0ea20074905843b093a1f743b288171cc11d3e3a78e82959b186437a4ac380ce107417c844d07e92af61ff8ba895773b042598ebc954b094412b80928ff30fe41fa858f0ff12a8674384b31d052a3622b841c950f0c641064a7b84f60c6c083407b8a2a1444083807b00a128761698a1c94f306dc0dd808e94ef1e0c8d74a738a1e134a521c02f0e092716188827a905300744e247fb9a0e09ea3bcc2d3020d1b4e35a86988b5b05e40834141a36a126a041c5d90bae17543bc814109561b4c37a88290b5a297c0758a430ff61354254810b00221384672808301020be422886430c621a7c3124a5f94ee)) (q (ReplayFast.packedGroup 6 0x20c007800d000e08740878c2693fb3f0407889fd206d3fce17482609f5b474429cc19f0a72210a336c4590b56177c1b383790b7e17341a7822b09f219b431b4f49801e00340038c2788b216ac2ef87f90b7e17346134f47801e00347a380e9140631b27a3c5ed14063eb2795c4651d892c6e2f490f8843b0f840038b1b01d2087275acf6b01d23c0a5c9cb931ea939862f69188993f00b455e40f181e23d9a636c5ed1e9131160b2811304c100e668380389637001c62985ab1ded03c66228083001e00348cc90471f8e17a481285e5163641b475a918f14060ffc0318e7320de062429a82e901e20fa2622c0eb0bca139c7804b9588ca089c31a4b1b800e327c2d54979803e47e2415c5e51fd91ece1749042839b13cc27380ee810700dc0e680830f4b03a478b425d8a62018c1ff87aa8107073404180371f0107360e68fdd039a020c3d28e6104ba007490587b3039a020c3d28e6104ba00745ca920b087620aa3d9c45912f1172e2f2913c84bb073404187b2839b020c17080830b96018c7958c6d003a09b483285310966311458d87630f0626a40e2825d039a4162795c083038131b6041901898cf442432dc5e52205172e8328c6709663fcc2e5801d0cb5172e0038c6d0b963cac7f94c6da0ca319c2598ff31026487c0418c6d003a489c7288c7520b131b67f980831d81319e0418f47000e31b42e58c6698db020c7a3800718d90a7e14f8a509e8f001c7d585cb1e8d4196041843ea0b3001c7b685cb1e0940660038f5d0b963bba778cef122053fce04180071f06172c78c4edba3860e52760c007043931d601491f898db31d42d5421d98da16aa041c08301d608747774ea1852228fa74fc0eb1e253a062f290d49be7006c6f94e7f8bd2440a738c291174d39662f4906882a30adc0a84e17802e385a721d0970bca426270bc3c100422cda66ecc9315b6166427c40838106087481c4c858bca442252fc42514bd2f9e2f48ec695770fec02f8007157517de1fd83c6843b087407585f71e25118e2f4913a843b17dc04190cc827f001c0688cdd027e118c103821d011e05dc17b4abb8126025405f8167014e0f8c0af45f797ce007455d85f7190a00b426887830e0a17a402f805b00c643e490f9222990b17dc55d8083190a017c02d80632446487c87b80eb1e3132165f38abb010639640138c8501d6385c0418e59004e2aec8c78e429cdf463c7494e5984da007438289a91cab421470bc0eb1e09357e385878513912aee0418d5f1575118e0688007234e02d423181a49bdf018c8654de58bd2443a6ddc5e921d92f9e5f380eb1e41357e075921c957b018c55e4d0b83121c043978118990b3a4c8c7908497cf020c8834abb806e43aa2fbc5f7153303ac77345f78106043c73f80ee885b0ecc500408381062aea1ccc5e92075020e21680830bee00741cc84b317ce018c6dd8a98990300dc8404a99806e395454c8fd497cf0e64259801d085a020c01b8c81005a2f9c8434c81873212cc6854be793c6424c54c8e7a93c712cc136882913c50e6604185f717ce018c1cc4be7803a17dc5f38c81005a4042640c08321152f9e0418398885b10b455dc083148f40ec2f4901e885b17dc0308027003a1c2421686f58966204a216c0270bee018400e87090fc6020c4008399a42e4062041c5f701060e640318fc08733020c1cc910d231e39a21ccc3990966020c37a85f7085a14c40c491fd07c240c481d82df092e175417490430bca410436c86b1148e1aac2c884538ade152a216c0831f810e66041903e81e332140b240838bee00dc078806300c20174041918f1fc103c600e8be7157603c4905843b0bee20ac24b810f01de00745f38abb01e2204c38587851392482c2fb8d0b0042009c37a8d5f19023fc472c845308c60e442f284011fe6379426d842d05f103c62fb8abb17ce342c0108027003a125c08780371db62ca43ec87e30ebe1ea43c28399072e27241fd84010766001c0778e9f1b3603c470b4d0b803a2c6a5f3c5f717ce342c5db91aa9a172aec00e802716352aee2fb84b315762f9e0318fea885b001c0688179085a024255dd22b09662aec5dbd18f1d312aee259801d004e1c243f185f710023faa550cd0b04c128e61b2820c8f571eac1cc482b8a6220ac59446198e2e0d622fbc5f71472007481b801b003a0e242f180070c32307c2d54a398bee2a8451c8abb20ca39c4566c4b315312aee2fb8aa114722aec54c84b32302463c8da4abb892e3a8455d8ec1102609b43858785038a097426881d9050607547404a398cb612ac51c413f83da04fa550caa1159a48847f14acd896643f208bc26302ce04340958116954317dc32d84ab0bee28e624b810f000e03bc2d589bd83720dbc0db837504f6043232dc459154117de01b8bb70bee007400d9059137a37ba2fbcbb7006e43a49158acd17ce28e49158acd17ce00dc7378037233a09b43b187831016471c32d81c509a217dc8544bb7976e00dc916c01d20692ede01b90e9245600dc5db8fe0a45700dc25990f0a45300dc877522784da471a912cfd11b7717a47f34083810636ea8b6c5e922653ae62f4916c9473117c51c4acd806e2b3475c522381063702910d15d1025487e00385a6a04317a48104b4d89022d32561c03721912a3654685450a7e2b0a90ec0371e2d0f1e01383c6a437) (ReplayFast.packedGroup 6 0x1f74411874100fa0a341438e650fd61a6418481e704ee1e1c3c692070e2a0d5c0b0818d23a107f674f8549187a14cc17485eb0aa60074017849f00fa1fac38c87db0fba1f643f18283050e0a3402d872d0e82208c3af87a90f0a110c34c825f061207540ec91a905021aec30581fd162e1d4c3f684ad076a101c0b0428186121ba42238161031a474441d89cb05021b0c2b284988a9318ec74f85491ea118ee2f78e9e8a930ba429991b10487179c8434203803639320f3c533093e1f74411874100fa0a341748e650fd61a640f3800300360e3c0b1818d06ae27448e841e78a66127c3ee882305d21a6435b86d30fc61e1412f83090fd61ba401785e70fb61cb4221807d051a0a1c8d88a4d0a921c643d38c0f160a0ed402d840b0f961f4c3e887730ece1cac3b889991006086c0f380c9040618ec1214e9f81e23a7c8644ebfa25e17948954e9f9d3e3ad607890349d3f03c42a990f09ce336ec8404e65852a46da731c2951a15397629891009c6714cc8b740f1892e03c20abc02d02ae1c126d6c5e51d7d1a06259868081e303d400380f11abf432c65b85aa81e3357c07a90cf1fba03c486883890f7e17a483e8a3b1d1640c400e915c94771194113804b0762144451d83de9abf03d455e4cc78bca44ca633c027043b018438240f581ea08746334b7b8bca42e2566cb7b20d91cc62f690408cdb0b2c15541578e6246f40ab421d959a17b4566821d005a043c663801d039203d4041800f001a001c6af87d70cda43fa6afc0f51fd9087656685ed159a03d40e4821d13f9331e56685ed159a03d42f49072976f0154028825303e12bce14a87010e321cbc3c0811902b22dfa566cacd01ea331c5798bb7211a0504845411382260e3a5dbc01d01ea2e4c6af82951a162eda6afcb932231309e6d6804b1d892bce6638acd203e03d4041810f001e00340038c27231e410481b8e69052a2004013818915e5331e6638fd0828312cc0a08b1c998f03d46638ced97263faa4e9c9d32059334682085e52075331e7e685e51f912ea67ae80e91ddd2b3661880f50bca2b325c9c01d0966357c4094b8d86820bba566cf2301d23e2a53bc5ed0deb17a4888421d8bd2179410e449d8bca43fa216c54b0065099e2f28f22827f007c3eb40f584ce043c041800f001a001c61380f5027e007481c43e78bd238ca170c18902c904fe17080f5010639bc09f86f5159a099c5749084827f020c73782e101ea1bd456680f505c210b40418e6f207243dc663910b027e1c1453b8b8c827f020c737910b0a6a3314133810f01de009c24e8e93027e382c20083e707d21e0c3e2874318892e3629a80f10e0a1bfc5d488250e823a7a566c06321ed1bd6174910a893b00846c7442d81ea03c488242e1953203d6133810f0106003c0068007184e127437a800d0106003c2ef864b04ce043c077818f05c210b4001801d159a40dc13f87b301e92b3600e903e885b10b487e810f00c6280480883b3005a009c81f8acd0802334474c908b027e3842170c00d0106003c2ef864b05c2000c00b8d931b1a09fc6cb82e901e90b86170842d8966482c409915d085a119474842e1a1fa0b846c94a1187ee00cc20d82f881eb12cc2988b2923fa2e343f180f50f0a284408882608deb0034041800f0bbe192c0789115222e154c37a4b318bd24222574c02d1ce12b363ff89aa85c314c403182e08deb03c481e449d893a00747e0449d801a020c0078267021e001c613849d0dea2ba224ec00d0106003c2ef864b093a009c5668e651cba398c3404acd801a020c00785df0c9612740168acd24352ba67f1881780c2205a37ac465241612cc7f5449d893a1c2437a901c8d032cc4905449d88061c2437a900e880714bc38c42e180421c62133c2e1003a466427982e10006006c00e800d0106003c2ef864b04ce00742f48f6484cf197c5c98ae909663ad417485330cd233b48fe82670fba1f8c3a0878502c60984198829d0f221c541ab8d0885c310fc27982e10806127434085530bd23eda340c49d001a020c00785df0c9617a47dd449d85c20034041800f0bbe192c201849d1f12154e2598680893b001c7bd8fbd096609b44e687e30f622ca424e8b170aa63eba760c5e91f6139be007800d140510b621689d899bf17a47c34a4d8a6631024ecc4b319be2ca235fc3670b8e0dbc17986be8807100c32f8a4c880739bc2798ec109e6100c7c48f49140212cc4ec4f499f062ca47c44e9f8d32100422381629cdf13cc7aa4b318a5e10ec5984c9f849e2a1a526cf8509e64422252c2a701dd0f967b68295211903c60788e9f094a03c486680f10c060e241f28a4d21952af67be80e91e2512967ee80f1801a020c00785df094a0034041800f2032043c0038c271cde40647a48abd21ee03c400e8c9f21092af67a48abd21ed39be7a48a98957b3d2454c901901e2007455e80271cdd2a6654c8fe4a0333d2421f415782ae2c627a4c0f1203241641f28893092e020c7a490fc9a17017c0138d0a9e93043c7a45059a0320f94201849701e20074041800f001a001c2d58459184e482c07491b2a03303c44498fea9f7314cc627c2e915db017c013818924221c021f2c53107fe03c4576843b189e0f92576c3b107662bb2731c4b31cc53d467b680e91e0927f67dc80e91ea1087678880e91ef103c64fe80f1092e))) (q (q (ReplayFast.packedGroup 6 0x1fbc1d38691235e1e0c8de8707210620047e8470798ba10542e983f88d231c1c0de8ca907ca050483f85d90fde0e9c62e8511141641f480f908b04da176c16f87f3125229344c886af0ca2423c4c7869105aa149c4c94a4d8af20c7417c86c91477166435847f385be06f465483e5028241fc2ec87ef074e317438590850a22282c2ed80090fe615e417c85d30b320fe435889e3a10614bc84747f3837a32a41f2814120fe17643f783a718ba1fcc16f870b210a144450585db0d5e423c34a852f1342420c2cc841505f11fce16f85db037a1acc3f94707837a32a41f2814120fe17643f783a718ba41f438590852116407c2ed849b0e0e260c3f186b30f0a46bc16f87f38d261abc84747ef837a1c2c842814120fe0f9480f84ab0736126c3ec87ef002a28ec6b8470b837a050483f83e520fa407c845826d1952176c00685d9001219741cd84a1098213141fb85d304fa420c492892907c6248a32ec3a718ba12a20a0c3e50a220ecc50581bd211632a483e901f0bb600342ec8141210a197425584a91e0a163c62e86f705f2423c2b8856f020e042c7e8827f05a60ba413d895906321ad44f1465d837a407c83e908b07ca0ecc0a09085003a09b41cb87b10f5a1c2c3c287f3038e197454091af0d662932540c6b303f60f940de8ca90bb600342ec84a918ba25b4313860b2111293616f81bd20fa176c25086af149905062598140949b3f44174908e94770f3412147ef895606f480f908b20fa09b42ec80090ebe1fbc0e3865d03f61acc31390890c1607fc4918df904fa040c04a43e5837a0f9484349e38c4e42221f2c1bd07ca0ec44f143e5837a0f944f1c5e721010f9650581bd211632a483e901f0bb2165c1f2908513c641fc507c76d241e0e8a1f2c1bd211641f427484e7055e0f94846867709aa1a144a14a0b837a421c50585e7210211441d84a0b837a421c8458a0b211206f483e901f0bce1794840908d09ce0f24842889320fd282e0de84890906123c84385c30bb2188c30f83210d9217948e9908c8487090c84049d188320e8a441c1bd0021204e2598f1a8fd71ad4877452b866214aa03dc50f00f51486377852089731bbc25c43c5870a0f123f4c38514051f4e6248f408f4b03ac3f444478dd6111a3b9c01b1ced1d4e0dc81b7020e315a256c2d304f5031e06385e7242a04540638b1321f1045606385e7242a031c25680f10ea6015c0348a43141e40ec74a87630f06220c08a8f1c8ea712b40de838501e20042256c0c70bce031c089c5ef210d031e3a98113095a06f4063801d0036000c0788ded0c7639a40c4903b206e14c42f287bf20821d1c0b282df0fd61eca3a9c1130706031c07884ad037a004400e801b00ce37b231dc383233d12b6063801d203e031c00e839882af17a46904113a45a031e06387730226018c25687d30c7617d40138af302ad18ee88887531d2912b63d28113095a0b7c31d87eb8c96125c3edc6d909da47b4229c4530d5518ee31d83890f1a3a7488d802715f51e365ca89ed1476095466b41138226045e24e90f882271f4c0898e9122ba1f8c4098f190f1a045a3e9c5f10f49044e0898fb92201044e74887a5037a0e0c07887d30226015c00847d38712309c79580310762334c2478b948f9742342f290868f4b466c3d28a0b0966422a3d2c02d0a5a12cc6f2478d85be192c36c8a810d611c7e18982ee895b1f5c2988063170a059422dc7410fba2002063c45b018e12b48ae8529902612cc81f44ad818e03c42218e68818f1e340639220822b017c01386fb0e5a12ac0c4811704c6096408a415d8782078c64140c780be009c002875f0dfe475425684b103122e4c685828303ae075410b81d90e3e02948d481c508e609a412c8aed022e05742948c6900e2031a3c6cb9301e2110c74c4773a06a43b44f190f08ee301a4113845f1da602f222dc45b0ee21dcc203908d052a342c3cc47878012177a3b9c77108b642a42f290ac8ee3116c0aa86f4822b0454084472f8bd2464a2a4c71502e9116e2a4845b1ce2101c2ea8770822f009c02f87010f021cbc2558189022d1dc622c86d923a618dc125822b06c60d0c6714549870a116c7388a03001215243b3c4590db216ac31b836706f208aa22dce710ece423c3b384971f72116a089c53300fa044c38c445b88b639e23b3c767052201f23b3c5e922251d4e0138af28e5711044ff46d38bd636520adc43b07e5045e0ae811704bd055e88c8afb21fd0556016815715e61e0c5bf815502b61f0a361c18911751aee03385aa82ab00b458c815515e51ade01687d68d330e0c008463b8a62018c17487bf0e8e1e1462287a68b4f00b47504553939a204a2a4c0090b4d116e034845b0ff112665968698888706f41c28afe880f01a42d343b58bd64352143c5eb21fd0a062f585e7222109de87985e521d905862f5904081e305840784141803a3382078c0f10282088e3d28f80828305040b0c5e7001a003c0418161140617ac8884141801a003c0418161140605040788ebe82833ad4078822304ee0504878427781e243ca111c161010639ba0fec2a50446075a0c6c52f031905860b08bf301e205847f0418d97ba2eca0b0c161031a179c88941e78bd644720c6c16101e243d20b0c16119e23a7a0b0c161187a3a7a0b0c1fd1d3e0ba4299849f0fc61e1412f802f0406) (ReplayFast.packedGroup 6 0x31f402f8c3b010a045402d8c22810b021442c810d010a32ec0b583fb18c2300470b8c62810b32ec0b58085003a005c602408582d6171c2e8810d086232ec0428065032a06e40db8007020e12ac02b83fb14d506565ff8c6082d717440dd85c7021a10c40dc8cbb010a01441d9806500ae05ac65d810d07f63184629801d166e009c619416b8ba206ec2e3810d086206e465d808500a2001c02781d9076606dc51a810704c612ac2e78c96822b117c0b5410d9976043400e801b022a307c04bc1bb036e025a08ac10d003606ec0db819919590436630836f06f21fec0368115021a062410581b4821b04543fd8195021a1d4c4df84ab00b2318401387090f6206ec0dc8397076601441f8475398c2045401387fb00b21d4c2918cc48ea70d9c1b7837506f21c645ef411598fa06540868c61137a01a43a98c43022a30fa4dec195021a2ebc4de8a95188526f608683f508b204341fb85230ff6016c6308cbd134b00bc38c47fb98460434101c067010906d60da8a28821b043463e41b5837606d40db8203146601c44d94203837606d40db807900ea2692086cc59137a043465582030f62016c25587fb162e100466047fb94d6100464e410d98c200b46548c610042302408681bb037201443c68cfa821b3184013802d18720dbc61987fb02192ffe010802717fd32b600e8c1e995706ec0db80971845329e29a8aec952b01a46674a29837606d40db8a95145201cc4d74c9b98c200b40178cac82bf06240af4195837606dc17a81950332308a0cac36f06ce0bc465b82f50066148c63081bb036a32ec66c8c7d00360ba45768195187531ee015870498df0e048f04b8b81d62e2a62dc019234104362e681b70b8e06e462d810c98c31c4c6374c5b899603ac51a40438f5e010a614cc290032326a608c01d038925962f08626810b06ec0db8a79010a0242389c713196d230e13d8a348ea70dbc1b3854718211c4e461871309d203b40da81b90ea604a415389648ea71c4c0768375036a0d9c0dc875291871c4c27588c2832b01a46864097832a025a5c5c1b7037213140834a53882e1c9a3a9c12909d60aaa389c75314a62e2c65987130d7d314600a81dd23492e968d7801517491d4e5c58a530ea6003401b8a8b8d7e1fa410a475394a62e2c0da81b902520a9c2f787531516315a389c1b5037206f41538129006e1c4a5c5ca53075217342df84f494a7316407481b70372041c0748a53151728d42558263036a06e40948283151529d600f871894a733ac2798a528d7f16fc35f47138fd21c4a529cd010bca33fa4b2ccf30bca33ba461c5eb19a91ebe38d86fa8e2703b410a442d99aa179466542158b7e0dbc2e38367085906560dd81b706de0de4106820b11861c4c0ca83810bc2024400482148e2706ec0db80070121085667485de832b0de41b78cbb03f60dd40db83670372259464b8195020e316a0cacccb037606e42558713032a1d8c02887af042a30220cac5cd037617440dc83b307be465c0ca4965997617340dd81b70ba2171c0dc8017003a30146518c5300a2041c1ea84cb09ce179465347138b9a171c0e3871309a50bd62df85c70a9e0bd24aec37503760de40dc81f1009d230e253836f06f20834105842b197510b6177842c90b331840318c508e27098c51a461b8c96294a253c36f06f2021410542f585ea00ca042c085094e0fec1b78379041a107c30d8712894f0e240fd83fb0ba2171c1f0842f0862180c30d8615010a32ac64b84a700da06ec0da8a751716216411380b490b317441c485cd07ae0f842df81bb036a11a479488c310b225944ae809d032129d663d83e119d100960128a7499d316fc2e38cc523d216fc2e3854a998b0dbc1b38c10894f06f41c18201002203c4662836f06ce129a655c3fb192e07ec1ba836f06f20d9c6748cab1812461c1e08cca99d307ec5c5471383f632745c58c9d06de0d9c72f81bd0e260e0c100801101e233d4253c4a718230bbc0194713982233a41dd871303c633da5c5c1bb03722e2a72fcc11193a32c48c383c119ed39368de849e9c67131c50a91cf05f1131e26384c905f1288e28c8a2297bb10043d5451b8a362f726f2c50f0aea0be2671c31d0d91338667090031c6645aa670cce122ee14d48024ce18a6214bc8054c2f985e1b520becc2702f921ee43c887b0021334e18f820a990712342184c69849e082a45fc8bd117e0042579c08915e5095e249825695030c6c5404c49863609ea610ccb90c6d27560d881ad18422752607c2cd181d29c61668a70988b0cd40ce4a6d859229b261ec2251991309e08281090aee060a607c51514e12f76080814685c3017c1704bcd9cbe3af429a8eca972b2e545d9cbb30a6214cc8aa4bb3a2b614d48a74b95a0023fe42978ff6970b2e147e78fc70a5e3f125c2d0670a6a14cc82f49e393c642ec7eb8535215d282e3f38a0a965b15b41f6854e8f871f0c08c4b199e122f347854b0589f613e428883b095ff02d474380b895f715f40c14af38af6060a540c0fd02d9068e2cf80af0345095e12b80e284970d0c12582f6949b14743424a1988c22862505c50f14b9264e2b5850f0b1e0be23f9c4870761197632e876c8fdf0fd42a5470b864605b2383c05d08020fa2348c34505550f962978696828306f4654907d203e1764004908b07ca050483f870b210a)) (q (ReplayFast.packedGroup 6 0x1a4c42cd19520f207fc71e47fb801a148c2ed86af0952041c3da87f31162227c349911a8fe70034004814f02a61d9c45f47b5a01e404c297901c8ef301bc006831d0afa09f43bc827a8f1f229c1c588a28ecf047c0d2474d9bc607fc7f445ad809a27921c8c07100e623ea180c31900de003413e91ff06e60b4c2d6820a80ef17641c8820e80df17642b9857500ee0c04036806f041e0c641c8c61f04a2082a180c391060119be018813288130bbc43d43918aee15cc30183910cde083a180c27d020215ac20480770aee15d42b980090fce00342ec87670c4e0c648ff899b06c60acc16a82c90f1e1d341808887111a0d5c38a883306b21a3434982f110f51d364c7899d06ae1c5441983590d1a1a4c1788956860315542ed850d0e9a23b418087ab85de1aba180c991037a0bc44ac8b8513c60c040ee8a908e9b16dc2aa830f06ae2a443a687150e6e20cc0988359021e1a3417881a50f5624fc08888ca8f571a340de8693170a278c0ee88dc8f1f155445488b110d22254457878f0f5620bc360830305de227a3d5c50d0b86170439b8135006201041ef88a08f1f1a3434982f1113d1d9e2bb85731c1e19be0048091193e0252204c5db16ae09f203bc5c30b6e10b413e406f80de15cc47d83910bb215d4313876700121f9c2ec85750ae6189c1c8806f11f61d4c2bb889700ee12ac13181c70ec646f413e84c3093645fa1c8c27d0aee01bc2ba856b0ae623ec00480950fce170c2db842d09860e4433784091be119be4838605120624042ed83ff07c638a447e86b51c5618a435444099c62388c71788931c310e46204840521b501be00485770ae602542b585750fce12ac2e185b70aaa09f421684c30cde1bdc3c7806f00f207fc0a09039206e40cc2f7839120691e3e6f68e0b1c0a380c4498e108cdf17643138009012a19bc45187879c1e1dae87d8767880243823a9d0550802418a337c5d90c4e002404a830b0ea6383c03c896f0cde41ac83185310a5e18640b8466f80f2438433791048ea725d4389c0791c1d1c2e32489968def22c430588a28dcf0cfc5f446bf837a3b7c78782911e651aee6be8db50526367233fc2c50bfa19fa32ec241019917de07584c5006505f654986368103001c09b810501020c7c0be400b80161e1a2e9c06900ce37122e8d18304da418a2e7c1eb03da04322e6c57d0e15171e6a085bf9a8e09b46a745b39b6635bc1368d9c8b57192c51045a98b2e0e8c240844a898f0dac1688c268347167c05784870346069c60b836106c60d941a280e501c604dc263806708d20ebc0eb81f100a9131e24380e501c6131c24380e301d2039409b8469070a16a4441837f020e05e40f88288898f04dc07484c702f248022d4c3f107ee0224083455182c240d228fc93912760042263c13709ba04541e787f314cd12d6030844118c9129e241848f23a5128e29f8114806700cc32e4039806600e2225c033141d10b601984c6885700cc6f2424b8066092a20ec0331c650fc60198a0a875b00cc52e437f8066264a1bcc03314d90dd60198a5e86df00cc2d4436780662a321a7c0330f1d0be6019841c85ef00cc35d42f5806616aa103c033040d0bce0198c8a85c700cc28f42898066340a10ac03318b9080e0198bba837700cc22541b980661daa0dbc0330ded06d601986e6833300cc2e9419580660dfa0b5c0330511045601982f8821b00cc17b40fb994a12cc3d540a7882e2aa204bc52f05c5021638487b5075900ce2168033010a128c053408580660de42e88085012e178432487130b9a16fc2e386bf0a96474c22c84f680670dbc2e38085012e178436683670066186c17940a786ea0dbc13d8a3518b1025e04280a7012e2e2c07d84e718bd03ee2f78c56812f025c05386bf010a0e04389837506de0de41b38a03001216cc1a78766812f0854053808501f60e9c1fd84e706de0d9c17780330a463f0c04b8c9b0e121f2465e85ef07d232c207dc36f06ce0bbc3878032814f02141c081bd151619342ef40978376029c04281b7096a025c2158b3d022a029c04281b7037612d404b83810e2617342df81b902d6043407d8051073a0bd462a84fc82d70dd41b788c2822b02144ae810d1716029c04281b7037612d410a410d98020dd41b7837906ce00544fc40a7810a06ec0dc810d0032005461580a717f10436042837503760dbc1bc836703722b3c6518013180a029e07d85e7185102160da8085021a066420f816b069e32ec0ca8c2b188e006c05381150766470208acc61197617dc08640a7822a32ec63081b5010a05ac1a78195188e009c0868199083e30ac00d86ff23aa06242e685d107be305406080a6832b3184086811519760fec70b820307664704600808502d60d3c10183b3238206546308cbb021a0fec08a8e17010a066420f816b036e06e45fc801b14d612ac0838c0b01d603d2101c08502d60d3c6308203004e30ea101c085021a066420f811519760fec59b801d0036307a0dac1bb037206d46018051197602140868199083e307400d8c6102d60d3c61a8027022a1542053c9cf014d06d665d8c61021a0fec08a8e17191906660868085197617442e38203087105ae042810d1976129c2e885c702d610e40338a7882d732f408a8085021a107c65d816b003647120b5cc61005e043465d83fb0e121ec46578cca822b) (q (ReplayFast.packedGroup 6 0x5e40bd857b0ae215f403b8923074e0fdc3138786884f20cc03783690b8617042ed800d084e12a40db827f123e3b9c79282e91e25204e86390e705d23f7a213c06f06d2249c38984271e3d1c4e4098f1486d301bc2ec80090ae615d42bb856b1246226c1b480fd11e6189c04a871286d324a444d892f0bb6247c35783689067176c00691151066441c3fb8837095215dc41a4837a1a601bc2e185c1036e09fc88d8feb05d2247a41ac06f113617642ba856b0c4e24a407e88c3123d20ce88a806f0bb6176400488330fce15cc2ba856b21fa189c494852f01fa1abc88d483380de249c213882f9a1e438a3f9c31304151fb616b81f08ed71dac7a747b586da1e3e1b581f08c270c84309825104191de6798826d1ea503f62ed831301f911b623683e308911dae1368f2e8e9b0c943f644278bb2109c1d34717a3b6245238ac8ed0c0e23a237ec1dd03be36422d6c74d1f810ff672e910a87af3f8c2978fe483eb1c5c0fa436982a621621abd0d1222e0ba47f44303a24a100489a430187fa38120a8c74d1bc104760ff8399028103f6177827f06821aa2037c779060201bc2aa85db001a17640de800904fa047418d857b0ae205e407e827b0c4e12a41fb836305660b5416882ef0d5e0544483890110e223fc47b890511aa278c5c286930a0e0c0c32881df032505462ed86af00120fdc00684a90bb20e9c0de83d706ae16b41b48151105e1dac39b896d12de21fc47089e3170a141c0ee81348b5b00241fb897513221dac0ff8b8486af00241fb8e0f1c2a0d5c4ba8991172a0ff61ff8e0886af182c1ab43d78bb20e9c4a586fd0ff61dac71c436980120fdc17f83d702a21dac36083578d2625ba0a8c00907ee07fc3058b8512dd047613e8779060201bc2aa85db001a17640de8009020e0b4c13d836105f60c441b481af023a1abc355856d012a189c0a88907131225d44ac807907fa05d43048715132e18ac36c891b055608bc194894502823094701828506bd0546004830100de09f4006810705a609ec18885db0ef20474357856d012a0da417d836d06c2170c2db855502a220cc38a835702e20e443c780791296216c0a680e70b5a23123c7c5c30b6e23dc426814d01ce22d42d6c13703490546180877900de09f4006810705a609ec18885db023a1abc2b686ab0d1a0da42e0835903ea16b447f865102a224122d6c5c10c1625b4328897302a31b64344411d86d20544037827d001a041c169827b06220bec1b683610ef20c042ec811d137628541d38427132224044a886eb0f1e218403883d79c1e16b470a411d86d20544037827d001a041c169827b06220bec1b683610ef20c042e085b70bb60f5c3fb856d132224044c18951023a0dd43da88cb029a3f947f78feb09661ad47fe47b58b6e1d9a08ec6eb0b6e06f43c7886100e208e470887b5029a232c0d28137023a07bc49f88e7064e0adc3f647b59bce12cc6f4478f835e170c2db8555037a039c09b804705520694473893f119608dc19382b7081705341af871502e10f5e1b4806f04fa003408382d304f60c443bc8301001202541eb840b0dfa186403c81ff12ea40fc35a90428c33186470a46fd92b2182c4a546199c060ba46f145ad8d6a3842205c3d70bb20c043bc862700de09f4006810705a609ec1b685c311f6241c302864912050f5e2ec83010ef2189c004809506d201bc13e800d020e0b4c13d836d0b860f5c47d88ff1c1e01cc42680e7009223e41c590e087af176418087790c4e002404a806f06d209f4006810705a609ec188836d06c217040de83d71296253c03c8e391c4e387470087fb09661a2471a84eb0552377c148893287af170c2db8e0f00e201e442d80e707ae04dc0a681a511890da60a8806f04fa003408382d304f60c4417d836d06c21de418085d90012225c45488b1114e227c2b689bb0dd6025431388a30dee0ff41b483d687fb17644dd853d0a7e1dac71c8e27096638d21ebc74d1f950da6451800d020e0f5c3c788a106d21dac71d82e91c390f5e8b282e922490da61f088a30aaa06f42d68895046e0ff444881ad06560da409b80490552211c44e847900ea0adc20587cf0df10da644885c30b8206f407383d7108e0da403a822b1b8a15fe04d889887fb170c2e085b7034a069c09b8cdb07ad0546037827d001a041c169827b06220bec1b683610ef20c042e185c10b6e15542ed81bd0012148c254857f0d5e1bf430188371422109c5ca83fd112e22c4453889f0c321bac34981590d82224441a81a5026e04740f780e7113a2254423832702a10ff62ed806f001a148c25482d304f60c443bc86af0b86170400485b71422180c1b083fd0fe618663da84b31fc90ff64c4894f07fa1a4c30c46fd8dfa1704902470b8bde338237ec00d00de09f408382d304f61de437e870b115e22c432888a68e1701bc3bc83110ff6176c29186af05f60db418085c3035e054c1fe871510b2241c4ce86ed1fde1a544d08a93128a0aec193835f04761c2a42cc6931fdd1fee4ac89570ca2253a37ec00d00de09f408382d304f60c4429185db0ef21abc2bf82fb06da0d8418085c10b6e1fec17c8893118623dc4ac8957129e1bac28286fd12b61a3c42c46fd8012148c1fc85c30b6e117c31480e3034e255442a88bd08fe01c437e48c382a63faa449c5db0a461abc44b88b1113e) (ReplayFast.packedGroup 6 0x6f41b583630d0a284412c8a8d008225744a4849323a60bc2546c00d001221f443d803f05e2211424991d294bf21dc449803b0922214a514c1bd1066039c2d981df1ac9260e4a08c3710a520ce6b986db9b0209b46b140e781ce3332341c5990c6110d62e4868481cf260c16c82db10de0acc1b583730d06039c514848709061214240846b009e212c46f88e914d6142c1208a5e81cf1a0c16a82d911b20b3c46d806f05b60dac1b18a8d01ce0154248811510661b6c2c985a10d920bc421a48338d0601bc54682db05b2039c02a8491022a238c16a88d910de0b3c46d85db001a002447784ed09e2166c2c783d511660fe44738111159e0f8c4708833073623b435481090d1e3b8a567cfab1ec209b47c740e7951a1a0c4c182d505b22364037800d0bb20b6c1b985c7021204143338a95022a039c27684e301120f741d184ca952b124c3184a8d85b2238c341898305aa2364037800d0bb2002416782db009e171c2d981090cce18c4546859b022a122c24783f511c20e8c1d888df0996264c4e584a104da239c1f18daa951b212c02788e310de236c0068009025222cc05b8111013a34a24c1c2d905b621bc16a88d9059e0dac1b18a8d151633344c1848f0cce18c24c1c86f1516236c2ec83b111be00f4425848d074610dc12c8982951b144c34282db059e0b64289806f022a1604018886f11b60dcc32f84ed0cce166c1ee88ef1166237c1998111007a212c07280991f592a2e243848314f3212c536c03d11bd29ae47088e910961764004809311aa188c03a86091a45299e4ae8853126a250411e850b0bfe35bc0df88f514bf046c036820a94bb0a541488d82947b06f451e8d58944306f451086bb147b35440ef8d52944306f45088a211eb628d60f18f74944307745104a2980de289e2cb811494430784149907294232ee40ee81e3212d283e01f887c94173bb40f08efa94130fec2ec800903f606fc03a860b0126189c6fb49f9927e24a412c8950939f077c6b649cb9b320ee46cd46bb837a1aea4dec1df1aea0ee46bb49a183be350a4c9cd6b17c235a2461c8c31acd26461778948931f0ba46cb498385de23724aec03b0082215a204c259081124ee36e86a8918706f44614437886e0ef41e0911e918735cc0ef8d9c9163138408a48a984b23c4a450c29105263b82449c8db008224d243fc0b115e110d647688e7116610d446e48738b2e166431b485990de072c439483791ea021c44e48358b3604a427d483386d615e4244851d022a293436686c90db618442cb86308fdb09540de87ec8cdb06f433642c18caa0b0433e47878bd2450a30bc6170c611d3626c81a48e4717bc0a046c1848e08aa2e0c5db144e1aa22bec06f0762130e2cb8451022911e62ed800d0b1e12a2189c1bd006200ec189436988f2159406586c113961c8a189c1f311b10b9e4ce89890caa24ba137c00d001225440a788be83eb06f40f94179837a3bb47798d411df60f040f088de823b0f6407b811d1ad235ac1dc80fc823b06f407b81e120460f0407ec9670bfa258a07bc8e911d617ec46f406f80de15d42ec857302f203f431380090aee02543f380f703ea40dc81e8405023a478a0fac06f0ae605e407e80090aee025407b8dec82f301bc2ba856b01ee176c357817903ea09bc173853520621ecc4a842e780de130c00487e701ee3bda137c06f0ad605e426185db0aea1abc07b8f0283eb01bc0bc84c301ee3b920c6c32d069a13ac0d240fd80de15d42b580fc82f3002403787e70aea15ac07b85db0d5e06344a881f520620ba47e0406f81ee01bc2ed800d0bb2002413785790ade15f41d383f70952042c12e898305ce23fc5c286c502f2083a173c26f0af203dc2ec83a700de00342be810b0bb615bc254825d12da229c00481fb00f2025407b8dcc84df176c03785d901ee0034004903f1dde09bc085817b0af615c47e08077074e0fdc2548627206640dc81c8a4f2079097665a8ef883eb41343d98fce831b176c3578b8481ef07d40c680f70c0601bc2ec80090af215bc2ba817912460fdc1d3820f11e607fc18041f58282063407b860300de176c00685d9125e07d449187f70af615cc493810b1e421944389892d08521db4173820f11b223cc0ef81ff1c1907d6037818d125e03dc30185c30c0a182c4958e4711e5063621380f704da0c4c1b48787031a09bc0ed8e10831b1e1c2e083690626109c134826d01ee170c2db8555095615dc21684c321c6441c00e83ff031a09744ba81f51145170618980f70c0601bc00685790aea15f40bc810b03b63742189c42704da01bc006800906d243f43f383f70ae20c4a1b4c42700de00342bd85730627042c68841f583ea05c2137c06f001a28f20edc60303fe10148f14179801215f404a80910642282207bc06f0b8616dc006800906d205e43f385730aea15dc2b58833085a130c082831304da434486590c7219a03dc2988fdc81ef1764313861f04a209bc1368141115226444b786530802263c70180f705b6082447391e503b61d32189d0fd21c6441c189911b0a5e25bc20085c08627176488a86270bb61abc3548313171920ce1b487879a22109a2e0c8a9088e2642213c7e1028105e61b481791a223c4a0bcc36900de00342ec810b02f205ec2bd857d00ee189c868826d22290da6037800d0bb200241b484270216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1a2afc46f0dd216242af43c193ea264c1e083bb20b908c611b8231164127d66b4905303c2408a4d0cd4d134235023e7cd151a4234740ef83b91a2e080468f47a38dd22ef2281c5030a1627d22afc55f0a061e8c3e785ae962b40ac6c081e3217d20be81c903f096640ca389c713105e441a587cf2d1e6612cc7934b0d961a15642af8b14961b2c3c2ab8b0c993f010409a42d585aa09ea64ec2150b1e108c2254c9b8b76172427b4c9789c6474c24581149613072433b81df0d0a07cc5844c8d8bde05042ef4c8b881e04521eccd8b071235940a081bd1b2207cc1ec81df18fb0ee446f4c63805234c2630c37f07e5315e2268af894af0c4452b818b18ad317e2548c5d89c2130408a4c5398a6139c3ffcd950bca36421ffc3ff0ffe0fa2615c6b51855316626d811498af341c0864c53984a362a625c0070baa138425484d507de14ec1e48114988f120c24880b6988717a46c84c3f826e04a25f4cbe9076113262648108987705ec08641f7890e07da152c6e3054a31da61cc4d5022930d600e80171ac930ce8de88009857062456343478b1e153a112c225140e0d1c0eb4c299a7234a469980c71a5530962f38d9093ef0e144fb478b8c9e1e2a611d11d0bca444a60fc5330a6a43da60ec5eb2211305614a87c28f2f09141068c2d041512de2ca8c1687df0e841f783b085d70bf412c84b70f2e0baa58ccb1903ba097252fc237060a0d7a0b8c14f02e101260248a5e86cf019c1b3437986220de2605c59708953026033834e980b0d841b6822a9807179c7ea4be98b2e2fa20fbc0b103ed300616482ab06c209ea5ffc6d923a6324c3238bd497f3105c7cd4be987461db4240842c97c315ec0834bdf8a7e1a9408a848f0c610a8e66482a3069204a25ddc76318212ee65318109020e341c62443d580aa013c24883d4975f04dc2548109020e139418d857104f60b441444a7b94f604225c6c63513d218c25c5c36d06e609ea5a4d05b04da45ca59ecc1b020d2c5e50e810687e30fc42544acb8a2a041a546c0d7016d299e2a384a88e03016c009870094bf0924661486d869a21b252ec25505960432526c6d90c6507a63dc803f0bfe07a2514c065034d288e198858b033d283e01e82b90a1604ca450c3cd07610c4e45083131dad27a61a586e493bb187c8f8862293230d9437249318baa12a23cec45915f212f626084bd1161002e00582f48c1f11641fc83f30016106c208860f0762286428881148cbb33f43ce865c91fb09042fd91ca858314141604881835a11cc04e85378b1614da436c5a1034921662b98833891204523efc4770c791ca633386868cbb11fc32e439f89021ca41f68431073e1882394c481159516061fd860b071618941d08e268a570dac293451d862210d619e810c85b72aa464942d993e617848fb819514a5039e00b801b1a2903360668597019a01bc16c82cf05b610d443b851d1126039a28ec51d09060452073c2d5059e10d448e82db10ee0334073806f001a0b64159836b06e601542e38a23022a11ac243848514cd10d606680e700de176416c82d505b6144c08a846b090e120c2428481086a297c1d184090a56214449585810bfe24822c0c23d037a35f43ef81cb121114ae461806f001a06f441985c70522042451e84eb099510264ae8a0f10890c4e14a89dc851b06f452e88c2819b01bc066828d0a260452146c28d01ce0c4c4618729037a0b5416782db081228f4148883310ea04442cd88b886271ca414680cd01ce01bc16c82d5059e0b6c1b58373009e015428e8a4d022a197c2c086e10c6e2bc4056809901a2082c43683131102260447e88c70dd20c1411b852a86270acc18989310362044442c4931911e21c443586e906661b5c1828237035a27a2189c09900de04542048581056624c44388313037e3d7a498c1b11262216646988b50dd20ccc42c49318662067c3ab8737025921b643a8925126222e419986d7022214e2394c28d019a039c03781bd05b20b5416782db10ee24740d8872910da20ca394c2db059e21dc0d882d5123a0334073806f05b21ca4436c04f00aa147452681150cbe24e4159836b06e61b8431b894715e202b437480d11176082c19c88f510b31b5c182823713d11ca616782d5123a0a342f485b285330a645a48d5a8e4b08fc11b8902881300342cd8128853306f452e82991b3d0f7642c8876851b03340378513051a0452178c2fd06122562146c0cd00620bc407381bd05b20b3c16d836b06c6284414683130082224c12c899086270034004836b06c6102443b42f180620334073806f05aa0b6c43a80411242147408a828d8a3a1a1427683dc819b039c16a82db019a0bc443a8313008221442488920819b0b6c16c8a5f0b92039c03785d900120b545148925162e24840668493091a24ac1fa83a3124617fc6d28da907160f8c4938c4b1251033616d82d505b2297c5148875162e24842858925059e24742e4846b01ce0acc4288a8d047a2bc404c80cd0d0a230c39087250e52197c9038737100604cc436828d12561b5c3158930962f172424786310cce1a12546c851124a06f400489090172072c04f8d2e8fbf2bc404c87de94bf013c248805485e32a3424882db059e0b640738a5f0b9200340de800906d60d8c3428a11094e09641788855007621ea546c2db059e0b640738a5f0b92) (ReplayFast.packedGroup 6 0x295408f800900de06642cd8511022a12241fa848f0bb600342ec809101260c7c293861f0a0e17345f881090e1e1ac2283c59b00de144408a84890a4e123c2ec861f0c0601b42838cdb14aa047c4f5846b03320d3434f81a70132221442d8191132a22244be898d12e1216e4f58865108a217442d898d8a1a160c236488590c206444c64853828618d2427c2350482213a293c0090b3601bc28881150912024c048831f091e066410682450c69141e06685110a4e08fe2cd806f0a22045424781990c6104b613e80090b3601bc288811509120664096848f0bb20b5430f8c0d0126295408f83f514da1b7c318412d94aa047c087859b00de144408a8489091e11ac0cc81270bb2002458c86030c3e188c18e827d171647fc4cd820b06c60acc144806d0122069c081809923a6141c11f812d0e721c44064886510a6212c43185fd0d7508fe11f88848a0f222c4378889108a17f461b423f8a0e04c439c8a1f047e212c2d888e8847f00ec432886310ba08fc2fe8cb69633166c0378511022a12240cc80091632024c606c7cf150e26f40d34b19841e166c0378511022a1224004819907ea295408f848f0c620d34536817f15170bac6e84a6d80de176c0068b3d07821c3c5c386ae860301d41808d2294ab166c037819900122b4c5ed4433801212340478432947301bc2ec8a5519fe1b322e3c50f09b6135c12ecd0d04ba2362138cd01225a09c482243c1801a0bbc18a8311020909760de81f304fa17643b685c7086e340412e895f0782239212ec1bd04ba2c643b583bd11bd27ae0d981b11089273e31580b8937b002412782450171265e46c85c50ef11a460de8690931324b44b4c409109629b443743c1837a01041e08cb510e924b62e3892d11b225a44904437837a10dc50888de92d318046c84885910a239401d885e925f06f44d088eb11ca212c44a865500e2375a35fc05510de236446f80f7109600f42d9411d8caa1afa07ec055037a102448d81bd023a26f407e48a7815e48222b4c0cd0566229c4c489870ad2194c0c948a38012023c479889b11b224ac497885100e2181c69147cf86c228e2175c7cf05d623ea0edc48300a217643118009012606f40f984ff0812228c6b78d2103b636c227fc483090e014c27f886e928b06f41a28c0c92830d143364901920226542ff8966920317f43008962914706f46d489cf1af113fe2408a8b14d50e4601d84fe85d71f3c1c8889682a7240c47a889711ee213447989010dde090419381af02a60baa3e7c8a300e21f3a451c84700ea228a05dc8e911b6237446c86ef0175215e2ec83a710b6215c67a885e923735f42f78da690cf17641fd861f037a0e8c029886712c624d44b4890f0c0a072c85e8d7f03c640a2433c5d907f6187c0de8cd910ce246c4318917128200fc0e589ea923717fc3029179077636c2433c1bd132e219c4a2891b0bfe00fc0e58d7c8f9f0e4442d47bd83b2014c2ec83a30bb6348c48387bd0f9e216a483cca3120d348e0de8e011bee07746914391872201e44264d6d909a00f44384047837a094c02381ee9ad701d430481909acf06f416b805103e5241e4818605120d35462fe91ca9a9f0c9c1754d478c0243026a1c1bd090e092431a4a8585164862236c46d0ab22a1269cc455001202e4249863481b31154004822101b202e2546c1bd0012091c0f78a8d045534ce69988b7013e2122699c0a3013a213a694c0cd1a5134ae249848f00a534a60de8bbc81bf1b7c086864701be18d424180529a3f06f445d88b7051a072c81681e32181347600480b5090e02f23e7c03f0f9d34562ae8559114515962b0856512d9343e2ec8481090a187a124c24904552ede36e8114947b06f45db4a35837a28f468781dd1469343e0de8a3d1eb607847b24d0d837a2682681c1bd1a0607840f18e669a0706f473a81dd1d09340677a826d1e8933fe21083a299fb0b444e24cfb837a33de19e8c0505dd282e14881409317184c3194977837a282a4b5c5d9074625dc4b5898b19eb0e2c66c4cf3819a1a2a651c6090c16265a3bcc7791df923c64788910941306f447489631206328c49548f191ae2424478884f1412246a677c455022933ae18a82ee99d300fc426426f84de054c0a688ca99b71bbc376899499b306f41e08cd903c607748504cd9837a264c6d2455f8bbe082c47088e311ca237c477806d0abd33561a5833d0d55264e4de8992834316540d04641847e1902667c6af0b261aaa65bc4710c8126b60d681b31359282e19d82aa9343268465b8a0a8a73163429c86d093d70f044de8d7c8adb15b42c889ea999315b42c7811483bf27d46d281df1ae9271e13681ff235e00644e34a538a8e0fca4f9c4170bc2294c28b83a6874b178420b89f3074a3322665cdd704da3732416d1bd105933261d383a3090610b228dc2d30a3503ee20080fa98d731ac7844ca58b763292662c06501a22bfa661c1bd070603d40084cc189363a4a65ec1bb074d32ee09b805095a702dc56980b8903b20745014a41802a290265bc1dd03c63c3265ac1e30ed532ce6598b35060a2d92659c30d06122c8a658c1d703e132be7a18f4b1e6a3b840638eea995b15341f94cab815a321a654c575099510be2bc842e85ab0c7416a4ca588ba324a217c611085d328e0df83c092bb06f44ae89a0977b09540f84b21819a)) (q (ReplayFast.packedGroup 6 0x2405780ad02361724288844b025e097434f83f9011210bc31a4089817202bc004812f04ba1a7c1fc811b0a2a1444204837b0b3617642e4844b0a1e06f40f9808911be238c47288e111ce0e2c1f190da8113046c28a851108120dec09380b9015e02b409780d304ba1a8434f8d0d00da0d3428885150a26143c280806f001a06f4083810902ee0224043810d10da07cc159810f09be2e1c30180c507ba04c4118873512ce261c079897287bb0f740a042318dda06c40988735160e1f3411880410c0211d435d8936846324d44a488f904620c9c17f835e88eb16bc02086010d7624f2062c8eb11be238c43788e111ce2c3423a858301890976204859b023604bc1a6874d0a2a143c05c80af00de176c006800904ba041c39c80890fde1aba12ec11b0a1e1454288840906f6166c097834d0e9a02e405783b104fa07d412e44098236143c2ec859b025e0d343a685110b92112c28a800d08fa0dac53d827d10b6102223ec11b0a1e14442cd85d90b92112c097834d0e9a003428a847d020e1094204c4091dde1c4c688892688fb01bc0c14409801a041c789417f864231a2097c0b9015e02b431b411b817202b42cd806f1a72045207ecdf71c3a09b471c40b98b3601bc05c8515022a047c0048bdb08aa2b4a079c7cd0b5d032633384fc8173166c03785db023605fc18d80c90172033428982d5022a1b9c355834d1972036408640c9863601bc081816c817305fc08d831b01720d8c13d40b9817206f4028817f03e6046c18d81270b3601bc2ed800901fa1b9c0c181a5034e1aac358806d021e026420481150a021d3406488650b9a184c649856d012503264b4886f11be212c097847d01e60322204c5d90eda06f402881f312d22114283886511be140c20445078012122c309809289ff25a428340fd817206f402881f312d2314c05c859b01fa15f427f4845837a07cc4618d9d11be03dc5df89ca81fb176405c876d108a03f2204c1bd03e621bc46d88eb01ee0b1c4ca8d7c81fb172408d817f063602e4093859b00de2e2c5c3827b150e0b440c181a50c92102426e80fd0b89211605c811b02fe0c6c093806f0c0610240c147b9837a36fc6e182931b9110262cd800900da06940d384df0132102431489ce8b9b0024309861101251026028897d0812240435d898289ff1b6427a41db80a206f424a81f309fe24040ed417f823605fc05c859b00de176c00685d90b9a1ce4084842b0f720d3420786b08f73166c0bf800d02360c8c57d85cd021210ac28780b900de069c36683750c86115424a417f823602e40bf83588e7301bc19f83c102dd05fe2cd806f0a1e04542ed85d902fe103c35486af069a0f02207c50f081d05fe287806f0bb617640bf816f09a61abc64e83a286b3014403785db001a06f4084816d02de0db41b586ab03de1ca44c4411b8172002408d8091011e0d6439c82510c2a2f5239cc00d020a07a21acc0090236023c048806f06b218744ed4425801a10921acc5db001a1b9c35586af19720d641bf8425820e09f21acc425090226f4543411b8172166c03785db001a176408d86e704fa2cf4287811506b21abc207c4a10e1e132c20783a286b3166c037800d023609f459e850f022a02e4028812705aa2e1c3018643047e25f4210840918a6132a08dc0b9001a041408d81e984720334638411b801a041405c859b00de176408d850f022a122c1d184d282370034082811b03f6166c03781e9022a122c54541e9823607a405c800d020a0144289895d00a206f40f9800d020a014449788d8847301440de812d83ea04b208dc0b900a2166c006811b041e266c11c810506ca093412881a7137a0d442898d0d0d7d0d460378115090233cc11f411b83d202e402881270b3601bc00688f511f221346b682b90a1611f41ac873903ea235411e8d45167a046c28782eb022a122c1a888848e7300340828d4486b301441ac81f511a90d66301884d11f211f428582b91ada01bc006823d06b209f459e811b026a143c1758739022a287c24587b912050d66028800d037a04144d0423983d202e402885db001a06f4107899b04161fcc082836b0d8e07bc3558729125a102453c41e9817201444f58127037a1a3443b887d108a21a411c8871041e180c4cd8875056a0c1c0f4820b0fe60dac363887903de2234193886f0dd60d6411e8bfc83d308b4126824504a221bc1ee81e91111266e18c8b8b041508e643e884508fa21a402889eb00e207d44378409056e2fec11c499585220a4c5854239837a0c2c11c8071019e345c5428d1a931b250c300893492fb06f402881f311b6237c437884b01ee23a401e89c11afa36744018291160e283a442c1bd00a207cc107886511be21bc46a884b01ee225401e80711a41219602884090a0f24046c8423f837a01442ec81f3001a187c31186c704162e2c082812d93421afa05cc865047e141c2cd806f0a220454247812d14aa047c00481990912176c2ec888517e21abc3588cb9017227743664885801a04142cd806f0a220454244848f033217640048361034e02e44ee820f1515219611f850714aa047c03785db10b6060c60c8b1e90b701bc0068c1a847f141c0968a55023e002403781990b36144408a848907ea123c00685d9047e1a7c30f885b0e1e306a42dc20f001a0bac0828dd08a4f12844ef4507825a) (ReplayFast.packedGroup 6 0x176c2c78a3a8197002404a80bd02fe0bac6e040bb801202f404a825702fe0bac3dc40918c221b32045c5130a2a19cc0948b0480ef01bc04880770332144424881150b320644118407f917624e4051890a80ef01dc0488087011601bc00685d9074602ec0658a3d00aa0b4403f810514e501fe0068089019602ec02a8a3d059604a404882d1056601dc043808b0bb20e8c06e807f006207ec03785db037a041c06881150a0203544da80df86263cd42f68f0681ab01b441b893710ee24742b38307152103462ed800d0b2e166423c83b10ce620d2065c077012202ec06e80d100de145408a8597046208b4309863480ff01bc00680cd0a261a1c51e811509e2138c118807f19520b5408540c58b2e1a0a05dc1bd03e601dc04880bb03ee08b406a808b0bb20e8c043806f001a031446f88e101962e842cc81150a1e144c28a810711ca03dc1c58f3c819701dc04880870176031444a81af03ee08b406a808b049e17742ed85d90c261924315860304121aa41bf855e818b02440fb822d00ee0354043806f0bb600340de80cb0c2618ac11886a9022a0dfc06240cb80ee024406a808700de00340de8ba10b32045428780c58a2a041c4d040bb812202ec03b8091010e022c044806f001a06f40048d1d017a165c08a850f0a2a041c0fa89a1001a041c2ec83a311ca237c470838b1e7a35241de84651e6d02ee12783db01ca121c31a4091811200240628217016a02ec288851500a2144c0fa89691b2203dc048863702fe1b642f28d3e812302ec28a850f0b9201dc03785db001a002430982510c9218a430a86ab012233ac0b7836314f5031605d85110a2a01442898089037a002406f81f5018a25a40658d7c81ef240407b40cb8196046c480862d016e08b206fc0df0175031605d85110a26145402881f50112002421d80b7045a235c699811b018908b62ed81bd0286335436f81918c2618c208dc90f1232180446b40df8a22145402885b90bb2172422581f501be25a421d8d8907620f6206fc5110a2a014428981f512d2364406586fd1ac9032e47188d70c5a03da05dc0df0c26022403781bd001202ec12681f106c6359c0cc822c817702ec06f83210c2601dc044806f0bb600340de80090196033c0a186350c6629340cc869f02d6014c2be84810f6e0244254816d0f7603fc4808969167236d2067c0b708ce33ba065c0bb01be184c03b806d011201bc2ed868d064a0d8c36f87cf0c6618c4301861d067a0d0c0cc85970d161ac433980530afa240408a84f508d6128442b896b047a032c41f8711143e033c320803f12c5032e2de86d1119e198c45d40bb81be0c84309807700da02240de89ad109623a412080cb048a0834301861d11c21f7c0c88a1f0132050c57891db067a47fc05d40cb91d211fc120808911661a3446b809b01961c849038af502361a8434f88dd11ce161c0ac8c44823716f447740df80ee01bc0048231022a037c2458aa501220c7c321820c81bf01bc118811500ee02240de800902361f3c06f8481045b02dc42941a38bb633ac35540df8112002403b82310236024418f820d048a02d41268373045a1f3c037811500da00340de868d0c6a18cc526819908a2037c155868709fa3124094814b01fe068442b823f10ce231404d8910834322cc42588d711da238447488d901360c243028368823717641ba861e80ef022403785db037a002410780770c2a1874118811b0342045468780b70c6a33540a141a1823601dc107861d034218542878515034610945c58cd28347145402885130259046e1278c690346334c18c811a834314440d04249889610c211fc901018908c62ed858f1275068e10780770c3a01bc2ed824f091a1fcc6678114834301bc2ed8489042a24ec08a412d837a07cc27f86be8237083c03b8615001a06f42e4850f0a261454288810b023647ec096411b947a01441b58c6880ef083c04485db0012046c309825100ee1fcc669836106d60c64355862b0342095c31480bc8343176c35586af199e00240d0862907e906860448009016a003403781bd0a961c3c085872903420aac321811519621454288875d13110686006810b00de135c275811500fe123c02881f512d2351208dc20f0bb2277408d85970c6905fe69988c710ba026c489411b841e176430f832104160dcc0bf806f001a046c08a842b0a261454288823f14f6061208dc20f0bb2187c190820b17160934116836501122774004817f016a180c037846b0b921c7c0c1811b00e604bc0b981a1034621244318851035a0cac377823083470224699860300de06cc0d1832b01362264484891712260c1c15e8199097217fc48741a3811201bc34688cd1172231c377819906a2353c53888ba8343068c0d981a1119a22dc45c86ef065208c615e82fd239218f20d1c849029a211a0d0c14d0afd05ce45e885501362432097cd031a6101ce459884b11ae238447488d911ba225404d82fd029a159c0398172823701bc02981990c6903166818d3a8173172409b83cf09ed02260628089017232ac61040c5811203140d080b90b3601bc2ed8009090e04540718bdb1956069c65c81a309b20d84355816d0ada262c04a40f392be26146598927130e17ec2b440e3822a145407180e104a60a22069c1bd04910316044859b0bb6069c65c833f0d61022605c859b0bb2))) (q (q (ReplayFast.packedGroup 6 0x267c4a3888f02221434098407384fa165c2cc80d1048a18dc256833d078100fe037803f033201cc2cc80d10197091403ac637067a0bba039c03f0a2201bc0cc8077011217640de8009022a03542358489188e123c25383f50c46024c31886350dbe301457886cd05561a1c03980750122231447d893712e625c44ba88e1035a0cc41828607097502462ed85d9120e1de42fb80fd06061d4c2e8826d0802458a03ac8b911e621444958925124602746b5407380ee0024037803f01aa144408a848901261764247862303320fd42538cf9173a0f3c03988f311b22144180892280e701dc037803f01aa144408a8489001206641fa85d9091e188c2538cf9173a0f3c26580910112311c31a8af1037a1a1c60286cd00e601d441791150b8a077458a40918012024c47f88e510be0c044b640758cae0b9a039c077037a16cc53588c30bd21b6a01fc06f025a01cc1b68373007e024432286cd046201d2048c03f00e60dcc1b6812d00de031403ac115011201bc00685b90a1e145406e8a7b02d900fe039837306ca04b403b80890bb600342ec846b0b76172406b864701b209442be868b01ee350c09482bf029613d42fb80750122032c48e892110a200fc35d40cb860a16cc67488f88123236418288d480eb282408d88db11b2237c45988eb109626b415a833111f901ce0968077011201bc2ed85d9012214542be813906c20bec1b5824504a20454087846b05860afc27a80d7029617dc0d080cb01ee01cc243863100ea1a7c08d88db11b2237c47588ed11ba096428487f4823703dc0bc4075891a17642ed85f7001a12a407f820280e703dc06b85150afa01dc044806f0bb600342ec81bd00121a34067822b0c6618d42408623012601d425480ff05d601cc0a9811b037e37d203ac0770012024c04484a10d3e01d4478823f10ae219c04d88c48197024409c836b0a2a0d840378245022a035c0a5857d025a0b0c15f84f504a2043c03b8089037a0024249848b090a033c115863702fe032c250869f11e204bc46d88df116623ac47188ed10960cbc28486ed0aca2202065c5db001a12a407f80ca834317642ed80910a2a15f409c8245025a01bc08a82c3057e13d41b5836101ae052c2fb800d00120d3c128810f05f601dc044868d062e0c5408584a10d52068431482fc8343035c2be806f0bb2002450486210866025410180cf05d633ec3de884f0341080e07b8cdb01ae11ac2438d430132080c0bcc179056e0b144a1420391b6237c45988eb11ce238c28481ad0662345429b4179941206f439281792396093c10186bb086e0a2c14790c0840723d40df891c82f306f46038ca081af014c69580d71a8504e6048851500de04e408686df040604542cb817884071b7c16a833d027718cc2428636827304b404882030a2a15f4044806f0bb61a341b180cd027604e415f8209022a13d412e8a3909421eaa12ec00d00ee022403785db095205b417782d50d3e0b7412e82fd8926122c31580ca84bb17640de862104b90b7600484850902121c68780f711460bac04a876b1be90b5603b806f0bb6176435586cd0c8618c424086228413043c0de85970b3218dc686822b11b622cc47588ef01320ccc3318538840714542be820306c6033415f820909f90afe2ed89b48407094408685970b3205e6068833d0c6d02460968089001a04a4101809114f6143c12885970b32034412284350c6d0246048812d040604340448245001a04a412880dd0646176402a85c902f201dc0de835906fa189c324825d9342265a128c5db0afa484c27e424584620c5c06842418646068a101c0cd05b905e6037800d0bb2143c26984cd0afa0e8c2508203192e13f42cc823101a217045c4409180de176c2ec83610dbe09040bc850f09a613341d184a101221aa2120c0550c6218cc0fb81e882f31b7c1b1812d0bb631dc36f836306c20224037868d0d0e05b40bc41af8c5a2c12096c08900de176c006868d057e04b41b083630dbe0d0c19d86ab0c6618dc06886b1090a06bc1bf873b241a05e2096c00d025a09146078241021109160de805514fe3222120c50f025a0afc03b808900de00340de800914e2041412084cb069e128412282ab055e0dac272811503b6097431a825115e2123405b425d80ee0afc53881db045a022403781bd0012124c4b480cf1b122bc40bf8d3b1a5a34bc69e8d371a7e0ee4584425180ee176403785db0c461b343d5424fa0ba17bc81341db890e120424281da848b186c2d5832305dd0906116806f0bb617642fb83a3048219c40d183230d9a18442108c0b0c61090627a87b70b76165c2c785c1192504b615f806f001a17640de873b00aa090428784d3099a0e8c2508203192e0abc2728115091a122c09642418e76015411682bf037a343446c88eb11ca195478785ef1e8908b60de857d09b6137415741798bb21db402a81bd134205e446c88df116623bc3b488e5112a16fc3b583c30a0606b42c685bd0ac6207a104c2ef01a106be08a842b0a2a29ea0c8c527081e0dfa0b7c58d033d05462ed81bd17160b24600837904f619c418e86aa823722e4479889b1252053c0a840e584fa248c49b811d12e5037600685150252037203ac8df11aa239442588e111da01d42c040dd8a1e1454006810704fa01bc0de82890b8e268406f88da81ab1444248811481a3) (ReplayFast.packedGroup 6 0x46e15e8a5e804b005c0124113879a2fa2082c55d02e1040e2d0818c80f7001c03d40fd867205ba079c64f14cd039e28c868881cb007407340e3803a0e5a06ec51710b10366107824d16e502ee0eb834923e9025600382270179024e2f381128123101402e852f2359023e2c88b2c8117096414d408986920d0c0944041806200f402081f703ea212a03bc4df055501d607b8d9080e718d4249817e807f07fc74b4033806601cc045803f011201dc06e80950b2e01d2045c361048101de288851500e600fc0de81f300ee18c451e805110fe18ca03bc1bd007e01bc0f9850f0066003412a81f105a21e240b64073806600fc044806f001a166436f86d900ee0dcc1b582d705a201cc08a850f021205b203bc6d9007e16640198077011614542888a3d03e9022e03781bd0012045450d864703e60db412382530c6a06642408451147a024c27e8137030900ce01f81bd0066022c05d80910dbe023c289851105de03643c74091811200fc019808b0176024404a85110a2603640de80e306c607c2071c03f011200cc04880950a2202ec045851301b206f40f8836b05dd034602881f4812b01bc0048115019604ec0de80948197115454a80ce8177022c019803f011201bc0de80090a2a0b5c0478c79019e1fb43198095867a1b02048c5970195022e01f803319fa003403c81050116023e01f8077011201bc2cc86df0db202ec08a408b801201dc01f82d7008e023c037800d00f2022c2ec8091012a1a8c250837f0fda132c25391d3073e0e8a04ac5db0d520c5c5518c76812300240378089001a01e401f82d7008e033c04585db12ee0244354831705de33ec1b28cb0812306f41ae813703e5022e006810702160b4c4e240798a1e2b2a019c00d0122037428a80330a1e041a019c09101ba144428a85130bb61ac4355800d0112034401f807700de17640c880d9012a038c0948079011600cc2a5408b8112176c0068009069e0fb404540e3837a037e16581f0812b144428a85130b9200fc03b806f0012137c26b82bf06aa152c165863708be0fb44f2809501c6014206ec0d1007e01bc0de81150f6a0b52019c00d0bb2176c019806f0012172428984d509ae136406e8079049210bc5d0808e80f306f4157827d00f2037c4a74079801202540de82af04fa039403c88f5120a04744794079837a0abc13e8f130626247444e80791995037e49388a9127903762e481bd08d218dc3188af11779024600680090112034401f807700de17640de868d0dbe1b6433680bb022a140428785130a2a14443b68129020e09f406c80dd01be07a40f980fd0c5e0244079834f09aa11a2079c1410bda32ba048c36b04fa17643b6806f198a117c2328c8309f6188c366809101e503f60de803f01a201bc04480770dbe1b6405d81150a26176428880df03e61454006850f020e036413e866d03d204a406e876d0a0200242ed868d160a18d41a784a904561a7c1bd862101e6320c048c0e5120e024477488b91136053448f40df81a201bc0448077007e1b7c36c80bb022a143c006866d0a2a04a40838009037a18a431580bd01fa037c03f40fd9c9e17b472040dd943600fa06cc27d04a6095411c40bb80de06f400485c900e60dcc323824704a618d404781f3033212042288a3d05d613f409b8dd080e71724336806f001a06f40048a1b05ae04a407e857d09f900fe03b808900de176c006868d007e09f40a8807301b209ec4e282fb06360c7435786ab0db21ca406e85150202045408188c91166233c45d88d10a0a158432882b70176064c2fe88cc820711ac2ec81030176188408d88d511d6237444a88ed0e2a23940a686512035046e19881ad025a0adc097811b0e4a3544481411b835a08dc37c879b143e1e5408d85fd0c7d046e456811b12a902ee314862b091602ea097c1ad025a22bc482898712ae267411b8561081504b637586ed1339046e0a682ec820706b447a894311b624cc44e893d046e1bb4162832b0ac6102a06ec12906ba29ea06cc03f00e605445c5808900de00340de800906c60acc06682d3057e04a414480d901fa037408188db131a21dc4498d7d0bda36d2081c1ad00ee0cc408188df11aa23ac43785090dda04440988b0702360d7c18682ff11da1a8446e411b847608bc474862b11ad040e0de8a35051a0444508888b10fa0a541488d4681bb003416981291166037445d40fd8332144406a8115016e123c8f740dd85a621ac4608a3500820a3206cc03f00e601bc1698289001a02240a88129019a0afc159868d01b2169406e88b3119e234c45d886b0cc6162419986d1118e20f40cc8737193e230206ec2d30b1a23bc4a3888f0222288206cc03f00e601bc1698289001a02240a88363171606f406c8099045618cc31b83db0332121408a86490a1e03740d185cd18350366346803f02a20acc06682d301fa0364039806f05120034044812906d60d8c03b82ef05aa04542808511020623bc4a3888f022228d2081c1ad067216f40cf883d0e6e040c08888930269040e437887110f208dc17f87a281fb00fc039806f05a60a24006808902a204a406682bf056609f403b85db0d1a22d445988cf11a622ec43582370cc60ccc0d8850d0f46474418682ff061620f446888bd11221cfc39b86a3020619fc09884a9119a06bc68f40d98eae1d6c39b88410b7a)) (q (ReplayFast.packedGroup 6 0x1ac208cc10f01de001c17a805302f204646684179831e2e1413f8ac10f663f0206cc179021e03bc5ed800705ea020c5ce823100a6036431986350b3a10b40c68a4d030a043c15780530876001c17a83af165e2acc2898ab90bf6461483089ff1f910636087818f170a06341068adf05221b8c55a82a9059e0b241658ae5155a2a3c2fe865520e103660878bdb000e0bd4118805301b2063c5c2818d05222ad4112c1a923b506365c2902b1cce40947df818d205d083608782af030a2ad206cc10f01de001c17a8083173a17842ea81bf143218bc21680d90a9615bc67b86aa81b31aa43588317134603620bcc10f17b6001c17a8053047e05e41068a4d19ee064a106c10f055e2adc0c2c291052a40b20bcc08300a6001c17a823f037e03bc2f082250232061451285d50d6205e4354418581de020c029800705ea08fc08c8b9d143210b40df82310bc215b42a5856f07422b5457583cd0c1606145328a9b043e083211fc18f170a2b8a118c0830bc240f4029c23100a62b0a11dc45d022908c611880531fb908de11b823b1666195c59d423b8caa194c59a4237964e2c943288b22846308c402980831d1608dc6c38239879a279a11bc05304623a2c90f90cb157a005401087a70f7e3c4c07590cc846308c40298083157a3c4c01380eb219a1efc50087a7079a00546c3423180a6001c6af41db802a006468d41bf973a17841d883cb19b9068616b8cbe815302a489f8535226102a629885332271014e0298feb00a600dc05490f0830b075c3328bd906ca0ab2054c05302de03ac8838185010617c40b780e900a602a43df8a011f123a648ae83cd002a364a054c053000e0bd487e4053806e014c87681a103b606fc0298185000e0bd42f880a922222c743c191bd100243e20d0c053006e068480341db80a6304c0b741bf80a63bfc0b74053837e06140b780eb00a617c40548c84839b007c0f441bf837e014c0c28083000e0bd42f880a9093a30cc5008763079a052c2f28d94837f068402941af804e076a0d0c1850be202a40bf4053830a05bc07480830bc200dc02990ef0342052c6c58227044a27b466281d90386381a0d0c7610f02339c53e4185830a17a40d04185990206140b780eb0106001c17a8fd11ea2421484180211ae206461e68a00830b0614640418d8d6a3ee417491d6830b3f440b780e91eda06440c6816f034209b4003818505ea06ba0c2c5e5030906be0c881af14fa1e0c6199082835f06440c6816f034209b414a81bf030b03ac00390b9030a0bd4857418581d6020c0318185025e37fc6bd83cd09b60ec427681ae837f05bc0d0819104da063404185e102e206140df908300c627fc3df8a01025e10ec3c283c91b062b6c8d782e91b0906fe04183cd076210ec2cb89ff2166136c6fe81af969a10b408a81ab88520e820c2c05b030906868438191186213443c28fe7034243e43df8f668343001c17a8f4c8323443c04180370bd205bc85580e901d63f6c7bb90b7032242c43df8a01079a360400a80210f4d06462f4803702e242aa0c6c0830bc22cc42578082815309b400382f502de020c2f085d5023202a47f78fe915323f8c35a852f1c9a1e0c405882514fa19641f282830cea28aa054c16f015204660418b9d09da10b400382f501d617840c98adb14b20c5c30d856d01b30ebc1d040a982de03a404185e1044a47d400382f501d609fc0c780a9087e3a4c87b910b031214d41748ac08153020c2f0826d02de03a405480d91f0644040c485331f720ba48eb86b521f5036613680830f7e28043c289cd079a46bc00a898e81533a4474e87bf05d21bc2029c0eb01d200dc2ea818d1fc243ac7c090ed21e23a3c136805f004e04bc0f48d8b0032381c0298b1d235e29f487982e9050643d4052ca512425014e013805f031200dc04190f10bc2001c3be87830efe1c7439687450f8e208c08c90f30322281c10b821f0152029421d80bf018618c48748a0d17aa26ac55d80d900a5064636786d921ea1ad42998696831b020c2f0922882ff20ac7f3416f806e3c5c78e81cd04cd020e04180eb0321020e0bf81a10322020c2f4816f006e426c00382f5213a06bc0c681ab01d23dc47e98027031214c460a90a3037e085622d82e083b7062460a41bf85be0ba40c990a4835f05bc04181ae82df05bc0d04179862e29620b7c231037e05bc0ed8459031a06ac10a8061010643740138fdf031214c460a90e5046e05e45028aa0846f0b7c174819321cd046614a8118841317947d141db887605be1048231034206340d581bf02de08540308027010608dc3ee87411fbe06242988c15071e059487281db21cd08de04188011fbd08c60df80831efe13cc2f290e4842b020c86d420981064372101c05f03d30014382875f134d06c61ba8624831b020c01b90d9031a020c0d841db85be064a0dfc083006e43620d8c78d20fd06be2f4909e8357020c746412f825e27bc3b141a38bd242420d0c083218d064e2ea87da8323020c78a418d8bd205fa0c2c1ff18b505fe04190de82f314c45b54171800e0bd20b7c3b1000e0fe410a83f482bb17a486f4153962e042a0a8c53b0229052e136812e82470d14091413b985e16c209cc3cd0262302c1d8413183562be2097c1e3002a0712046c2b9011904b600f815c81170c9c045411d8906076a05cc5bb0171) (q (ReplayFast.packedGroup 6 0x139c4f44237846e11642748f5900163e9420383f309c213545ed827f102603747d081151f3e1ad42bd8579048b2b1c534814f172d05462a08150846f150429d8c3883a3002c22c81d107e6163c656856b04a211640e883f30016163c656856b0b8608dc27990dd08b20fcc2c783b100160b6c4f486e50c6a0d94506423780723e120e8c1d108b209120e8c03908b2180c20d823709ba074201cc039049e097420b90dc84bb00e4127800b08b20fcc2c78cad0ad6094605390dc849f002c22c83b10a22139c27080dd07e614ec127811481bb106c208811480e311641d884e1094203741f9403980e200e4123c79d08b20ec417a8c4b03760e9a01cc00b08b2091c1fa83f300ce150429d83b10a22139c01c824f891e2e32070c0e11925091e22c83b109c2135417c810f080e2f6c0058489087215e440990e721c23a3413f90e318563f7a038c45900e209161d890dd037706ec2cc8ca481c327a4372863506ca2f52038d10521ba11641f9800b07ea163c656856f0ad615c42e1810f160a101c524806711420b6c07086671b1e3a4c1078071031240546f490130b5a030435a89b880e3091c12289b315a228cc56c8ad700e2194471b4247952e2a7454f89af0ca2030471b42458c12182c56e89b715d6027c6478aa6846f2fe47d941ff9b96006476a4039822a10e42c783f2801711641d88511001600e462b839d0bc2324c1f986dd094503962f28dd48173179486f408b8bca455a01cc00b0baa11641d8851105ea015c1d982f702e200e42f1860f0a46151c2a2853f022a0f3c38980e4801711641d8851105ea015c1d982f702e200e4019840700160f1405c83f307f6022c20d841703a21c4c78d81ff0ee637420ffc49b0fb21f8c3d4870907263dfc0138e8c811711641d8800b01720fcc244808b19261b740dd40b988b20ec4288854517bd022e17b820f05ee05c401c8dd102e211641d8848900660f141c28a0305ee10e42bc808b07f600e42678ccd0ee61c4c78d881521c640cc79f81ff046d022e0b8827d0073116405c840707620fcc29f85450a22045424786310dbe18d404583c9070a00cc35285df0d3e00e431285e28457006c62040398072050a05cc03313ee02e20d1c1a3224508060ee89f4838317a46d24183a13e05ee2f49156817305ec05c808b08b2060c50e8be1167905ee05c8459076213bc26e848903760f7a022c01f008900fe6e0803f1cd102e6045845905ee0ec4179851109120f340c180f30172045420d857b17fe041c09b84f8817316dc50c88730b322cf421c86450c221ab4169851c8117116405c836106da0dac0e081090216145418a832302f6022c1d882f309122edc35641d1876213bc419408b88b2145420383f30a8a0ec408a848f079e129c31a863123be303c11586a5011607520e0c4590956143c1b383b105ea0ecc02b818314a60fcc630852307920f3c072c40701c9060e1d8839b038102e60c18459076202e462b839b18c102e60c184590a1e0d9c17a805707620ecc61384ab080e070452983f318c2148c05c80e583a203941cb87b10f5a46ec660849b1fca126c4bc8d8e83a343747028e8d1b12004c53a41c18762143c06e857309c2132a0c1c4590212042c28a8367030609cc2bd83f2836301a420b89f323ee0e9c4dd84cc832f17242dd81b08117022c0e0819682670b1c099408b844e022c0e8856b094212dc094850f14c613320cbc62f03a2022c1138593048a080413a83b1032d080611381d101160802122c2270116074412282008383070431582270b26022c31781d109b203cc12781b70252298c2eb81bd04ea31e424a801100d60dd421185e2848b091c09b81f8840312dc09441c1844e164c04581d1037a177c1008387032f12dc5e18128827b042c0bd854a811706f4007803703ca022c35285de8117093c0f28037001e001c08782470c5e07440de83f9032e18ac2ef86a70d3a1ca40e0850f03920944045813d03f1022e287850101d203b408789d50a221374045825d16c609145b38b4f155e2dc45a2856108de160c19381590dd62e6a12ec6ed04ba19445a98b4316962aac5af8b6108de0c9c0ac855b0bf614dc8038441201909765b28b6d16a22ac45a38b690aae11c419381590b162e6a045c0370eda022c32a8653175a2de45e98bd115c22e4412c85fb02b23fc2045c24508de022c5eb8b9f16fa0964587408b8dd6195c5bb8bcf171e0ad404585830ab61e4c2da425184a22d645ad865116b9094612e82511789097632a8657179509463298bc6832f065c07880ed000e166427a8cc32199065e076862f048e1edc07483b1032e3c52127c5a1044e305a0f2c34b0b321b9209ac50d0e7e1cdc01a81e50269093636285e284931f9c28b8114848b2eac5aa8657176909062f48dfa847f04dc61340ab826e32ec02a8253015607c41b181a6846300cc501420d806e175400e86ff0e121d940e9c7b117e906fe21183a083372a0c5e4418d8b361d9a0c2c515199105e62c5819a82df173c0e941398baa2e6208cc1130271020e01b82e280a717a47ad4037806e014c5d44037806e014c818403780a600dc81a80830be2014c52340d9a0ea179483d4083810603ac0b7408380a6020c7e081891cd1020e0878bdb000e0bd404180530bc2175408c80d919ae0d941b682ef02f206fc230862908a6) (ReplayFast.packedGroup 6 0x23746958d0307460ec44a489931a7503462cc800d001222fc4a6803315e218ac4f4834b12aa199c0698a8d12ae0b1442a404980fe1454019827f12a225340068009058622fc2c5806f0bb606f44ad86370672301457880d10c6224cc073883b108247343ad8049036a051c254810101fe1b2448f889f05e20412073c03304fe254421385db001a06f48e8865f0526198c4f1895701ce12a2024c10f15e206f46028339006609fc03780fd02f202740a78855113e01241ed804714fe05b2162c8dd013a340c2fe865c858701fc127c11f17b501fe03f824b049e18da15fc03300de16542a7424f801a06f40448616849700cc0068cb9152604a2068c1bd180a2bc4125863080ff0344019827f001a002403f887b049e06a44a8424f801a0024019827f17b622fc4a6824f121a028c74e8e570a6a3a42127c00d001200cc13f8bdb117e0894499811101c300cc7c18f570a6a3e3203fc2bf17b60344213803301c209ec03f822502820a4449c88bb02b23f8c72b8fef08821a54133894709c2093a112c1bd044901fe13d8bdb084e00cc0a0829105860ba472b817d00fd0b0e13d842702820a445ed8033037a440474e8fef00fe056415788c709ce1104133427b884e00cc7ab82e91f1903865ed80d101c239440d4897b11960274430827b0146245213dc27b1032034a13dcaf1037a3014213803304fe092c13d89f8835300cc037834681c30344019806f068e2f6c01981bd110e232c088893f03522a4c07042bf81a206d465c8a4b23e906d6019818f04fe06d44a881df806606ec1eb8fee8377307c01983fc836b00cc0c78427036a0ba4880910b1f1a3a742988189119506d60a08033031e109c0de8fe51fde3d5c7f18e570a5e0a444bd88cb127e028c0d4871681c3476c31b40d1806600243fc800907f20fd4019827f00de06f42a080e1022a06ec0da848d07620144068896907b2204c0ef88dc857b06f44d08d4d1a9631f46a440e180120fe42a083f5006601bc00685c9057a12fc59e84d7083e038215ec4d9057a144426b81bd055e0ec40198267084e0c4c49c83ab12690af6213803304fe06f426b82af062624ca15bc5db001a00241f842b588c2099a14dc03300de16442a7428f80de17643b683a70a2220ca13ec5ef04cd09c613e803304fe099c138891e851b3e0431d8e5085170fcc227823a84eb0ba412f4153898a0e841e684d5098a03ac27084e907420e9c1e485d518be04542b8815284e700cc3c54267a192405c7f0425d84ba138426a81bb089a0ebc62e83a084bb2be427084d5037605441f94257810627da0e9c4c5024b0f341228b1103a60e8409285d50fed091e2608931048d094626081aa848f130450a424587920e842408af8845713b462c421387a204520e9c0370ed906ee20a8c8a82e3106c2088cc90759031621083d10e4d029e26e811480e3139408a40398f92074a005c459001601c41d884f309de0314247803919ae2644649403988b201c426e84ef076213cc062848f022a106c63080a7007202e605c90e4807301c4279817108b2137427783b1018a123c08a841b07e615c463080a707be208417b80390036374201cc17108b201c426e84ef076213cc062848f022a106c1f9857118c2029c1ef88210a460ecc01c8c411e4101c617b80710072125c0058459080e1fe402b83b1076606ec11583f307f6091412380271d3a395c76d8212848f1164005803900e2125c3fc83b1076606ec203805704560fcc1fd8245166d08ae291822b0e32091600e801b1bd908ae0138e57018e3a2a0ddc459001600e403883b107663d5c6ee8f8d0a6608ac7c440718072125c005817108b2101c1228c57018606ec291858f0ff20dfc2a6805707de15c41e68153093e46ec0388f571bba3554728801f0e0101c60388027004234c2038c71900e23742122c039092e002c22c8f7f048a30b43d087e500ce324c64883f8848b3f7c2038e8d00be009c01c800b21ce14cc7028719003240ca100c5e920a5077e0ef89f50402078c85041bb88b20ec41f98417037501c600c80131a8100e622c824507f20ec41d983f307f6019c01c8071080e3a4c7058fe50036091c1e38f84848f116412283b10a220fcc244800b09e613bc06e80e0848b00e403882f500ce08dc0058523080e091401c80710b1e002c2a685710ad6170c1c48459076214441ef817110423c6a122d10b1f0a3a4c7f28c4f219908de00e8df283a33b047b9417582ea17a45bd41759cc242d2062c00b08b218d431880c513d101c6038845907621354128815080e301c422c840707f20fcc02b806707f60ec41d981751bc6395c00d8027166d05d6203800b08b201c42748bdb07f2019c1f983fb09aa138406e83b10766094408a857903a215ec2aa84e7075205d400d8395078e1ec43c289fb05d22dfc74d417587f2019c13f86191c2a09141fc806707c205d42e986b51b8d05d60c48a31158e2afc560830f02ea1a3c2c1874915921f544f484450c6a11cc12b89b083a309fc0e886191c3a370c70f8c2b1c41074600d83c71d1501c6038845909d2002c0b882f500ce0ec427084d5076609440a8811507e615ec1fd8f5703a20e543d887851efa3e34174825f04c6042c76c41d18036377201cc03903a201c411b80a7048d08de22c8237076209462dd800b08b2123c31a8631049f))))) (q (q (q (ReplayFast.packedGroup 6 0x22fc03b8933022200fc03781991292165c01e85db037a113c08a851300e62434578862f147a010433982991aa501ce019827f00ea01bc01f8597007a113c08a850f129e144c2ec81991816002417a8045001a21ec0248bdb117e01dc49981111292109c0de807309f63e2c15b8293011e3dc41c5894a80e7255c2ed865f0ce618a44aa823500e501de022803304fe0024006807510f600fc03781991292142c0248bdb117e165c01e81bd15260894157866b12b6243432f8957066e1634163844f23a2045441e850f0e7e253c33e82c10ff6338c48f4075807a00cc2ee85db0bb2002417a8c8d04cd01ce23d85fb06ed012601e803f00de165c024844d014d0126022803f0b2e01bc0448289033200f40de8073090e1214024896909d62c8403f4073811200fc2cb8045001a01dc09481a706ca0d8c037819900e6092c01985d91816045445384d90a1e18cc2a68074811300fc2cb8045001a01dc09481a706ca0d8c50d4077807e01bc0cc803d008a01dc2e48487090a1134024805109d6022416589e506ca19b2044c051037a25a45c0807f81ee246a03bc03f0b2e01bc0cc8073008a092c006811509b2137426f850f0a2618cc03b837305920b2c0849209009e262203bc03d001200fc2cb806f006615341fb81150a1e17640cc8c0b001a06f4155836106ca01d457980790e4609c203ac03d008a01bc00681bd00a207bc4b486490d722cf415e4073807a011401f806f001a06f4578844f011211740d3811500ee04a201ec045007e01cc03a85bb182e01fc01e814080ff2bc400681bd011204a40a182ab0cd6047201ec03f00e601d42288483090e0114213803304fe089401e829104fa24ca03ac073007e18b4578804500de176403f8141190e06642cb8c0b013a045404d82250a2628f40fa81f712d203dc01e8299038230a43618d6080e700fc0378073028201d404ec597014e11a203fc03f00de165c61c846880eb01cc01f829b084e01bc03f82910332165c234811509aa08b403a409b80de08ac234407f807e0a6c019827f04f603844a8407583be24fa039c03f008a01bc2dd85c900e6092c26180c900e900f6028803304fe0034004827b1aaa21ec4a4803d10a901d6022803f090e120c028848503ea25a403a407380e600fa022c03f008a167c65c8c17013e01ce2428632808b00fc022844f00e50116019827f007e026c03f80451cae034c0b9409b80fe00fc0228427006617640a0809d013e121c24184810746204c04d8fe31f82028c40b801d0b4e09ec274827c813700fc14d8e5703be232c48a809b10c1027601f80330e460ad203fc03f006601fc04e872304cd02762308451013d01fe0de803f0c5a00cc3178c05053609fc037800d0bb2002445f895112b625542c38339013a03441fd855908ee01fc0698855027616c4347880312b21f44365840d00da2772068c03304fe034401f40d78e16050204ec03304fe00fc0068009117e0274068c94b0902034204ec03304fe00fc069809d10a9034e24380d0813b00cc13f81bd180a00fc316895500fe0a6c4a885590b0e01140378515098606644a48521076e0efc803407f806601bc30186050d962562022c427007e00cc13f8141008a01fc14d81bb12a20ba48808e9d221600a404e80d18b2e027a04ec03304fe25442ec8483090225841d1896f10260e341c5852c80ff00fc022804900e701bc28a823a809300cc03780090b7615348f54045807e00cc03785150b2e0454022844f0a9d011601f806f0bb6003428a8597022a1204019827f001247ac254824f04de012402280730eaa040454082d304f2343c44f88970dee0d5a039c91f117205644944049884e00cc13f87b3208640dc29a8950808b176c00684a9084e00cc13f826d008a0ba44a8889f0a6a03fc78c40458066446a01fc427006601fc01f8049008a01cc06882e9013a063c15f8479118e053445280ff1e4903460398045009201fc01980d1031e077c4bd40d19f82109c23c80a3124a139428d40a384da3faa039c03f006601cc1338049084e028c72b84411fc5028e01982e92202110474e4073808a0124270859b09de06d2022c049007e01fc0958427006601bc05180730f660ba40a091011d3a205c2209017076214541d98115173a0f3c40986fd131e00740224073814601bc03f80d10a2a093c08a8049007e01fc0198e571fc6110413383b109d20f3c0398af1029103460518049007e01fc019806f02823f940ef8e571fc63f0401488170882099c28a81150e322e7400e8812814701bc01980490a9e25ec0ef806f006601242a7809d12f600fc21385db001a12a47f78033001a002434a8693130225fc54987550a3e0964492409d92f600fc03f8159049e231a024c00907f20fd403f818500120fe41fa807f006601bc2dd85c9091612242a6863515e212dc31889e906962a3406b84eb23bd00fe03f803304fe00244a6804907ea0fe404e803f1219027e0378515022900fe00481850a2a05c4209848d041e215447b809f007d0276004804907f20fd4019827f129a01fc0de8c050f2e23dc04e86310916061204ec00d001200cc13f84b7117e164c1a580d30a2a215417c80dd013a00fa024c1a9001a0024019827f058622fc4a6807f00de14540248599022a034448680a300de145408a85d9037a18d43f6848b091e) (ReplayFast.packedGroup 6 0x205c72b80270e32006400a8de31dce3574214842d13e102962738fe481473f04073817f01ae48947ee80d51fc6034c7ab84970146017440b8de309da029c01b80f701dd028e3258fe70146357403a83cd076210ec1f5852314de0292051c0a3025d00d632584c50be6138c26b853d036e00d40df40f797d20f2420e40ab870202aa073c17f09e6034a071c137095629ea06bc0d71fbd038636c8e4881bf1f2438340d7a44a035406b8fc081bb007c030871881b709b400a81cc81af33b47ee40d59fca05fc5f984e71fc1034e5f98fe081a314f45ab40cf84da319c4d440cd8ec61e0c12d8c10819709b414a8061147d032600f8ba4817b0a540138a3e816f064c11840b580463142059c0e9015902c613684b3237d0026004828c815f002412b40ad80124772055c0091039029e004863a813f002434c409d80121fa204dc009233d023e00491b8811b00244e1401180120042044c0090bbd021e3068485036e1aa203fc26d234901de0a984c501d6091409284d509c23324123811480eb0f342d483b080e70024637406f801246e409b80e900ca0a8c09484f1034d0146259826d0e662eea027c3cd026213b42254049879a32ec53f804904a6037a024c0090d3230fc27780aa808f0eec071404181da13145d7403f802a07741488180807b045426187fc807700244fb403587a6084a019c21100a1003606d81eb009d002600485e902810026004842700663f9c1749112801300f4019827f00de002401d80350dc2011c69c8115001a255431480bd09be21b2006c03304fe00ec01f806f006a1b8401e80471a720454287894f0a0224cc486832f0cbe0264213800d001218e411a863508be0a6c4a881410522072c46e804910aa02bc12988bf0b0e067c0208757019a0b4439f89570582247a024c03d008e00ec03780350dc234e408a86e3001202fc26f8afe808f00cc13f80350c5e2534315895508e21bbc01d86e1007e24cc32f803d013201bc00680090cce255c15d8047117e02dc0d6858b066203544a481450a12204440d87d515ea0814224819d07c214942a78950808f00cc13f803b006a18bc370806f001221b408184f30a9a1fe406b8950806b00cc13f803f126600ec32f803d0bb60034004895b0ce61ba401a8333019a24341108229021a0bec02380ad031a02cc42a887b129a18c436b8d2911ba27ac15c8843047a2662023c03304fe256c01a890d007e176c01d86730a2624cc199865f007a0264213806f001a002445f80cf0b1a02c48e8894d10821d6c0a08291144500fe01d865f007a0264019827f001a06f4004804706a60d6c01f89571526049c4ad88bf006a163448691d1045220f4420875b01fa043c1548355059a237409a887a808f00cc13f80471526256a023c03b0cbe00f404c8427006609fc00681bd00121ba401a890d045200fc4ab8127117e06b42c6833923a220f442092070e7e1d6c07e810f05520acc16682c90f3621ec48f826b06e100fe335803a806b1b3c01d865f007a00cc13f806f042e0cdc69c863708be119c14d811512a216148e8883d0e7e144c019827f007a117c14d895100de119c08a84650076197c00685d90012255c0cc85150896135c4a4887b172a33841dc8034807700cc13f803b007e049c499403f806609fc01d832d12b600fc31b803d08be0a6c4a88585121a02bc42a8233036601bc5f28d39022a140419b86330dd2109c0de814105260a140e591d111ba20f44218d2904aa1cfc4cc89570cfa09ac0f882d1123d00fe01d8349007e043c2cd81a4807f00cc13f803b007a02cc4a680ad10aa11cc04c800d001200fc4a28691128221ec06688dd12ae08f41c8403f806609fc01d803d016602b403780091266011c5698049022a00cc13f803b065a256c199800d0012047c01f887a809300cc13f803b065a256c01e80b3129a02b442a84730366162431886e901320024247848b12920fd44a582bf12a211b4285811f10f1011e2cd803b806609fc01d895b03ca00cc13f803b12b6003400488bf007a109c037890d017a02d468e845f08ce18a40b5829b192a1b944aa850112a224cc1b18365046a161c5058041806609fc499890d066a00f404c8427001a00240cf87570eb21cdc3ba8219050a072c46e8047240619bc43d403b801a0024019827f117e00f404c81bd0d9e163419c8049008224cc157810f01fa1d643ad877510821b5401d890d017a3474319845f0536254434789590c2623dc117821900de00f42338115006609fc22f829b12a2119426c870a80770034004803304fe22fc01e8099037a01240208933055e043c07e87570e6e1d6c19c86e9035a0d0c11082ab0cda04841b580cd0592237443d8957123e1434099811b01f200ec47b889f10aa021c1054041801a0024019827f117e0ce42c686cf007a0264213806f052a198c07e89570eb6144c06688410082033c06580b1022a163c1fc80e680930034004803304fe22fc19c858d007a026421381bd23a221043ad80fd021e0abc5058932808b1d6c07e404180de002405e8d1d144d00fe0878427006609fc03781bd0a02137426f84d90a1e144c288854d051e255c4a489510cc600fc02280411ffe45a42999158808b40248be853322e9010615c83bb0772265201fc08d21460eec856403d808a00cc13f8009001a01d443d804917b6)) (q (ReplayFast.packedGroup 6 0x28c0a084e90d1a09fc32f8003219643e487e8f8305d219dc0c484d517b61a145624141800644040ca80e58006002c07284e7226e002c66340e58006002c072812589ce3b0c00580031b5903960728003001613a47c140e58006002c81b800b0146039400184e705d2017c01381410e0a04946264141801600748a985e522a1039600180e509ce342c092c00b052a43fa072c00b003a00540a79155028e368a065c05f1d2100c675d8e230032413a001c4e7000606540d480311e6a179479740318352032c0188125003603946ec412583523d0c2f28f3c8063032c0c6806d035200c4001864f07c2028c13984e917b600dc0a084e10aaa170c29e81b908561f4c2bb86af0d520d040cd82ef05f60dac0b982ad035a06c40d5812483633b7400e8ed4835706240d541ad9e86007478041ab852a28bc55c89d70cf219ec54841a9831a051c001418d817230d4065400389ce000a0a9c10117450496722801d1c7d000e274800280ef30d4019cd89002a40ca001c15300060f341f083b109aa01dc019848718ba06cc092400380060a8400180cb003a3acc2f28eae82a7000c06581ab031a06a426a81528357349c00a8e3e82a7054c3d28423116106a661a8e6d002a34d20c6c18d002a0064689418d9a5a004c6de41498bca3e4a098c2091f3904ae2f6872e81b343142f290c28007032c00180d91ed217947b240d9802a0f8406c81310256356a098c1b300ee07fa095c0150bca356206cc01d1efd000e065818d00061cc41f080d9036617b409540d98032072409880771425000e065818d0006067c1f0801501b206cc6cf85e51b39036600c814903b5000e0d580d90196410400181a88357032c0c683e1002a00640d581ad036606c46dc41b3879a13541d88251098506c62f28db6835b349403b8dda8357032c00a818d00060f840d481ab173a028c13f8bdb03120ba429a81a50e062b04141843b19ca075c17985b7098227a416d41a987c20a540d441ab9b0601dc78841a9814606960c4815985d205620c6c0cb031a06940d3d1270bca448a0d2c01d033f412c2f29048831b06348728295019600041f080a3102606245bf8aef0ef906762f29052831b032c00e800307c2410c8208295014606243d981598a6a2a82065c159019613a466f415989ce032c0e4818d0f321e1c63385e90f060564839416f821a087c0b7419584e62e7401b84bd0371032e27380cb0bea3a54065c195004e032c2f284e91f1506560ca80cb1d0208742f29119100a41020ccc5e520590656273908d031b1794065418588761fc2043c64f010d01be153806e82ff0b5c263412d803604b20bcc0e71c9501a62f0806882e7144c29540d580c603520b8c41712c905b60748bb882d70d8c1524143804e07a2065c4e909ce433c0658e95004e3e1a065ce9520763e1c88880cb221d00b62f785e9005a050c876402d8bd200b209dc13b218d00b6881802d0bda17a401b800f0462444207ec0630145012604d8e1a805b00b407e85e9009217bc1c0809b002a006471682391a4105562f4811581363832016c0fd02aa045401685e90092035c0468e0d0146017480840fd82aa17a42f7816b0092035c07e86b7014503f600e80fd014e45320b5c0d721f105562f7815514ed055e29880a282ab17a487684f31f0d053e00e8f38829b09b47c4405b80b6382209dc7090f9210045b7870681ef09b407b411d80464042024c0d70092028a089c23121e50126024814f0bde044c08e8015003a012401b85e91d6e04ec7574113823a005400e80d70092053401b87e1022617a403ad17122ae01d46d741138bd214c400a801d000200dc0078155021e06240778c15046236d48af811322f5055601b800f0462055a08ec0d70092053408e8be7006e03c42f48eb71d5e049c011813b80ea34ea08ec0d70092053401b800f023a05542f485ed027505562f48029043a1e0c01b800f0462055c0aa815989a246420abc5ed13f90476231804901ae04740a6c5ef029a007400a803702ae043c0778eb90bd236a4089915082af00dc7a3414da2da1d2c01b800f0052017c3828783046231b4074814c829f00dc139414d9f06134487e40498bde01220a4c1d31ba5051e0688140828b0db45c58c26809336ec02485e90287139c2f6911082831354270803c81a3193c0684049809239fa09dc231231101262f780488263005400c815682570054098411b8bd23672024c049025600546dd811b0322310a08dc01d02b901260958015003a035c0e48eb90706046c024811f046236341e6819319ee29345f78cd68093035c095801d002a00640e48048826b3c6426d83cd09da2e74099c42d035600f2098c5e91b6901268748d8d21b6382478c83cd013e012403d8b2e825739fc3b7805f0052035c8088b1a824f14b425583a707f61af208ec05f023904868d181c2823f192c039404f8226013a08ec0292021046e2f49150822b035c58d40df8e12037a088c5ef21d504260ca89d0820b00dc6054103801640d2080c01d15cd035e2f780d681ff008c63140fd803a006471240f980b6017c6e040b584da02d207bc73d038d01a603483a50361039e00e80191c09035e2f4800b21d9035602e8de281a706840fc40a580ea00dc3cf40a39fc6028c7e080e702fe035c9128f5701a63fbc26d80a50a5e13b42f88b9d022a) (ReplayFast.packedGroup 6 0x25c050908c812f025c2f8883081431f2c06f808f0142179407d410b82ae037207dc5f11d29037e2f283e1007a364206cc4ab0de5033e29780dc8153384474c8401003a01845f14097812e023c050c061003e005438483e10f7e028a04bc3e1007a1ffa047c0032072000c1f0803d0146023c1f090851b1e00b40ee818f221609fc29a82e903e62c02047c3e1039200f400180a3210a363c0019039011e17c4749408f80c6000c045c0db220d013600d80de809301742008096807b028c02483cd13ce012401e8003070601340278037002204d4035404d807a045a024c049007a432a025ca1704bd012601e804921b6031c7c184f3022d012601e800321ed00f60248191007901261c1803d079a0ec45ce81050022279c035859700060f3488185e5221208ac21483a1085a3c6a01ec03d0116279c02583b3009a068c07880a70a620e0c0c682410091013601e804b009a022e01e808b0096023c00180f5014e20043ee8765009614c41c1870702aa37e2045c03d0006279c02583b30306000c0458e59000603d40538237011600b405081470a6a442a050c0a700060f9a047c15d20fd022e001908480a7000c84f800302f5013600190950006118a01ec03d00060134054808f00c6014c04584f3014239ac7af8027033a1c62050c4f300c6007405086810e323a9c0138f9481433aac7cc915d0fc62ca48a4408b807a023c026805300c6022c0cf801d0d020432045d14b0bca4512029c00321990136047803d009a022c06380a1019e0ba43df878504c213cc02980630a6213cc063801d01621c240e78f76819f031c06784f31ed5033e063801d00c61efc38480cf005217a476840cf89e63dea050c03d011e013404580cf02621e6400e82e90a62018c3df874723f202840b240cf807a013409580d88117022c00190388117022c08584f305d200740318003019e3a0c5748e52819f00740018ca703a1022e0018174809b00f4047808b019e14c400180f500c6410c1748a010f7e1d1c3c2816504c2061c14181d5009a04a409e40cf818e14c40e48063003a2e4c067865f09e63e341748a010f7e0ecc3a3878507fe051c0b1816504ea098413482650662111c14e8d090f2212c42a440cf803a031c298800301ea018c61182e914021efc38c87470f0a059413081870506075402680a102523942050c06301423192045c003011639cc7658bcd003a0ba406784f301f5033e001874e8117000c0c780cf170a41bc174814909e62f6c0458f628293000c56640cf8292033c279801d02160ba400180fa829314d4085c0032215023e001803d1766063c04780b91d1a13cc3df8f7f0e8e204c170408f8006456c756912105d206d42798bdb1f36022e0c4827f158100f6045808f007a042c0a48193204241220c9c0c709e6014e0298f648293042c01e82012045042e01e808f0a62022c001838309e6042c118819305be04f47af82151cd504f60638f5c807b00f400e813d005a023c298808b00060e0c0a48e7b0462064c16f8aed09e63dba0a4c03d011e04f401685310116000c1c180c70462064c16f80b109e63dda01ec13d005a023c0459091005a39f429884db00060e0c11884ed007a00dc0c9824d05be186c2b8814909e63dc20a4caed05c231ac3a091e6827b023c298808b00060e0c279810b003a08c40c982df027a3df45768e8a827b13cc0638b931f11042e04584db00060e0c11884ed007a00dc0c9824d0c3615ac52c8311027a3c52047c08b09b6000c1c1808f20a2411c83480f50bd2409411884ed032600f4126861b14b215ac188813d1df1023e04584db00060e0c016823109da064c01e82df049a186c291856b0ae2023c0d88e83003a2bb42798f72811f0b7c1c18231000613cc04791211d463e4400e8aec811f13cc16f803700c6000c047801d01f73a4c5768f84811f0b7c0018f9b1d5a062455082831e76295c085408b8116033c04780fb02631cc44e940fb8172137429880fb149e41c42f2907681f70a7c61e816f000603c481f903d01f637b40988eee811f033c05c8531005a023c721908d210e06cc845408f819e02e400e8a010766023c4ec810da28217948a3408f819e022c05c80630a6228041d983ff053e30f40b78b93053e03c426e800307064454047801d00061c4c688855281f7006c07d400d85460034086408f811e01ac098c6c7026e29ec4f084cb0ad615cc1888d050d5d033e00191090006196a045c08b019e04c43df85a3033e00748ae8148833b00748184131818e14c47ae802d1f1212cc5c9826d1eea1bcc7bc40cf8116000c06785cb2275033e0318003159a06dc098801d005a09b40ce80cf217106762f280bd1d8d04c6158918c819f033c764408b8006022c29887bf0f0a067409881a7037206ba0cec19d20ad06e658e90e4835f3ac40d79166836f3ec42f28fb4836b000c045c08b22b106ce259826d0de506c684f802d20a105660318158835b008c4c7400389ce000a0d5c05d1bf106a602e8e048337198434d41958016436a0c6c01b028d05f607580ac8007000c53b87ca82e7006c5ee400382e6000c2328c7f032a089c0be41738f1a000a0a7d11b14fa410a0a4c1491f2d051e20087c10e0d050602c8de2824b06848ef40e580be3f8a001c00b01ca000c09240e581ca09740a0800309ce43fa0a0c0e504ba))) (q (q (ReplayFast.packedGroup 6 0x7e2054c26d003201b409b81450eba07640f681c514f61d8c2558732810f001404380a9017e0254068803b014602f47468d89006604fc86d40bd8076028c5c980c7017903467028b931c2102fe032803b1c1502a604390d91c0e00148758099807643a4878809916523f8204cc26d003a3a92006c137053e0032043c005010e02640548e8d1b12016406d90e28153002c0328b9300da43f40548d92817b072487e8f8909e6025a04cc087012b002c01e4087803243647478059010e362c00f86fb0e3604b48764087800a43ac86c8fe1018e3e04878813700da09b40a2875d03b23044416876280f3007c3d7812c80231f5c05140058022000c0028e07181243a201cc09d21d100160088003000a43a487980f3095643c41368019139a203452290ec800b00640018e8f00b213ac0028f808023004403683e1070e01ac4414011800600442758f81012a000c01c8e071d1e43c401a807181b6362a01cc09500064364747801d000b009c00287050ebe1e0c4e490f08023000c03c8011098a05b40a38fa880230254068864f00060e1c13990d91c0e3a3c7c08c3d09b2004403885bb1452296c01c90ef21e2190c10380db032e362c363816e807330f400e8003041a00e400f89cd1b16098c09b89e102dd01e603c8086812b000c03080631cb501e608783e10c9e000c26285f301462d04291854300c613f41fd83e900f21f140b38a370e86057a043c817000643cc86c8e8f003a02f403ac26d21e100be018802f01d6021c789402f810e00c41c3802f0136380a017c031013213ac0438f7d005e01d486580950c9a006402e813b00ea432c02e801913da076432680730242434204ad031010f02640188095070e089c1188a4d0db2281c31b84d7010d025601880bf01d601d40518f25012a3c6205fc0bf18fe0a0c03a8031013213ac57b8387013603840bc80d51d51038663f828300ea00c42758387015a028c02b82e904c2179c3c18f87022a006452140d59d1200bc05180d505d22e9a05fc031070e026c63f828300ea02642758af722023e3470a802f003201743828783029d025663f8283012902660188003050209da047d0e302fa3c8203ac08f088500c62f88030808b10b426481071a0e30ea018c0450062003c01b809900ea44a4118815480eb02640188037001e011463f89ed04620a0c0ec80bf20b62d248ba8181003a00542f28074817f00c404c8037008a003c1188c1c813300c401b800f008a08c404c8ebf001e00dc11883b4813300c463f8283011e02fc81a90e921e202647f040bf806e0114007823118fe0a0c047816101460a1c2f5911901332a244004031806201148758c1d01c2110c04c804480b7192c0398d568063110c022803100b602641da8ebe813327b463f82270c9607f48f98a4d0db2297431b86c708ce1aa42fc854a80b700c402290c901c20ed2018c03118fe27b414181d9206a43c41368181003a00640a490d88063110c0228af7013200c405182810c9607f4039822718fe27b48f98a4d050607643228bd9198a039c589814d030100c6022809915ee110c1138c7f13da199414181d901460a1c32581fd23e62934039864514ba07e43638cc50c36016c0188523134a2b3c0c04099808a089c6ab8280808b02fc8668045017e02640518c7f0506442c87b809585d209840ac8783030e1f1c0c28094817f17c404c804518fe0a0c05f90e9219243d42978fe100c6405c0ac8261030e1e0c04a87c7100d02fe05f809919e2028c63f828300fa31fc1418227008a001c8808531025603a47c68b13026a46dc00c8015030e263c41c8618825712940f34123806e005409540bf827a0266022808f844e31fc22f870d17ca048a022c5f100890196866808f21ed011605f80650886028c0c7827f008a026c0ab91770bce462a022cc7f0506089c04c81c900b6442c86690eb1c1643dc1748159003214d41308b3f0f061dfc19a8a431046086c34d80450eed055e86690f705d214d44a940bf82ae01962f88443031e057463f827f05060194670826712a6026c87490c91c0e0984404870680cb05740b1801d0886028c4f681d918fe0a0c13f8227031e0594299816903fa47cc0ba80650136331457f8953017e0ba46c38def17620eec02141758a66007402d89a51efa0ba4130878318663e0a0b4c1690bd630cc3c18ff321a905a603e90ca82cb05740b184430146079c8f9910102ca031c7c64165803a2c4c7be4163888604f20aec5f102ca05742218163044e31fc051828300fa43248658e0300322c4c7be81690769016e031805a82cb110c7f7910121ae14c463f8283093e1f8c3c2814e82c709fc0c78065011a00444098b9512a505762f8855103fa47cc3b8813d827a028a0abcbf720b504a6094904682ab17ac89e40558342341c0f680550f12145c1ea4149811a381a0a3c5e51f4d04f6821903118fe0a0c03e4135805e1f0a095c021024d04a6047905e824b008c093410d804600847ad40d3854e05a45c1818b01a61d4207ed03301e240e207dc4ab07f62aa2034c00700d20b6206ec5330e3102de1f080fd07c2028c2f880b7002a0284279808f0a62037438c80211ca102de2f880a1011e0f8405187bf0e8e14c4279803d00060e0c6988d5505c20b7c05b898e81bf04940d082a714c22e0a050c0a10dea025a050c5ed012f) (ReplayFast.packedGroup 6 0x240078033004e00ac051800517da179c00391130a6a0ba438181891f0d00161d48bed0c9e00142f980350082150c03d84fc801f000457e800f000200742f384b5222500760198ea90001003e00080270066003c021801d16ea1cac0514043803a2caa007c0010702003c2f08c550501003e00083a90066003c1404033804e00040198039803a203a019c0330057000401380191b9d009e00088ab004a000402380270002010c02240278002009c01c800500ae00aa01ccd11135228b45f94027800200e4015802700be3f92013c05f004e01d47ef4039804a00340008039008f01840154039800200e4754404598f61d8c3c189c9160500e60198027005731ec3b1878313923262013c0f902810026004802599e20002004c00900020054612400d91560002004c00111560004004800d014500260048bf3000100260008027184a00e4612802b23f21ec402384ab00be00941fd89bf077628b43c187631392446c17482611e420a0c0ea80eb007607640048e108073000451687830ec6272401c83bd221d00e60478067221e38440f18008804f000401c8c730002009c01c8fdf01e235740228f570bd6034c7f6404581e20eec015803b028200944d2808507f6148c0ad40398002009c02c803900be022a01cc05f00aa016c02280db21c6384401c910e80b7017c06d90e3018e3e2202ccd8f0002009c6c480c701e2355406986d2804f00040138059001b00341368c9880b33fac06d80330281015602f802b1a2207a2013cd5d0056080c1368d92801b28b44d44005870e01b2000c005206a000400290308003001473480050016028c000827f001a0ba4001818f170a009c2798cd08097359400b9032804f028c5ed8ac103123d72006c0050002410a003c4c502d9001600290c9000a3a3c013838700b20004002800721d201c478b806d04ce028c0358535001a0074878805500b61faa006c53501d6329c7c084eb026e0034879817713c2208487882630956273402588270335016e87690d90bca01cc32690f280b30004002800704ce01640514027800a43ac00280070002016c03890e91e2e14bc013801d00324364703838121da063c13380a304fe01bc030810f034a062414180bb1581009e00280071e2e43a403c90d901e2009c04c8e06804f03c429780610e0e05cc3e484ab0e122734013826317823e0203cc005000e43a429780011e2e0e04876807904ce028c576806f9f0201bc8ec4079a1d2018478b8e0700f2009c7c0806b016501e6297870901221f8c3e490ef052e03ec1f4405b800a43ac0388005000e43a402d80151b15016e0678d8a800f001c02d80051e2e03ac01d407581e200ea034c05f01b9016e0028007006600ec86c80f121d5016602f8d8b019243c202ac499235d00ce02d803a800f001401990eb21da01c400080691b16020486c8079000e3f841338f1700aa01d478b8e0700b2006413a80cd0ef61c1401390f11f02038c4144081800a381c00c800104ce43c44e380f721de07ec20b80c513e605c455481510aea0a2a03cc38500da3c5a038c005000243d2036c0eb110500ce002800121ea00cc86c8fe104ce14cc05890f0806700140198d8b00d3381c02c8a410ec643b40a590f08067000400290f5092e0e14703801900da0b642f08069082e2aa47f08267095614cc7dc86691a123e0478b82630d6600cc11f406d9c0e43bc13389c721e100e602c801900f1001601c8e8b0006002c0328039000a002c01e8d87219600540674005800200e40059139007a3684001913f000a3fd201cc039001602dc7484009803e0022022c0e90075002602c80088073002c01e80b700e2039401c404380be028a01cc0db21f900ce04486271a0a0202007c6d9070202ac11885f91d9a04e2004c0c10085000600090c900023a2c00590cb000602546c390cd2062028c002c015027d00060028001206a000c07e8003006e003c08c8009025239a46b29037003e3f045d485310312305411890408003001401b803300024364078806c80033a3c01b800f007243a402280011e2e088c7f080eb031243ac2988c15022501b613990ea808b00dc0078045022500e6747805b1c0e006401c405b806e001c061841902120fda01cc03707c200e487980459fc2398c1114033800e000c661804521ba3a3402d803d21b600cc0858d8880b7001c0018cc3006e027405c4045801200dc0078c550142045a004c037000e315c1b78457020a092465e4005800a40d47348003207200248198103206e00f40308d65186a007c38485288013001481a80951dde33445ce864b023e136c276805b15b605ac26180df043e0112002c00500123c5c05b8f18801300140058f16800b021c0368005012a002404b80af1c21025e05b90fc801302b402b8009015e370406d8d18801309b40568057039201c400a80db01523a54748812f012e13cc0044071816e3632002c087000a43c46c58e8f015a015c06d4005800a43ac0368e07010e0e04441803b21da43a47f0853121e209b4038829f026e01bc53d80d921e501c687685e521e6192c03985f9193601ec5138cdc80db021c036801900e2025405480b7001643f2054c26d015a015c05480db1d2a078c0c08283017902a605b800b1b1901c6878800521d63a3c02c801904da050c7c080a900e102f60ea818b02fe)) (q (ReplayFast.packedGroup 5 0x9601a8242803b000c004400d80063c6c01f90848003009400040059bde3f72001c04300060074864800500860004001800d1c0e0064878826d009e07646738180809f010c4f68000801b010c00083870019010e049804300064202025c403211d0036006809a8077003401d4037801a029a019c00d013d0096046800d801a125c030804b00ae019c025805500c2013c02e804b00ca0184845803700aa0094027803300da09b40358d71025e002c015406b8096018402a808300d6420a036c04b00c2407a035c055006e00940258061001a00cc1f080a3024635c202ec05d2059019e2f280658096019202ec0a100b90196030908680ab0154006849700124204030c00d092e00cc0878061009e00cc148800d01e2019401685e922c201f47fd4065801a03c410040558096024a027d0cf0bd241f4025c00d092e0022006c04f0bde012c006404f9caa003400e804b800603ac78b400d80124214025803f05ca43340068110809700cc08780ee806701ac019806501da013c2f7806501da012c01990ea809f0154025c06509e6019407680670067012c019806b00ca03a4783404b806601ac036804b00ca409c2798198809701b4005806d006601ac84180a109e60192019c06d0016012c036803d006601bc0519031009e046a037c03322d9013e01b8015024900ce035806500da012c01e81f301d203b400880a304fe063c0198531009e35943d9903b03c22c02027c531002200dc02786fd024e06b4580404b80da03c4032804b00e2028c037806321b501be074803d02a603c4051806f209e04746b4406f81e203a4076802d172a01ba038c00b00d901be01e810101e21c640118d48809701ac025406d80da01ac84385e7044501b62f7822280d70194076800880cf32147784065887a337c0048f6c80c300fc077405d8016420a02dd0830802422c00590831d9e3f4202cc4f31ed9013602e804c80af4214025c0f120fd004601680d7206e17bc016868d07c2015c01e8d650046004401f8eee80230f84017803d0096004202bd035005a43d201cc0390149015685385e72169013e00a8d44808f06a486d403180624322022c05d08022faa00dc40100ba14bc00d91ac8087000c01a403f806a002c1cc803d0bd23644867910f008602d401f805701663e1a021d10f04da433a020c3b108ca01aa01cc3cd173a0ec4230807b026500d62f78dba806717a400590f88063002c865402f80060192015c1ab2105009e03180ca804b000c027401d805e0002007c3e10079003600180f4801300c400040078732000480f4005800640d2000c00115ee00340128001004e00e4000801d0882) (q (ReplayFast.packedGroup 4 0x60018009004a002c0068007004a00f40178001000a00440078d8d0092365a007c023001e011481b400f83ba003c02890fc801f008c00885e9006a0132002c3a9006240c46c3802d0046006c86b400180020034012803d00ee00bc1d4800f006240c46c3802d0046435c0028402801f028c012800d005e000401e80770bda001c063800f0026005401b84f31c25005674880ff004e4042009ce51006e3772007c025001a00bc0088001007a01dc014805f18ea03743df9100801b000c0038025210a0034841805b001e37e46b88037002e3f4409f8e78801b002c0124007800e000483f4007800200940ca83e100020094029803d0022439c03b8d890a5e008c00380371fbe01a4746400780460f8402387188003003400e803f2102001c00083cd0066002c020400d8752007400a400780060024003800b0029001e00a803f2106001c00680011bd6358c09884f30026010c08687d6802b00fc1214007807e1f2c0008007007e37e2003c00d000200fc84382431ae2002c0f1802b000e008402c4007807e002c84180190e0a001c3b181c32111001e01f811f0095000601f8001008600ec01c804f006e001c73c908300c6421c83e8d7103c6005400f807f2115013e00082428073000401f80390485010e0518fd90016300a01ac52f2225) (ReplayFast.packedGroup 0 0xc00480050bd2000478e40059e0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33389 : (runProg 6 (evenMask 217) (s33389,get4 s33389 0) p33389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h21 h50 h51 h57 h66 h67 h77 h82 h85 h89 h107 h116 h117 h119 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s33389 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7452 u77 77),(R u1 Z3 1)⟩,⟨(R Z1119 u21 21),Z4971,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1931,(R Z5962 u10 10),Z1931,Z1931⟩,⟨Z2648,Z6966,Z2648,Z2648⟩⟩,⟨⟨Z281,Z4090,(R (R Z7569 u21 21) u85 85),Z281⟩,⟨(R (R Z1359 u82 82) u122 122),Z5192,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨(R u112 Z2058 112),(R (R Z6306 u77 77) u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3078,Z7099,Z3078,Z3078⟩⟩,⟨⟨Z501,Z4350,(R (R Z7666 u21 21) u85 85),Z501⟩,⟨(R u32 Z1522 32),Z5368,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6646,Z2242,Z2242⟩,⟨Z3323,(R (R Z7213 u10 10) u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z720 u77 77),Z4646,(R (R Z7805 u116 116) u122 122),(R Z720 u77 77)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5707,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z6815 u122 122),Z2401,Z2401⟩,⟨Z3559,(R (R Z7334 u21 21) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R (R Z7490 u82 82) u89 89),(R u1 Z90 1)⟩,⟨(R u119 Z1184 119),Z5034,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1962,(R Z6048 u82 82),Z1962,Z1962⟩,⟨(R Z2782 u117 117),(R Z6991 u89 89),(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z318,Z4150,(R Z7591 u116 116),Z318⟩,⟨Z1395,Z5224,Z1395,Z1395⟩,⟨(R u107 Z2110 107),(R (R Z6377 u82 82) u116 116),(R u107 Z2110 107),(R u107 Z2110 107)⟩,⟨Z3135,(R Z7120 u89 89),Z3135,Z3135⟩⟩,⟨⟨(R u107 Z548 107),Z4430,(R Z7690 u89 89),(R u107 Z548 107)⟩,⟨(R u96 Z1560 96),Z5421,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2287 112),(R Z6725 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,(R (R (R (R Z7235 u10 10) u21 21) u85 85) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R Z771 u77 77),Z4730,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1760 u66 66),Z5751,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2437 112),(R Z6838 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,(R Z7359 u122 122),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z161,Z3885,(R (R (R Z7510 u21 21) u82 82) u85 85),Z161⟩,⟨(R u32 Z1221 32),Z5074,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1990,Z6132,Z1990,Z1990⟩,⟨Z2866,(R Z7040 u10 10),Z2866,Z2866⟩⟩,⟨⟨Z354,Z4214,(R Z7621 u116 116),Z354⟩,⟨(R u32 Z1426 32),Z5263,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2167,(R (R Z6462 u21 21) u85 85),Z2167,Z2167⟩,⟨Z3182,(R Z7149 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z606,Z4498,(R (R (R Z7720 u89 89) u116 116) u122 122),Z606⟩,⟨(R u96 Z1602 96),Z5583,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,(R (R Z6750 u10 10) u82 82),Z2332,Z2332⟩,⟨Z3445,(R (R Z7254 u10 10) u122 122),Z3445,Z3445⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4900,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,Z5815,Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R (R Z6889 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3661,(R (R (R (R Z7399 u21 21) u77 77) u82 82) u85 85),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4030,(R (R Z7540 u82 82) u116 116),(R u1 Z207 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5141,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),(R Z6202 u10 10),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3004 51),(R (R Z7076 u77 77) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z401,Z4278,(R (R Z7647 u21 21) u85 85),Z401⟩,⟨Z1472,Z5296,Z1472,Z1472⟩,⟨(R u107 Z2226 107),Z6536,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u119 Z3254 119),(R Z7186 u10 10),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z641 u9 9),Z4570,(R Z7758 u116 116),(R Z641 u9 9)⟩,⟨(R u96 Z1643 96),Z5634,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R (R Z6787 u77 77) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3493,(R Z7312 u82 82),Z3493,Z3493⟩⟩,⟨⟨Z999,Z4930,Z999,Z999⟩,⟨Z1871,Z5866,Z1871,Z1871⟩,⟨(R u113 Z2554 113),(R (R Z6932 u77 77) u82 82),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3704,(R (R (R Z7425 u21 21) u77 77) u85 85),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3847,(R Z7459 u77 77),(R u65 Z29 65)⟩,⟨Z1141,Z4992,Z1141,Z1141⟩,⟨Z1943,(R (R Z5982 u21 21) u85 85),Z1943,Z1943⟩,⟨Z2750,(R (R Z6974 u21 21) u85 85),Z2750,Z2750⟩⟩,⟨⟨Z288,Z4106,(R (R Z7573 u21 21) u85 85),Z288⟩,⟨Z1370,Z5197,Z1370,Z1370⟩,⟨(R u112 Z2067 112),(R Z6322 u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3101 u122 122),Z7105,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R Z509 u66 66),Z4370,(R (R Z7671 u21 21) u85 85),(R Z509 u66 66)⟩,⟨(R u32 Z1532 32),Z5379,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2259 48),(R Z6668 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3327,(R Z7217 u10 10),Z3327,Z3327⟩⟩,⟨⟨Z735,Z4666,(R Z7821 u116 116),Z735⟩,⟨Z1712,Z5724,Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R (R Z6819 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3564,(R (R (R Z7340 u21 21) u85 85) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R Z7496 u82 82),(R u1 Z100 1)⟩,⟨(R u119 Z1194 119),Z5058,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1968,Z6066,Z1968,Z1968⟩,⟨(R u119 Z2821 119),(R Z6998 u122 122),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z326,Z4170,(R Z7599 u116 116),Z326⟩,⟨(R Z1407 u89 89),Z5237,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2134,(R (R Z6402 u21 21) u85 85),Z2134,Z2134⟩,⟨(R Z3152 u117 117),(R Z7126 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z559 u67 67),Z4450,(R Z7698 u89 89),(R Z559 u67 67)⟩,⟨(R u32 Z1574 32),Z5455,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2308,Z6732,Z2308,Z2308⟩,⟨Z3397,(R (R Z7239 u10 10) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z775,Z4763,Z775,Z775⟩,⟨Z1765,Z5760,Z1765,Z1765⟩,⟨(R u48 Z2461 48),(R Z6857 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3632,Z7368,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z185,Z3982,(R (R (R Z7516 u82 82) u89 89) u116 116),Z185⟩,⟨(R u96 Z1235 96),Z5091,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2001 u55 55),(R Z6148 u116 116),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R Z2892 u116 116),(R Z7046 u10 10),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z375,Z4226,(R (R (R Z7634 u21 21) u85 85) u89 89),Z375⟩,⟨(R u96 Z1440 96),Z5267,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,(R (R Z6468 u21 21) u85 85),Z2180,Z2180⟩,⟨(R Z3207 u122 122),Z7156,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z616,Z4514,(R (R Z7731 u89 89) u122 122),Z616⟩,⟨(R u96 Z1606 96),Z5597,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,(R Z6754 u10 10),Z2342,Z2342⟩,⟨Z3451,(R Z7270 u10 10),Z3451,Z3451⟩⟩,⟨⟨Z936,Z4910,Z936,Z936⟩,⟨Z1845,Z5834,Z1845,Z1845⟩,⟨(R u112 Z2481 112),Z6899,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3670,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4050,(R (R Z7546 u82 82) u116 116),(R u65 Z233 65)⟩,⟨Z1312,Z5146,Z1312,Z1312⟩,⟨Z2025,(R (R Z6223 u10 10) u122 122),Z2025,Z2025⟩,⟨Z3032,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3032,Z3032⟩⟩,⟨⟨(R u65 Z434 65),Z4298,(R (R Z7652 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1485,Z5306,Z1485,Z1485⟩,⟨(R u107 Z2230 107),Z6570,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7197 u10 10) u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z679,Z4582,Z7768,Z679⟩,⟨(R u96 Z1647 96),Z5645,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z6796 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3528,(R Z7318 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z1014,Z4935,Z1014,Z1014⟩,⟨(R (R Z1896 u33 33) u53 53),Z5871,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6939 u77 77),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3733,(R (R (R Z7429 u21 21) u77 77) u85 85),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3858,(R (R Z7468 u77 77) u116 116),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1145 u85 85),Z5007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨Z2774,(R (R (R Z6979 u21 21) u85 85) u122 122),Z2774,Z2774⟩⟩,⟨⟨(R Z295 u66 66),Z4122,(R Z7578 u89 89),(R Z295 u66 66)⟩,⟨Z1374,Z5205,Z1374,Z1374⟩,⟨(R u112 Z2074 112),(R (R Z6340 u77 77) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R (R Z7110 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z518,Z4386,(R (R (R Z7676 u21 21) u85 85) u116 116),Z518⟩,⟨(R u96 Z1546 96),Z5389,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 (R u107 Z2273 107) 112),Z6712,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3335,(R Z7225 u10 10),Z3335,Z3335⟩⟩,⟨⟨Z739,Z4702,(R (R Z7840 u116 116) u122 122),Z739⟩,⟨(R (R Z1733 u33 33) u50 50),Z5736,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2429 112),(R (R (R Z6823 u21 21) u85 85) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3578,(R Z7346 u89 89),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3877,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z141⟩,⟨(R u32 Z1206 32),Z5062,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1972,(R Z6092 u122 122),Z1972,Z1972⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7013 u122 122),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z336,Z4182,(R Z7609 u122 122),Z336⟩,⟨(R Z1412 u89 89),Z5245,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2141,Z6418,Z2141,Z2141⟩,⟨(R Z3157 u117 117),(R Z7134 u122 122),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z4466,(R Z7705 u89 89),(R Z588 u10 10)⟩,⟨(R u32 Z1578 32),Z5480,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R (R Z6736 u21 21) u85 85),Z2313,Z2313⟩,⟨Z3428,(R (R Z7243 u10 10) u89 89),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4773,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5782,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6869 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3641,(R Z7377 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3998,(R Z7524 u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2009 119),(R (R Z6174 u10 10) u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2958,(R (R Z7056 u21 21) u85 85),Z2958,Z2958⟩⟩,⟨⟨Z380,Z4246,(R (R (R Z7638 u21 21) u85 85) u89 89),Z380⟩,⟨(R u96 Z1450 96),Z5278,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2187 u122 122),(R (R (R Z6482 u21 21) u85 85) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3233 u55 55),(R Z7162 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z626,Z4534,(R Z7742 u116 116),Z626⟩,⟨(R u32 Z1628 32),Z5606,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2346 u77 77),(R Z6765 u82 82),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3456,(R (R Z7281 u10 10) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z967,Z4922,Z967,Z967⟩,⟨Z1857,Z5845,Z1857,Z1857⟩,⟨(R u112 Z2485 112),(R (R (R Z6905 u10 10) u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3677,(R (R (R Z7411 u21 21) u77 77) u85 85),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z261,Z4062,(R (R (R Z7554 u82 82) u116 116) u122 122),Z261⟩,⟨Z1325,Z5164,Z1325,Z1325⟩,⟨(R u48 Z2038 48),(R (R Z6248 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u107 Z3044 107),(R Z7087 u82 82),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z486,Z4314,(R (R (R Z7657 u21 21) u85 85) u122 122),Z486⟩,⟨(R (R Z1514 u85 85) u89 89),Z5327,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u107 Z2234 107),(R Z6580 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7204 u10 10) u82 82) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z694 u10 10),Z4606,(R Z7776 u116 116),(R Z694 u10 10)⟩,⟨(R u96 Z1651 96),Z5650,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R (R Z6806 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3534,Z7322,Z3534,Z3534⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4942,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1912,(R Z5930 u116 116),Z1912,Z1912⟩,⟨(R u51 Z2633 51),(R Z6951 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3759,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3862,(R (R (R Z7476 u77 77) u116 116) u122 122),(R u1 Z41 1)⟩,⟨(R Z1173 u55 55),Z5028,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1957,(R Z6036 u10 10),Z1957,Z1957⟩,⟨Z2778,(R Z6984 u89 89),Z2778,Z2778⟩⟩,⟨⟨Z300,Z4134,(R Z7586 u89 89),Z300⟩,⟨Z1380,Z5217,Z1380,Z1380⟩,⟨(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z6356 u21 21) u82 82) u85 85),(R (R (R Z2105 u9 9) u33 33) u43 43),(R (R (R Z2105 u9 9) u33 33) u43 43)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z7115 u21 21) u85 85) u122 122),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z538 u9 9) u43 43),Z4410,(R (R (R Z7685 u21 21) u85 85) u122 122),(R (R Z538 u9 9) u43 43)⟩,⟨(R u96 Z1556 96),Z5411,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2280 112),(R (R Z6719 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3351,(R (R (R Z7230 u10 10) u21 21) u85 85),Z3351,Z3351⟩⟩,⟨⟨Z744,Z4718,Z744,Z744⟩,⟨(R (R Z1737 u33 33) u50 50),Z5746,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R Z6829 u89 89),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3613,(R Z7352 u89 89),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z154,Z3881,(R (R (R Z7505 u21 21) u82 82) u85 85),Z154⟩,⟨(R u32 Z1215 32),Z5069,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨Z2840,(R Z7028 u122 122),Z2840,Z2840⟩⟩,⟨⟨(R Z349 u67 67),Z4202,Z7616,(R Z349 u67 67)⟩,⟨(R u32 Z1419 32),Z5255,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2159 u10 10),(R (R (R Z6452 u21 21) u85 85) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3165,(R Z7142 u122 122),Z3165,Z3165⟩⟩,⟨⟨Z594,Z4482,(R Z7711 u89 89),Z594⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2319,Z6741,Z2319,Z2319⟩,⟨Z3436,(R Z7249 u10 10),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4811,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1821,Z5801,Z1821,Z1821⟩,⟨(R u112 Z2473 112),Z6883,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3654,(R Z7386 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4012,(R Z7531 u82 82),(R u1 Z195 1)⟩,⟨Z1255,Z5133,Z1255,Z1255⟩,⟨(R u119 Z2015 119),(R (R (R Z6186 u10 10) u21 21) u85 85),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7071 u77 77) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z389,Z4262,(R (R Z7643 u21 21) u85 85),Z389⟩,⟨(R u96 Z1457 96),Z5283,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u107 Z2219 107),(R (R Z6490 u21 21) u85 85),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u119 Z3248 119),(R (R (R Z7176 u10 10) u21 21) u85 85),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z634,Z4546,Z7752,Z634⟩,⟨(R u32 Z1633 32),Z5625,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),(R Z6773 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3464,(R Z7297 u77 77),Z3464,Z3464⟩⟩,⟨⟨Z989,Z4926,Z989,Z989⟩,⟨(R Z1867 u116 116),Z5852,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u113 Z2510 113),(R Z6915 u10 10),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3697,(R (R Z7417 u77 77) u116 116),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z267,Z4078,(R (R Z7565 u82 82) u122 122),Z267⟩,⟨(R (R Z1354 u82 82) u89 89),Z5184,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2045 48),(R (R Z6294 u77 77) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3055,(R (R Z7095 u21 21) u85 85),Z3055,Z3055⟩⟩,⟨⟨Z492,Z4330,(R (R (R Z7661 u21 21) u85 85) u116 116),Z492⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5353,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2238 107),(R Z6608 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3317,(R (R Z7208 u10 10) u82 82),Z3317,Z3317⟩⟩,⟨⟨Z715,Z4620,(R Z7782 u116 116),Z715⟩,⟨(R u96 Z1655 96),Z5691,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),Z6810,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3551,Z7330,Z3551,Z3551⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4956,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z1923 u117 117),Z5954,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 Z2638 51),(R (R Z6959 u21 21) u85 85),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3763,(R Z7446 u77 77),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7453 u77 77),(R u1 Z4 1)⟩,⟨(R Z1120 u21 21),Z4974,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1932,(R Z5970 u77 77),Z1932,Z1932⟩,⟨Z2734,(R (R (R Z6971 u21 21) u85 85) u89 89),Z2734,Z2734⟩⟩,⟨⟨Z282,Z4092,(R (R Z7570 u21 21) u85 85),Z282⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨(R u112 Z2061 112),(R (R Z6308 u77 77) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3088,Z7100,Z3088,Z3088⟩⟩,⟨⟨Z504,Z4354,(R (R (R Z7667 u21 21) u85 85) u116 116),Z504⟩,⟨(R u32 Z1523 32),Z5371,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2253 48),Z6652,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3324,(R (R Z7214 u10 10) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R Z721 u77 77),Z4654,(R Z7809 u122 122),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2403 48),Z6816,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3560,(R (R Z7335 u21 21) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3869,(R Z7491 u82 82),(R u1 Z91 1)⟩,⟨Z1191,Z5053,Z1191,Z1191⟩,⟨Z1963,(R (R Z6054 u21 21) u85 85),Z1963,Z1963⟩,⟨(R Z2783 u117 117),Z6993,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z320,Z4154,Z7595,Z320⟩,⟨Z1403,Z5225,Z1403,Z1403⟩,⟨(R u107 Z2122 107),(R (R Z6378 u82 82) u116 116),(R u107 Z2122 107),(R u107 Z2122 107)⟩,⟨Z3141,(R Z7121 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z550,Z4434,(R (R Z7691 u89 89) u116 116),Z550⟩,⟨(R u96 Z1561 96),Z5436,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2295,Z6726,Z2295,Z2295⟩,⟨Z3393,(R (R (R Z7236 u10 10) u21 21) u85 85),Z3393,Z3393⟩⟩,⟨⟨(R Z772 u77 77),Z4732,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1761 u66 66),Z5752,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2456 48),Z6840,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,Z7360,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z164,Z3886,(R (R (R Z7511 u21 21) u82 82) u85 85),Z164⟩,⟨Z1224,Z5077,Z1224,Z1224⟩,⟨Z1992,Z6142,Z1992,Z1992⟩,⟨(R u119 Z2869 119),(R (R (R Z7041 u10 10) u21 21) u85 85),(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z356,Z4216,(R Z7622 u116 116),Z356⟩,⟨(R u32 Z1430 32),Z5264,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2169,(R (R Z6464 u21 21) u85 85),Z2169,Z2169⟩,⟨Z3184,Z7150,Z3184,Z3184⟩⟩,⟨⟨Z612,Z4502,(R (R Z7721 u89 89) u116 116),Z612⟩,⟨(R u96 Z1603 96),Z5591,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R Z6751 u10 10),Z2333,Z2333⟩,⟨Z3446,(R Z7255 u10 10),Z3446,Z3446⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4903,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1837,Z5816,Z1837,Z1837⟩,⟨(R u112 Z2478 112),(R Z6890 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3665,(R (R Z7401 u77 77) u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4034,(R Z7541 u82 82),(R u1 Z212 1)⟩,⟨Z1307,Z5143,Z1307,Z1307⟩,⟨Z2021,(R (R Z6210 u10 10) u116 116),Z2021,Z2021⟩,⟨Z3006,(R (R Z7079 u77 77) u122 122),Z3006,Z3006⟩⟩,⟨⟨Z403,Z4282,(R (R (R Z7649 u21 21) u85 85) u122 122),Z403⟩,⟨Z1476,Z5303,Z1476,Z1476⟩,⟨(R u107 Z2227 107),(R Z6548 u116 116),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u119 Z3255 119),(R Z7187 u10 10),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z643 u9 9),Z4574,(R Z7760 u122 122),(R Z643 u9 9)⟩,⟨(R u96 Z1644 96),Z5635,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6793 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3495,(R Z7313 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z1005,Z4932,Z1005,Z1005⟩,⟨Z1873,Z5867,Z1873,Z1873⟩,⟨(R (R (R Z2574 u82 82) u116 116) u122 122),(R (R (R Z6934 u21 21) u77 77) u85 85),(R (R (R Z2574 u82 82) u116 116) u122 122),(R (R (R Z2574 u82 82) u116 116) u122 122)⟩,⟨Z3706,(R (R (R Z7426 u21 21) u77 77) u85 85),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3848,(R Z7460 u77 77),(R u65 Z30 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4994,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1948,(R Z5986 u89 89),Z1948,Z1948⟩,⟨Z2754,(R (R Z6975 u21 21) u85 85),Z2754,Z2754⟩⟩,⟨⟨Z289,Z4110,(R (R (R Z7575 u21 21) u85 85) u122 122),Z289⟩,⟨Z1371,Z5198,Z1371,Z1371⟩,⟨(R u112 Z2070 112),(R Z6324 u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R Z510 u66 66),Z4374,(R (R Z7672 u21 21) u85 85),(R Z510 u66 66)⟩,⟨(R u32 Z1533 32),Z5381,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2260 48),(R Z6672 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3328,(R Z7220 u10 10),Z3328,Z3328⟩⟩,⟨⟨Z736,Z4670,(R Z7822 u116 116),Z736⟩,⟨Z1723,Z5727,Z1723,Z1723⟩,⟨(R u48 Z2410 48),(R (R Z6820 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,(R (R Z7341 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R (R Z7498 u82 82) u122 122),(R u1 Z101 1)⟩,⟨(R Z1195 u85 85),Z5059,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1969,(R Z6078 u116 116),Z1969,Z1969⟩,⟨(R u119 Z2822 119),Z7000,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z328,Z4172,(R Z7602 u122 122),Z328⟩,⟨(R Z1408 u89 89),Z5240,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2136,(R (R Z6404 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z3153 u117 117),(R Z7127 u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z565,Z4454,(R (R Z7699 u89 89) u116 116),Z565⟩,⟨(R u32 Z1575 32),Z5459,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2310,(R Z6733 u77 77),Z2310,Z2310⟩,⟨Z3399,(R (R Z7240 u10 10) u89 89),Z3399,Z3399⟩⟩,⟨⟨Z777,Z4767,Z777,Z777⟩,⟨(R u51 Z1771 51),Z5771,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2462 48),(R Z6860 u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3635,(R Z7374 u122 122),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z186,Z3986,(R (R Z7520 u82 82) u89 89),Z186⟩,⟨(R u96 Z1236 96),Z5097,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2002 u55 55),Z6152,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2930 113),(R (R Z7047 u10 10) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z377,Z4234,(R (R (R Z7635 u21 21) u85 85) u89 89),Z377⟩,⟨(R u96 Z1444 96),Z5270,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2183 u122 122),(R (R (R Z6470 u21 21) u85 85) u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3208,Z7157,Z3208,Z3208⟩⟩,⟨⟨Z617,Z4518,(R Z7732 u89 89),Z617⟩,⟨(R u96 Z1607 96),Z5601,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2343 u77 77),(R Z6755 u10 10),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3452,(R Z7276 u10 10),Z3452,Z3452⟩⟩,⟨⟨Z941,Z4911,Z941,Z941⟩,⟨Z1846,Z5835,Z1846,Z1846⟩,⟨(R u112 Z2482 112),(R Z6901 u10 10),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3671,(R (R Z7406 u77 77) u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4054,(R Z7547 u82 82),(R (R Z244 u77 77) u85 85)⟩,⟨Z1314,Z5147,Z1314,Z1314⟩,⟨Z2030,(R (R Z6224 u10 10) u122 122),Z2030,Z2030⟩,⟨(R u107 Z3035 107),(R (R Z7084 u82 82) u89 89),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u65 Z441 65),Z4302,(R (R Z7653 u21 21) u85 85),(R u65 Z441 65)⟩,⟨Z1489,Z5308,Z1489,Z1489⟩,⟨(R u107 Z2231 107),Z6574,(R u107 Z2231 107),(R u107 Z2231 107)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7200 u10 10) u77 77),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z680,Z4586,Z7769,Z680⟩,⟨(R u96 Z1648 96),Z5646,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6797 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3530,(R Z7319 u82 82),Z3530,Z3530⟩⟩,⟨⟨Z1021,Z4936,Z1021,Z1021⟩,⟨(R (R Z1897 u33 33) u53 53),Z5872,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6946 u82 82),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3741,(R (R (R (R Z7431 u21 21) u77 77) u85 85) u122 122),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z7471 u77 77) u122 122),(R u1 Z36 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5013,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1954,(R Z6005 u116 116),Z1954,Z1954⟩,⟨Z2775,(R (R Z6980 u21 21) u85 85),Z2775,Z2775⟩⟩,⟨⟨(R Z296 u66 66),Z4124,(R Z7579 u89 89),(R Z296 u66 66)⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨(R u112 Z2076 112),(R Z6344 u77 77),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R (R Z7111 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z529,Z4390,(R (R (R Z7677 u21 21) u85 85) u116 116),Z529⟩,⟨(R u96 Z1547 96),Z5394,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 (R u107 Z2274 107) 112),Z6713,(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3337,(R (R (R (R Z7227 u10 10) u21 21) u85 85) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z740,Z4706,(R Z7842 u116 116),Z740⟩,⟨(R Z1734 u33 33),Z5743,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2430 112),(R (R (R Z6826 u21 21) u85 85) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3579,(R (R Z7347 u89 89) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z146,Z3878,(R (R (R Z7502 u21 21) u82 82) u85 85),Z146⟩,⟨(R u32 Z1209 32),Z5064,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,(R Z6102 u10 10),Z1973,Z1973⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7016 u116 116),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z346,Z4190,Z7610,Z346⟩,⟨Z1413,Z5248,Z1413,Z1413⟩,⟨Z2144,Z6422,Z2144,Z2144⟩,⟨Z3158,Z7135,Z3158,Z3158⟩⟩,⟨⟨Z590,Z4470,(R (R Z7706 u89 89) u116 116),Z590⟩,⟨(R u32 Z1579 32),Z5491,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R Z6737 u89 89),Z2314,Z2314⟩,⟨Z3432,(R (R (R Z7245 u10 10) u89 89) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4775,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1818,Z5785,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R (R Z6871 u116 116) u122 122),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3644,Z7378,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4002,(R (R Z7525 u82 82) u116 116),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5110,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R (R Z6178 u10 10) u82 82),Z2010,Z2010⟩,⟨Z2959,Z7061,Z2959,Z2959⟩⟩,⟨⟨Z382,Z4250,(R (R (R (R Z7640 u21 21) u85 85) u89 89) u122 122),Z382⟩,⟨(R u96 Z1451 96),Z5280,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2188 u122 122),(R (R (R Z6484 u21 21) u85 85) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3234,Z7172,Z3234,Z3234⟩⟩,⟨⟨Z628,Z4536,Z7746,Z628⟩,⟨(R u32 Z1629 32),Z5610,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2347 u77 77),Z6766,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3460,(R (R Z7284 u10 10) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4923,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1859,Z5848,Z1859,Z1859⟩,⟨(R u112 Z2487 112),(R (R Z6906 u10 10) u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3679,(R Z7413 u77 77),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z262,Z4066,(R (R Z7555 u82 82) u116 116),Z262⟩,⟨(R Z1328 u10 10),Z5167,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2039 48),(R Z6272 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3047 u115 115),(R Z7088 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z488,Z4318,(R (R Z7658 u21 21) u85 85),Z488⟩,⟨(R (R Z1515 u77 77) u89 89),Z5337,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u107 Z2235 107),Z6594,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7205 u10 10) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z695,Z4610,(R Z7779 u122 122),Z695⟩,⟨(R u96 Z1652 96),Z5652,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6807 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3536,Z7325,Z3536,Z3536⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4944,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z1918 u117 117),Z5934,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u51 Z2634 51),(R Z6952 u82 82),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3760,(R (R Z7442 u77 77) u89 89),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3863,(R (R Z7480 u77 77) u122 122),(R u1 Z42 1)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5029,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1958,Z6040,Z1958,Z1958⟩,⟨Z2779,(R (R Z6986 u89 89) u116 116),Z2779,Z2779⟩⟩,⟨⟨Z308,Z4138,Z7588,Z308⟩,⟨Z1381,Z5218,Z1381,Z1381⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R Z6366 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u43 43) u57 57)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7116 u21 21) u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u107 Z542 107),Z4414,(R (R (R Z7686 u21 21) u85 85) u122 122),(R u107 Z542 107)⟩,⟨(R u96 Z1557 96),Z5414,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2281 112),(R Z6720 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3352,(R (R (R Z7231 u10 10) u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z747,Z4720,Z747,Z747⟩,⟨Z1749,Z5748,Z1749,Z1749⟩,⟨(R u112 (R u107 Z2434 107) 112),(R Z6830 u89 89),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3614,Z7355,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z158,Z3882,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z158⟩,⟨(R u32 Z1216 32),Z5070,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,(R (R Z6122 u21 21) u85 85),Z1977,Z1977⟩,⟨(R Z2861 u55 55),Z7030,(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨(R Z351 u67 67),Z4206,Z7617,(R Z351 u67 67)⟩,⟨(R u32 Z1420 32),Z5258,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2162 u10 10),(R (R Z6454 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3166,Z7143,Z3166,Z3166⟩⟩,⟨⟨Z599,Z4484,(R (R Z7712 u89 89) u116 116),Z599⟩,⟨(R u96 Z1599 96),Z5506,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,(R Z6742 u116 116),Z2326,Z2326⟩,⟨Z3437,(R Z7250 u10 10),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4812,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1822,Z5809,Z1822,Z1822⟩,⟨(R u112 Z2474 112),(R Z6886 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3656,(R Z7387 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4014,(R Z7532 u82 82),(R u1 Z199 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5138,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2016,(R (R (R Z6188 u10 10) u21 21) u85 85),Z2016,Z2016⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7073 u77 77),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z391,Z4266,(R (R Z7644 u21 21) u85 85),Z391⟩,⟨(R u96 Z1458 96),Z5287,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u107 Z2223 107),(R (R Z6492 u21 21) u85 85),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3249,(R (R Z7177 u10 10) u89 89),Z3249,Z3249⟩⟩,⟨⟨Z638,Z4550,Z7753,Z638⟩,⟨(R u32 Z1636 32),Z5629,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6777,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R Z7307 u82 82),Z3465,Z3465⟩⟩,⟨⟨Z990,Z4927,Z990,Z990⟩,⟨(R Z1868 u116 116),Z5863,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2519 113),(R Z6916 u10 10),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3699,(R (R Z7420 u77 77) u122 122),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z275,Z4080,(R Z7566 u82 82),Z275⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5185,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2047 48),(R (R Z6296 u77 77) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3056,(R Z7096 u89 89),Z3056,Z3056⟩⟩,⟨⟨Z495,Z4334,(R (R Z7662 u21 21) u85 85),Z495⟩,⟨Z1519,Z5355,Z1519,Z1519⟩,⟨(R u107 Z2239 107),(R Z6620 u122 122),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3319,(R (R (R Z7209 u10 10) u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z716,Z4630,(R Z7785 u116 116),Z716⟩,⟨(R u96 Z1656 96),Z5704,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),Z6811,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3553,Z7331,Z3553,Z3553⟩⟩,⟨⟨Z1095,Z4958,Z1095,Z1095⟩,⟨Z1924,Z5955,Z1924,Z1924⟩,⟨Z2645,(R Z6960 u89 89),Z2645,Z2645⟩,⟨Z3764,(R (R Z7447 u77 77) u116 116),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3832,(R Z7454 u77 77),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1121,Z4981,Z1121,Z1121⟩,⟨Z1934,(R Z5974 u82 82),Z1934,Z1934⟩,⟨Z2748,(R (R Z6972 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z283,Z4094,(R (R Z7571 u21 21) u85 85),Z283⟩,⟨Z1362,Z5195,Z1362,Z1362⟩,⟨(R u112 Z2064 112),(R Z6316 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7101 u116 116),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4358,(R (R Z7668 u21 21) u85 85),(R Z506 u66 66)⟩,⟨(R u32 Z1530 32),Z5372,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2254 48),(R Z6656 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3325,(R (R (R Z7215 u10 10) u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨Z723,Z4658,(R Z7818 u116 116),Z723⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),Z6817,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3561,(R (R Z7336 u21 21) u85 85),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3871,(R Z7494 u82 82),(R u1 Z92 1)⟩,⟨(R u119 Z1192 119),Z5056,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1966,(R (R Z6055 u21 21) u85 85),Z1966,Z1966⟩,⟨(R Z2784 u117 117),(R Z6995 u116 116),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z321,Z4158,Z7596,Z321⟩,⟨Z1404,Z5230,Z1404,Z1404⟩,⟨(R u107 Z2125 107),(R (R Z6380 u82 82) u116 116),(R u107 Z2125 107),(R u107 Z2125 107)⟩,⟨Z3143,(R (R Z7122 u89 89) u116 116),Z3143,Z3143⟩⟩,⟨⟨(R u107 Z551 107),Z4438,(R Z7692 u89 89),(R u107 Z551 107)⟩,⟨Z1572,Z5440,Z1572,Z1572⟩,⟨Z2304,Z6730,Z2304,Z2304⟩,⟨Z3394,(R (R (R Z7237 u10 10) u21 21) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R Z773 u77 77),Z4751,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1762 u66 66),Z5757,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2457 48),(R Z6842 u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3619,Z7361,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z165,Z3974,(R (R Z7513 u82 82) u89 89),Z165⟩,⟨(R u96 Z1229 96),Z5078,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1998 u55 55),Z6144,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2870 119),(R Z7043 u10 10),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z359,Z4218,Z7632,Z359⟩,⟨(R u32 Z1431 32),Z5265,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2171,(R (R Z6466 u21 21) u85 85),Z2171,Z2171⟩,⟨Z3192,Z7151,Z3192,Z3192⟩⟩,⟨⟨Z613,Z4506,(R (R Z7722 u89 89) u116 116),Z613⟩,⟨(R u96 Z1604 96),Z5595,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R (R (R Z6752 u10 10) u21 21) u85 85),Z2335,Z2335⟩,⟨Z3447,(R (R Z7262 u10 10) u122 122),Z3447,Z3447⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4904,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1843,Z5820,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6896,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3666,(R (R Z7403 u77 77) u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R (R Z7543 u82 82) u122 122),(R u65 Z221 65)⟩,⟨Z1309,Z5144,Z1309,Z1309⟩,⟨(R u119 Z2022 119),(R (R Z6212 u10 10) u116 116),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3026,(R Z7081 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z404,Z4286,(R (R Z7650 u21 21) u85 85),Z404⟩,⟨Z1478,Z5304,Z1478,Z1478⟩,⟨(R u107 Z2228 107),(R Z6560 u122 122),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3260,(R (R (R Z7188 u10 10) u77 77) u82 82),Z3260,Z3260⟩⟩,⟨⟨(R Z644 u9 9),Z4576,Z7762,(R Z644 u9 9)⟩,⟨(R u96 Z1645 96),Z5636,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3496,(R (R Z7314 u82 82) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z1008,Z4933,Z1008,Z1008⟩,⟨(R (R Z1892 u33 33) u53 53),Z5869,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R (R Z6935 u77 77) u89 89),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3710,(R (R (R Z7427 u21 21) u77 77) u85 85),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3849,(R (R Z7462 u77 77) u116 116),(R u65 Z31 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5002,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2771,(R (R (R Z6976 u21 21) u85 85) u116 116),Z2771,Z2771⟩⟩,⟨⟨Z293,Z4114,(R (R Z7576 u21 21) u85 85),Z293⟩,⟨Z1372,Z5201,Z1372,Z1372⟩,⟨(R u112 Z2071 112),(R (R Z6326 u77 77) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,(R (R Z7108 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨(R Z511 u66 66),Z4378,(R (R (R Z7673 u21 21) u85 85) u116 116),(R Z511 u66 66)⟩,⟨(R u32 Z1534 32),Z5383,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2261 48),(R Z6680 u122 122),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3331,(R (R Z7221 u10 10) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z737,Z4694,(R Z7830 u122 122),Z737⟩,⟨Z1725,Z5733,Z1725,Z1725⟩,⟨(R u48 Z2411 48),(R (R Z6821 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3569,(R (R Z7342 u21 21) u85 85),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7499 u82 82),(R u1 Z102 1)⟩,⟨Z1201,Z5060,Z1201,Z1201⟩,⟨Z1970,(R Z6080 u116 116),Z1970,Z1970⟩,⟨(R u119 Z2823 119),(R Z7003 u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z334,Z4174,Z7603,Z334⟩,⟨(R Z1409 u89 89),Z5242,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2138,Z6414,Z2138,Z2138⟩,⟨(R Z3155 u117 117),Z7130,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z586 u10 10),Z4458,(R (R Z7702 u89 89) u122 122),(R Z586 u10 10)⟩,⟨(R u32 Z1576 32),Z5462,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2311,(R Z6734 u82 82),Z2311,Z2311⟩,⟨Z3424,(R (R Z7241 u10 10) u89 89),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4768,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1787 u33 33) u43 43),Z5772,(R (R Z1787 u33 33) u43 43),(R (R Z1787 u33 33) u43 43)⟩,⟨(R u48 Z2463 48),Z6862,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3637,Z7375,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z187,Z3990,(R (R Z7521 u82 82) u89 89),Z187⟩,⟨(R u96 Z1238 96),Z5100,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2004,(R Z6160 u122 122),Z2004,Z2004⟩,⟨(R u113 Z2933 113),(R (R Z7050 u10 10) u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z378,Z4238,(R (R (R Z7636 u21 21) u85 85) u89 89),Z378⟩,⟨(R u96 Z1445 96),Z5272,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u122 122),(R (R (R Z6472 u21 21) u85 85) u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3210 u122 122),(R (R Z7160 u116 116) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z621,Z4522,(R Z7735 u116 116),Z621⟩,⟨(R u96 Z1608 96),Z5603,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2344 u77 77),(R (R Z6758 u10 10) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3454,(R (R Z7278 u10 10) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z944,Z4916,Z944,Z944⟩,⟨Z1848,Z5837,Z1848,Z1848⟩,⟨(R u112 Z2483 112),(R (R Z6903 u10 10) u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3672,(R (R Z7409 u77 77) u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z4056,(R Z7550 u82 82),Z247⟩,⟨Z1316,Z5152,Z1316,Z1316⟩,⟨(R u48 Z2032 48),(R Z6238 u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u107 Z3037 107),(R Z7085 u82 82),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z447 65),Z4306,(R (R (R Z7654 u21 21) u85 85) u116 116),(R u65 Z447 65)⟩,⟨(R Z1490 u21 21),Z5309,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u107 Z2232 107),Z6576,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7202 u10 10) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z692 u10 10),Z4594,(R Z7770 u116 116),(R Z692 u10 10)⟩,⟨(R u96 Z1649 96),Z5648,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6798 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3531,(R (R Z7320 u21 21) u85 85),Z3531,Z3531⟩⟩,⟨⟨Z1023,Z4938,Z1023,Z1023⟩,⟨Z1899,Z5879,Z1899,Z1899⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R Z6947 u21 21) u82 82) u85 85),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3756,(R (R (R Z7432 u21 21) u77 77) u85 85),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3860,(R Z7473 u77 77),(R u1 Z38 1)⟩,⟨(R Z1147 u82 82),Z5018,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1955,(R Z6006 u116 116),Z1955,Z1955⟩,⟨Z2776,(R (R Z6981 u21 21) u85 85),Z2776,Z2776⟩⟩,⟨⟨(R Z298 u66 66),Z4126,(R Z7581 u89 89),(R Z298 u66 66)⟩,⟨Z1376,Z5213,Z1376,Z1376⟩,⟨Z2079,(R Z6348 u77 77),Z2079,Z2079⟩,⟨Z3121,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z533 u9 9),Z4402,(R (R (R Z7679 u21 21) u85 85) u122 122),(R Z533 u9 9)⟩,⟨(R u96 Z1548 96),Z5398,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6717 u82 82),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3339,(R (R (R Z7228 u10 10) u21 21) u85 85),Z3339,Z3339⟩⟩,⟨⟨Z741,Z4710,(R Z7847 u122 122),Z741⟩,⟨(R (R Z1735 u33 33) u50 50),Z5744,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),(R (R Z6827 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3589,(R (R Z7350 u89 89) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z152,Z3879,(R (R (R Z7503 u21 21) u82 82) u85 85),Z152⟩,⟨(R u32 Z1210 32),Z5065,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,(R Z6110 u77 77),Z1974,Z1974⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z7017,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4194,(R Z7612 u116 116),(R Z347 u67 67)⟩,⟨(R u32 Z1414 32),Z5253,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2153,(R Z6425 u116 116),Z2153,Z2153⟩,⟨Z3163,Z7138,Z3163,Z3163⟩⟩,⟨⟨(R Z591 u10 10),Z4474,(R Z7707 u89 89),(R Z591 u10 10)⟩,⟨(R u32 Z1580 32),Z5492,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,Z6738,Z2315,Z2315⟩,⟨Z3433,(R (R Z7246 u10 10) u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4779,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1819,Z5786,Z1819,Z1819⟩,⟨(R u48 Z2471 48),(R Z6872 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3651,Z7381,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4006,(R Z7526 u82 82),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2013 119),(R (R Z6180 u10 10) u82 82),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2962,(R Z7069 u77 77),Z2962,Z2962⟩⟩,⟨⟨Z383,Z4254,(R (R (R Z7641 u21 21) u85 85) u89 89),Z383⟩,⟨(R u96 Z1452 96),Z5281,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u107 Z2217 107),(R (R Z6486 u21 21) u85 85),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3235 u55 55),(R (R Z7174 u10 10) u82 82),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z632,Z4538,Z7747,Z632⟩,⟨(R u32 Z1631 32),Z5614,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2348,(R (R Z6767 u21 21) u85 85),Z2348,Z2348⟩,⟨Z3462,(R (R Z7293 u77 77) u82 82),Z3462,Z3462⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4924,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R Z1865 u116 116),Z5849,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2508 113),(R (R Z6911 u10 10) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3680,(R Z7414 u77 77),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z263,Z4070,(R (R Z7556 u82 82) u116 116),Z263⟩,⟨(R Z1330 u10 10),Z5173,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2041 48),(R Z6282 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3052,(R (R Z7089 u82 82) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z489,Z4322,(R (R Z7659 u21 21) u85 85),Z489⟩,⟨(R (R Z1516 u77 77) u85 85),Z5342,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u107 Z2236 107),Z6602,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7206 u10 10) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z697 u10 10),Z4614,Z7780,(R Z697 u10 10)⟩,⟨(R u96 Z1653 96),Z5658,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),Z6808,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3540,(R Z7326 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4945,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R Z1920 u117 117),(R Z5942 u122 122),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 Z2636 51),(R (R Z6953 u82 82) u116 116),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3761,(R (R Z7443 u77 77) u89 89),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3864,(R (R Z7487 u77 77) u122 122),(R u1 Z45 1)⟩,⟨Z1180,Z5031,Z1180,Z1180⟩,⟨Z1959,(R Z6042 u77 77),Z1959,Z1959⟩,⟨Z2780,(R Z6987 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z309,Z4142,Z7589,Z309⟩,⟨Z1385,Z5219,Z1385,Z1385⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6370 u82 82),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3132,(R (R Z7117 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z544,Z4422,(R (R Z7687 u21 21) u85 85),Z544⟩,⟨(R u96 Z1558 96),Z5416,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2285 112),Z6721,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3384,(R (R (R (R Z7232 u10 10) u21 21) u85 85) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z748,Z4722,Z748,Z748⟩,⟨Z1750,Z5749,Z1750,Z1750⟩,⟨(R u112 Z2435 112),(R (R Z6833 u89 89) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3615,(R Z7356 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z159,Z3883,(R (R (R Z7507 u21 21) u82 82) u85 85),Z159⟩,⟨(R u32 Z1218 32),Z5071,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1978,(R (R Z6124 u21 21) u85 85),Z1978,Z1978⟩,⟨(R Z2864 u55 55),(R Z7035 u122 122),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R Z352 u67 67),Z4210,(R Z7618 u116 116),(R Z352 u67 67)⟩,⟨(R u32 Z1424 32),Z5259,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2164,(R (R Z6458 u21 21) u85 85),Z2164,Z2164⟩,⟨Z3180,Z7145,Z3180,Z3180⟩⟩,⟨⟨Z600,Z4486,(R Z7716 u89 89),Z600⟩,⟨(R u96 Z1600 96),Z5508,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,(R Z6745 u122 122),Z2327,Z2327⟩,⟨Z3439,(R (R Z7251 u10 10) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4854,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,Z5810,Z1828,Z1828⟩,⟨(R u112 Z2475 112),(R Z6887 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3658,(R Z7396 u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4018,(R (R Z7533 u82 82) u116 116),(R u1 Z201 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2017 119),(R (R Z6192 u10 10) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7074 u77 77),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z392,Z4270,(R (R Z7645 u21 21) u85 85),Z392⟩,⟨Z1463,Z5290,Z1463,Z1463⟩,⟨(R u107 Z2224 107),(R Z6500 u89 89),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u119 Z3251 119),(R Z7178 u10 10),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z639 u9 9),Z4560,(R (R Z7756 u116 116) u122 122),(R Z639 u9 9)⟩,⟨(R u32 Z1640 32),Z5630,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z6781 u21 21) u77 77) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3467,Z3467⟩⟩,⟨⟨Z992,Z4928,Z992,Z992⟩,⟨(R Z1869 u116 116),Z5864,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2520 113),(R (R Z6920 u21 21) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3701,(R (R (R (R Z7423 u21 21) u77 77) u85 85) u89 89),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z276,Z4082,(R (R (R Z7567 u21 21) u85 85) u89 89),Z276⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5186,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2048 48),(R (R (R Z6302 u21 21) u77 77) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3075,Z7097,Z3075,Z3075⟩⟩,⟨⟨Z497,Z4338,(R (R (R Z7664 u21 21) u85 85) u122 122),Z497⟩,⟨(R u32 Z1520 32),Z5363,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u107 Z2240 107),Z6628,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3320,(R (R Z7210 u10 10) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u77 77),Z4634,Z7796,(R Z718 u77 77)⟩,⟨(R u96 Z1657 96),Z5705,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6812 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3555,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3555,Z3555⟩⟩,⟨⟨Z1108,Z4968,Z1108,Z1108⟩,⟨Z1929,Z5956,Z1929,Z1929⟩,⟨Z2646,Z6963,Z2646,Z2646⟩,⟨Z3823,(R Z7448 u77 77),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R (R Z7455 u77 77) u116 116),(R u65 Z28 65)⟩,⟨Z1137,Z4983,Z1137,Z1137⟩,⟨Z1937,Z5977,Z1937,Z1937⟩,⟨Z2749,(R (R Z6973 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z287,Z4102,(R (R (R Z7572 u21 21) u85 85) u116 116),Z287⟩,⟨Z1363,Z5196,Z1363,Z1363⟩,⟨(R u112 Z2065 112),(R Z6320 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7104 u122 122),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨(R Z507 u66 66),Z4362,(R (R (R Z7670 u21 21) u85 85) u122 122),(R Z507 u66 66)⟩,⟨(R u32 Z1531 32),Z5375,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2255 48),(R (R Z6664 u116 116) u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3326,(R (R Z7216 u10 10) u89 89),Z3326,Z3326⟩⟩,⟨⟨Z724,Z4662,(R (R Z7820 u116 116) u122 122),Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3563,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3872,(R (R Z7495 u82 82) u116 116),(R u1 Z99 1)⟩,⟨(R u119 Z1193 119),Z5057,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1967,(R (R Z6056 u21 21) u85 85),Z1967,Z1967⟩,⟨(R Z2785 u117 117),Z6996,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z322,Z4162,Z7598,Z322⟩,⟨Z1406,Z5233,Z1406,Z1406⟩,⟨Z2128,(R Z6394 u82 82),Z2128,Z2128⟩,⟨Z3144,(R (R Z7125 u89 89) u122 122),Z3144,Z3144⟩⟩,⟨⟨(R u107 Z557 107),Z4442,(R Z7695 u89 89),(R u107 Z557 107)⟩,⟨(R u32 Z1573 32),Z5441,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z6731 u10 10),Z2305,Z2305⟩,⟨Z3395,(R (R Z7238 u10 10) u89 89),Z3395,Z3395⟩⟩,⟨⟨(R Z774 u77 77),Z4757,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1763 u66 66),Z5759,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2458 48),(R Z6850 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3620,(R Z7364 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z184,Z3978,(R (R Z7515 u82 82) u89 89),Z184⟩,⟨(R u96 Z1232 96),Z5083,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1999,(R Z6146 u116 116),Z1999,Z1999⟩,⟨(R u119 Z2876 119),(R Z7044 u10 10),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z360,Z4222,(R (R (R Z7633 u21 21) u85 85) u89 89),Z360⟩,⟨(R u32 Z1432 32),Z5266,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2177,(R (R Z6467 u21 21) u85 85),Z2177,Z2177⟩,⟨Z3193,(R Z7152 u116 116),Z3193,Z3193⟩⟩,⟨⟨Z614,Z4510,(R (R Z7730 u89 89) u122 122),Z614⟩,⟨(R u96 Z1605 96),Z5596,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R (R Z6753 u10 10) u89 89),Z2338,Z2338⟩,⟨Z3449,(R (R Z7269 u10 10) u122 122),Z3449,Z3449⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4905,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1844,Z5821,Z1844,Z1844⟩,⟨(R u112 Z2480 112),(R Z6898 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3668,(R (R Z7404 u77 77) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R Z7545 u82 82),(R u65 Z227 65)⟩,⟨Z1311,Z5145,Z1311,Z1311⟩,⟨(R u119 Z2023 119),(R (R Z6222 u10 10) u122 122),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u107 Z3031 107),(R Z7082 u82 82),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z405,Z4294,(R (R Z7651 u21 21) u85 85),Z405⟩,⟨Z1482,Z5305,Z1482,Z1482⟩,⟨(R u107 Z2229 107),Z6566,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3264,(R (R (R (R Z7190 u10 10) u21 21) u77 77) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4578,(R Z7766 u122 122),Z671⟩,⟨(R u96 Z1646 96),Z5644,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3515,(R (R Z7317 u82 82) u122 122),Z3515,Z3515⟩⟩,⟨⟨Z1013,Z4934,Z1013,Z1013⟩,⟨(R (R Z1894 u33 33) u53 53),Z5870,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6936 u77 77),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3715,(R (R (R (R Z7428 u21 21) u77 77) u85 85) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7465 u77 77) u122 122),(R u65 Z32 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5004,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1951,Z5996,Z1951,Z1951⟩,⟨Z2772,(R (R Z6977 u21 21) u85 85),Z2772,Z2772⟩⟩,⟨⟨(R Z294 u66 66),Z4118,(R (R Z7577 u21 21) u85 85),(R Z294 u66 66)⟩,⟨Z1373,Z5203,Z1373,Z1373⟩,⟨(R u112 Z2073 112),(R (R Z6328 u77 77) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R (R Z7109 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z512,Z4382,(R (R (R (R Z7675 u21 21) u85 85) u116 116) u122 122),Z512⟩,⟨(R u32 Z1535 32),Z5385,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 (R u107 Z2269 107) 112),Z6686,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3333,(R (R Z7224 u10 10) u122 122),Z3333,Z3333⟩⟩,⟨⟨Z738,Z4698,(R (R Z7834 u116 116) u122 122),Z738⟩,⟨Z1727,Z5735,Z1727,Z1727⟩,⟨(R u112 (R u107 Z2428 107) 112),(R (R Z6822 u21 21) u85 85),(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3572,(R Z7345 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R Z7500 u82 82),(R u1 Z103 1)⟩,⟨(R u32 Z1203 32),Z5061,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1971,Z6084,Z1971,Z1971⟩,⟨(R u119 Z2833 119),Z7009,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z335,Z4178,Z7605,Z335⟩,⟨(R Z1410 u89 89),Z5244,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2139,Z6416,Z2139,Z2139⟩,⟨(R Z3156 u117 117),(R Z7131 u116 116),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z587 u10 10),Z4462,(R Z7703 u89 89),(R Z587 u10 10)⟩,⟨(R u32 Z1577 32),Z5464,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,Z6735,Z2312,Z2312⟩,⟨Z3427,(R (R (R Z7242 u10 10) u89 89) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4769,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u107 Z1796 107),Z5781,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u48 Z2465 48),(R Z6863 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3639,Z7376,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3994,(R Z7523 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5101,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2006 119),Z6164,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2936 113),(R Z7051 u10 10),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z379,Z4242,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z379⟩,⟨(R u96 Z1446 96),Z5274,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2186 u122 122),(R (R Z6476 u21 21) u85 85),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3211,(R Z7161 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z622,Z4526,Z7741,Z622⟩,⟨(R u32 Z1627 32),Z5605,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2345 u77 77),(R (R Z6761 u10 10) u122 122),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3455,(R (R (R Z7280 u10 10) u116 116) u122 122),Z3455,Z3455⟩⟩,⟨⟨(R u51 Z956 51),Z4921,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1851,Z5844,Z1851,Z1851⟩,⟨(R u112 Z2484 112),(R Z6904 u10 10),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3675,(R (R Z7410 u77 77) u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z255,Z4058,(R Z7551 u82 82),Z255⟩,⟨Z1322,Z5160,Z1322,Z1322⟩,⟨(R u48 Z2035 48),(R (R Z6246 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u107 Z3041 107),(R Z7086 u82 82),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4310,(R (R Z7655 u21 21) u85 85),(R (R Z455 u77 77) u89 89)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5312,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2233 107),(R Z6578 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7203 u10 10) u21 21) u82 82) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z693 u10 10),Z4602,Z7775,(R Z693 u10 10)⟩,⟨(R u96 Z1650 96),Z5649,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R (R Z6800 u82 82) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3533,(R Z7321 u89 89),Z3533,Z3533⟩⟩,⟨⟨(R Z1036 u82 82),Z4939,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1901,Z5883,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6950 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3758,(R (R (R Z7433 u21 21) u77 77) u85 85),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7474 u77 77) u116 116),(R u1 Z39 1)⟩,⟨Z1148,Z5020,Z1148,Z1148⟩,⟨Z1956,(R Z6008 u116 116),Z1956,Z1956⟩,⟨Z2777,(R Z6983 u89 89),Z2777,Z2777⟩⟩,⟨⟨(R Z299 u66 66),Z4130,(R (R Z7582 u89 89) u116 116),(R Z299 u66 66)⟩,⟨Z1379,Z5215,Z1379,Z1379⟩,⟨Z2083,(R (R (R Z6354 u21 21) u82 82) u85 85),Z2083,Z2083⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7113 u21 21) u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z534 u9 9) u43 43),Z4406,(R (R Z7681 u21 21) u85 85),(R (R Z534 u9 9) u43 43)⟩,⟨(R u96 Z1549 96),Z5410,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2279 112),Z6718,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3341,(R (R (R Z7229 u10 10) u21 21) u85 85),Z3341,Z3341⟩⟩,⟨⟨Z742,Z4714,Z742,Z742⟩,⟨(R (R Z1736 u33 33) u50 50),Z5745,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R Z6828 u21 21) u85 85),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3591,(R Z7351 u89 89),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z153,Z3880,(R (R (R Z7504 u21 21) u82 82) u85 85),Z153⟩,⟨(R u32 Z1212 32),Z5068,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1975,(R Z6112 u77 77),Z1975,Z1975⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7019 u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4198,(R Z7615 u122 122),(R Z348 u67 67)⟩,⟨(R u32 Z1418 32),Z5254,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2158 u10 10),(R (R (R Z6450 u21 21) u85 85) u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3164,(R Z7139 u116 116),Z3164,Z3164⟩⟩,⟨⟨Z593,Z4478,(R Z7710 u89 89),Z593⟩,⟨(R u32 Z1581 32),Z5501,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,⟨Z3434,(R Z7248 u10 10),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4782,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1820,Z5788,Z1820,Z1820⟩,⟨(R u112 Z2472 112),(R Z6873 u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3653,(R (R Z7385 u116 116) u122 122),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z194,Z4010,(R Z7529 u82 82),Z194⟩,⟨(R u96 Z1247 96),Z5127,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,(R Z6182 u10 10),Z2014,Z2014⟩,⟨Z2965,(R (R (R Z7070 u21 21) u77 77) u85 85),Z2965,Z2965⟩⟩,⟨⟨Z386,Z4258,(R (R (R Z7642 u21 21) u85 85) u89 89),Z386⟩,⟨(R u96 Z1456 96),Z5282,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u107 Z2218 107),(R (R Z6488 u21 21) u85 85),(R u107 Z2218 107),(R u107 Z2218 107)⟩,⟨(R Z3236 u55 55),(R Z7175 u10 10),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z633,Z4542,(R Z7748 u116 116),Z633⟩,⟨(R u32 Z1632 32),Z5624,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),(R Z6768 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3463,(R (R (R Z7295 u21 21) u77 77) u85 85),Z3463,Z3463⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4925,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1866,Z5850,Z1866,Z1866⟩,⟨(R u113 Z2509 113),(R (R Z6914 u10 10) u122 122),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3684,(R Z7416 u77 77),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z265,Z4074,(R (R Z7564 u82 82) u122 122),Z265⟩,⟨(R Z1333 u10 10),Z5183,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2044 48),(R Z6284 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3054,(R Z7093 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z491,Z4326,(R (R Z7660 u21 21) u85 85),Z491⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5344,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u107 Z2237 107),(R Z6606 u116 116),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7207 u10 10) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z714,Z4618,Z7781,Z714⟩,⟨(R u96 Z1654 96),Z5690,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),Z6809,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3542,(R Z7329 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R Z1040 u116 116),Z4951,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1922 u117 117),Z5951,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 Z2637 51),(R Z6954 u82 82),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3762,(R Z7445 u77 77),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3866,(R (R (R Z7489 u21 21) u82 82) u85 85),(R u1 Z89 1)⟩,⟨(R u119 Z1181 119),Z5033,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1960,(R Z6046 u82 82),Z1960,Z1960⟩,⟨(R Z2781 u117 117),(R (R Z6989 u89 89) u122 122),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z310,Z4146,Z7590,Z310⟩,⟨Z1394,Z5220,Z1394,Z1394⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R Z6374 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57),(R (R (R (R Z2109 u9 9) u33 33) u43 43) u57 57)⟩,⟨Z3134,(R Z7119 u89 89),Z3134,Z3134⟩⟩,⟨⟨(R u107 Z545 107),Z4426,(R Z7688 u89 89),(R u107 Z545 107)⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2286 112),Z6722,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3385,(R (R (R Z7233 u10 10) u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z749,Z4726,Z749,Z749⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨(R u112 Z2436 112),(R Z6837 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3616,Z7357,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z160,Z3884,(R (R (R (R Z7509 u21 21) u82 82) u85 85) u122 122),Z160⟩,⟨(R u32 Z1219 32),Z5072,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1988,(R Z6126 u89 89),Z1988,Z1988⟩,⟨(R Z2865 u55 55),(R (R Z7039 u10 10) u82 82),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z353,Z4212,(R (R Z7620 u116 116) u122 122),Z353⟩,⟨(R u32 Z1425 32),Z5260,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2166,(R (R Z6460 u21 21) u85 85),Z2166,Z2166⟩,⟨Z3181,(R Z7146 u116 116),Z3181,Z3181⟩⟩,⟨⟨Z605,Z4494,(R Z7717 u89 89),Z605⟩,⟨(R u96 Z1601 96),Z5537,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,Z6746,Z2329,Z2329⟩,⟨Z3443,(R Z7252 u10 10),Z3443,Z3443⟩⟩,⟨⟨Z894,Z4875,Z894,Z894⟩,⟨Z1832,Z5813,Z1832,Z1832⟩,⟨(R u112 Z2476 112),Z6888,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3660,(R (R Z7398 u77 77) u82 82),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4022,(R Z7539 u82 82),(R u1 Z205 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5140,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2019 119),(R Z6198 u10 10),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2999,(R Z7075 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z398,Z4274,(R (R (R Z7646 u21 21) u85 85) u116 116),Z398⟩,⟨Z1466,Z5293,Z1466,Z1466⟩,⟨(R u107 Z2225 107),(R (R Z6512 u89 89) u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u119 Z3252 119),(R (R Z7185 u10 10) u122 122),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z640 u9 9),Z4562,(R Z7757 u116 116),(R Z640 u9 9)⟩,⟨(R u32 Z1642 32),Z5633,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R (R Z6782 u77 77) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3488,(R (R Z7309 u82 82) u89 89),Z3488,Z3488⟩⟩,⟨⟨Z993,Z4929,Z993,Z993⟩,⟨(R Z1870 u116 116),Z5865,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),Z6927,(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3703,(R (R (R Z7424 u21 21) u77 77) u85 85),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z277,Z4086,(R (R Z7568 u21 21) u85 85),Z277⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5189,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨(R u48 Z2050 48),(R (R (R Z6304 u21 21) u77 77) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3077,Z7098,Z3077,Z3077⟩⟩,⟨⟨Z498,Z4342,(R (R Z7665 u21 21) u85 85),Z498⟩,⟨(R u32 Z1521 32),Z5365,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u107 Z2241 107),(R Z6630 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3321,(R (R (R Z7212 u10 10) u82 82) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R Z719 u77 77),Z4642,Z7798,(R Z719 u77 77)⟩,⟨(R u96 Z1658 96),Z5706,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2399,Z6813,Z2399,Z2399⟩,⟨Z3557,(R (R Z7333 u21 21) u85 85),Z3557,Z3557⟩⟩,⟨⟨Z1114,Z4969,Z1114,Z1114⟩,⟨Z1930,Z5958,Z1930,Z1930⟩,⟨Z2647,Z6964,Z2647,Z2647⟩,⟨Z3829,(R Z7451 u77 77),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33389 ok33389)
