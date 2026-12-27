import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s42358 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 3440961) (lf 7453367392674450538516) (lf 1335435)) (node (lf 3892740147) (lf 981897979403911246) (lf 9224444009022999085138) (lf 3892740147)) (node (lf 13893198023) (lf 9372026945722454507560) (lf 13893198023) (lf 13893198023)) (node (lf 136904835899593) (lf 909811792090505242) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1712273) (lf 878285499884830736) (lf 8560181047596826542106) (lf 1712273)) (node (lf 4094124059) (lf 9297933711458680799248) (lf 4094124059) (lf 4094124059)) (node (lf 134704738771141) (lf 9298077843139431333934) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 945847192018108454) (lf 16846332147) (lf 16846332147))) (node (node (lf 103914386186389) (lf 1144003926019784732) (lf 1126010965704917028) (lf 103914386186389)) (node (lf 516129) (lf 6863008536317934354460) (lf 516129) (lf 516129)) (node (lf 51133398212635) (lf 9371909862027747311674) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955257345633878072) (lf 1108000967859552338) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 128105521160359) (lf 963865988708352046) (lf 1126008766681628722) (lf 128105521160359)) (node (lf 128106595147973) (lf 9297978755151535980574) (lf 128106595147973) (lf 128106595147973)) (node (lf 6375989279) (lf 9298276025712291807322) (lf 6375989279) (lf 6375989279)) (node (lf 140204578889967) (lf 1107962482066341900) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13624254603) (lf 3391829) (lf 9076743921558627172372) (lf 13624254603)) (node (lf 103366442524820) (lf 1080981569252753494) (lf 103366442524820) (lf 103366442524820)) (node (lf 5436416017) (lf 9297969755648862617644) (lf 5436416017) (lf 5436416017)) (node (lf 8389533773) (lf 1157562553523453978) (lf 8389533773) (lf 8389533773))) (node (node (lf 116558702772373) (lf 981874338628845584) (lf 8781695098869074690074) (lf 116558702772373)) (node (lf 1126004373065261210) (lf 6346391613663047041048) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65427317907539) (lf 9150422829054728552500) (lf 65427317907539) (lf 65427317907539)) (node (lf 139104664576213) (lf 111059332055090) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613844549658) (lf 954852741804097566) (lf 891803990382493734) (lf 10551960982613844549658)) (node (lf 2105533) (lf 9298077833243826683932) (lf 2105533) (lf 2105533)) (node (lf 138003542139083) (lf 8855392028460266979400) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243499579) (lf 1157562559697469558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 499757) (lf 1080962877555081268) (lf 1108016358136594482) (lf 499757)) (node (lf 49483258363979) (lf 8855364983772758523934) (lf 49483258363979) (lf 49483258363979)) (node (lf 778273) (lf 725164211797442572) (lf 778273) (lf 778273)) (node (lf 1056881) (lf 7748542315054057996300) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 1098962979258662938) (lf 112711552868493)) (node (lf 11437512784544570728486) (lf 1144052856904466556) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5772050515) (lf 9371846803936382615596) (lf 5772050515) (lf 5772050515)) (node (lf 69276682272814) (lf 141300532297764) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 1261056277933719577) (lf 837759151089598488) (lf 1098969576328445988) (lf 1261056277933719577)) (node (lf 12685107357) (lf 6641539521041959993372) (lf 12685107357) (lf 12685107357)) (node (lf 14430134471) (lf 8855337975369133785142) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 1157552660737228868) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319071) (lf 900812295390167080) (lf 7453376409769309945894) (lf 1319071)) (node (lf 5637734469) (lf 6862945487022662680606) (lf 5637734469) (lf 5637734469)) (node (lf 9224371956382669815962) (lf 8855419052257054507084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9298289549712696230074) (lf 7453178237092054122508) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11142328850567662002214) (lf 1144014371850010678) (lf 9076743947946906239044) (lf 11142328850567662002214)) (node (lf 51132458688581) (lf 7895981175048344272936) (lf 51132458688581) (lf 51132458688581)) (node (lf 1777873) (lf 1157559254048997388) (lf 1777873) (lf 1777873)) (node (lf 3375385) (lf 7748326146669990330388) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13892968607) (lf 3539321) (lf 945840589646479386) (lf 13892968607)) (node (lf 8120639541) (lf 6862900443329807499280) (lf 8120639541) (lf 8120639541)) (node (lf 46734814781461) (lf 8855419034664868462636) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211049) (lf 141303619682340) (lf 7584211049) (lf 7584211049))) (node (node (lf 102815008792731) (lf 774708756574732316) (lf 1071964470836232228) (lf 102815008792731)) (node (lf 8523341879) (lf 8043537106642709839900) (lf 8523341879) (lf 8523341879)) (node (lf 8120901657) (lf 7600977394952135344186) (lf 8120901657) (lf 8120901657)) (node (lf 140204310192311) (lf 1126008769299300422) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059377319) (lf 927836092177694764) (lf 9003083055948826001446) (lf 100617059377319)) (node (lf 47284235075655) (lf 7527055295275178770462) (lf 47284235075655) (lf 47284235075655)) (node (lf 14832804045) (lf 9372062995410194464846) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 747674507313201164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3288670225) (lf 963880282359513160) (lf 9076870049835984470086) (lf 3288670225)) (node (lf 990906280989769868) (lf 9371846801737359360040) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1089999767986520226) (lf 1044916484390002708) (lf 1089999767986520226) (lf 1089999767986520226)) (node (lf 3522847) (lf 7231871355800711905300) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 17583095846) (lf 3547567) (lf 7748524305053594992660) (lf 17583095846)) (node (lf 33538661834773) (lf 1135020366734786638) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966972615) (lf 6862972516317008347180) (lf 14966972615) (lf 14966972615)) (node (lf 136905372803241) (lf 945844442769276954) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1220629) (lf 756694357259911184) (lf 9224263834251578359834) (lf 1220629)) (node (lf 8254906427) (lf 7600896307069098344464) (lf 8254906427) (lf 8254906427)) (node (lf 121510330671253) (lf 9371900848231422787630) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 1071947981584711718) (lf 16846315731) (lf 16846315731))) (node (node (lf 121508719730843) (lf 783715955963707422) (lf 1108000964973576228) (lf 121508719730843)) (node (lf 466977) (lf 7822257242551085383708) (lf 466977) (lf 466977)) (node (lf 52232909905947) (lf 9371927876426256826426) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775456441) (lf 1157559260223012968) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1044936280432255142) (lf 1116988376039227438) (lf 1098989367538040882) (lf 1044936280432255142)) (node (lf 14564270279) (lf 7822257243650597011486) (lf 14564270279) (lf 14564270279)) (node (lf 14967070927) (lf 9372081028500401651824) (lf 14967070927) (lf 14967070927)) (node (lf 140204310388959) (lf 7748515293456293724172) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1155085) (lf 3424599) (lf 9003083046053221351444) (lf 1155085)) (node (lf 134153036538004) (lf 1080983768276009050) (lf 134153036538004) (lf 134153036538004)) (node (lf 16174948559) (lf 7896026213243641315372) (lf 16174948559) (lf 16174948559)) (node (lf 8322416716) (lf 141298384551972) (lf 8322416716) (lf 8322416716))) (node (node (lf 12282224793) (lf 1144003925214478352) (lf 9076870025646728658970) (lf 12282224793)) (node (lf 4094124085) (lf 8043492068447412797464) (lf 4094124085) (lf 4094124085)) (node (lf 12617996333166656897094) (lf 9371864822732938641460) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 139104933028053) (lf 127550328553505) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14966579355) (lf 981891931754414110) (lf 1071947978161668134) (lf 14966579355)) (node (lf 1450145) (lf 8043735265026314502172) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 8855419050058031251528) (lf 138003676356819) (lf 138003676356819)) (node (lf 69277487677498) (lf 666609714020384780) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 103365905588364) (lf 837769597188259894) (lf 1126035154961088562) (lf 103365905588364)) (node (lf 120410416455883) (lf 8043744273325080887326) (lf 120410416455883) (lf 120410416455883)) (node (lf 729121) (lf 141296639705100) (lf 729121) (lf 729121)) (node (lf 2105585) (lf 9224281840953506480140) (lf 2105585) (lf 2105585)))) (node (node (node (lf 918828891648401546) (lf 3408241) (lf 7231871359099246788634) (lf 918828891648401546)) (node (lf 12819292327) (lf 6420151563962208682000) (lf 12819292327) (lf 12819292327)) (node (lf 133605361361107) (lf 9150503889449974857772) (lf 133605361361107) (lf 133605361361107)) (node (lf 140203907735759) (lf 115459526115364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1777817) (lf 927831143637172248) (lf 108856349179940) (lf 1777817)) (node (lf 16980091061) (lf 7526983236581629083676) (lf 16980091061) (lf 16980091061)) (node (lf 16577650887) (lf 9150512902146787754038) (lf 16577650887) (lf 16577650887)) (node (lf 69827109511223) (lf 1157560357318737988) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368227) (lf 963862690173468712) (lf 9002902911963730853926) (lf 1368227)) (node (lf 125908377215173) (lf 7379472335485979164702) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369947) (lf 9372026965513663807564) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084797) (lf 9224065668171392303116) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 131404458746023) (lf 927843788759089210) (lf 9003083072441500418116) (lf 131404458746023)) (node (lf 5167996941) (lf 9371729708147047514152) (lf 5167996941) (lf 5167996941)) (node (lf 1712289) (lf 81366276644884) (lf 1712289) (lf 1712289)) (node (lf 3490073) (lf 9224065672569438814228) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113261375897744) (lf 3441021) (lf 1107970178647736346) (lf 113261375897744)) (node (lf 12416639157) (lf 7895918111459421437968) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 9298239971626505338924) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584161841) (lf 141304022384676) (lf 7584161841) (lf 7584161841))) (node (node (lf 120409073901723) (lf 837759151358033948) (lf 909835981346619428) (lf 120409073901723)) (node (lf 12819325111) (lf 7822194192156302082076) (lf 12819325111) (lf 12819325111)) (node (lf 14564384921) (lf 9150503897146556252218) (lf 14564384921) (lf 14564384921)) (node (lf 1144050661371592886) (lf 945866981079924810) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100067236438178) (lf 1080958479508570156) (lf 909834881834975282) (lf 100067236438178)) (node (lf 117661167575234) (lf 8855220868584682405918) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832738461) (lf 9298239993616737894484) (lf 14832738461) (lf 14832738461)) (node (lf 69827243729007) (lf 7748380185467472363532) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11879702697) (lf 1135017068199903304) (lf 8781596046065551425610) (lf 11879702697)) (node (lf 61028331806795) (lf 9298077839840896450600) (lf 61028331806795) (lf 61028331806795)) (node (lf 134155989721284) (lf 1107974028952256532) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457327) (lf 8781397857995132813332) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 13490266265) (lf 3490121) (lf 9076689878363098628116) (lf 13490266265)) (node (lf 64324987412501) (lf 981901277938794580) (lf 64324987412501) (lf 64324987412501)) (node (lf 1712209) (lf 9297942734051098345516) (lf 1712209) (lf 1712209)) (node (lf 1117024664621449384) (lf 1157552657918656538) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 46732801187861) (lf 819744752043212816) (lf 9002920919765170602010) (lf 46732801187861)) (node (lf 67623924949019) (lf 9371864802941729341456) (lf 67623924949019) (lf 67623924949019)) (node (lf 8117540287063797563540) (lf 9298239972726016966702) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867061) (lf 1157562554328760358) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6936696433977169445004) (lf 837759151492251678) (lf 1108013059601661988) (lf 6936696433977169445004)) (node (lf 1564861) (lf 9150422815860589019164) (lf 1564861) (lf 1564861)) (node (lf 50033349713947) (lf 9372062984415078187066) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 1157562558757945448) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 475180) (lf 837768497676632116) (lf 1071972167417741362) (lf 475180)) (node (lf 128107668906181) (lf 9150422816960100646942) (lf 128107668906181) (lf 128107668906181)) (node (lf 17114587351) (lf 141300398063649) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 9076680866765797359628) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 747682203089272858) (lf 42334217805837)) (node (lf 65424767508531) (lf 1144034163059310682) (lf 65424767508531) (lf 65424767508531)) (node (lf 14027432081) (lf 7822257251347178405932) (lf 14027432081) (lf 14027432081)) (node (lf 1957999) (lf 17247387684) (lf 1957999) (lf 1957999))) (node (node (lf 12215107736) (lf 878288798956634136) (lf 9224480007033692536858) (lf 12215107736)) (node (lf 4094074925) (lf 8043618169236979400728) (lf 4094074925) (lf 4094074925)) (node (lf 119311441748167) (lf 8855419039062914973748) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664461525) (lf 141303753916466) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1564831) (lf 1134996726899245086) (lf 7305793449980110340134) (lf 1564831)) (node (lf 1614019) (lf 8855419025868775440412) (lf 1614019) (lf 1614019)) (node (lf 120410684874907) (lf 9372081006510169096264) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067032763) (lf 8781316788803793485836) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 12617883788) (lf 954870335600754742) (lf 8781541999571487998020) (lf 12617883788)) (node (lf 129206375243915) (lf 9371927861033094037534) (lf 129206375243915) (lf 129206375243915)) (node (lf 1827033) (lf 88520081686540) (lf 1827033) (lf 1827033)) (node (lf 3514795) (lf 9076870017950147264524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11745239179) (lf 3506545) (lf 8560036932408750424090) (lf 11745239179)) (node (lf 1107989974287311014) (lf 6346382602065745772560) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1089990970819895490) (lf 7896134299634698403884) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 140203773485231) (lf 127552006717476) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14564139161) (lf 981891931351760920) (lf 130849266090020) (lf 14564139161)) (node (lf 9298010295745849426076) (lf 8043492070646436053020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973401673) (lf 9298276005921082507318) (lf 5973401673) (lf 5973401673)) (node (lf 69277286588470) (lf 1157536168196784198) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 3489988645) (lf 1134999476013858856) (lf 8781559997477323096102) (lf 3489988645)) (node (lf 1026932878649893058) (lf 7895981169550786134046) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6241820701) (lf 8855392031758801862734) (lf 6241820701) (lf 6241820701)) (node (lf 8389566525) (lf 891789696731217932) (lf 8389566525) (lf 8389566525))) (node (node (lf 1450033) (lf 981891933633462330) (lf 7748542346939895201862) (lf 1450033)) (node (lf 114912724082829) (lf 9150404808059149271080) (lf 114912724082829) (lf 114912724082829)) (node (lf 1876163) (lf 88520618557460) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 891794094777729044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1225023081257508876) (lf 3359103) (lf 7748515301152875118618) (lf 1225023081257508876)) (node (lf 12416622761) (lf 9297870661063897497616) (lf 12416622761) (lf 12416622761)) (node (lf 134704738771155) (lf 9371756733043346669614) (lf 134704738771155) (lf 134704738771155)) (node (lf 132507191877809) (lf 882796797234806822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983818403978) (lf 927831143905607708) (lf 1098987168514752548) (lf 981886983818403978)) (node (lf 12819292335) (lf 6715398554930970476572) (lf 12819292335) (lf 12819292335)) (node (lf 16711885001) (lf 8043708259921224646714) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 1157555959674814538) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57727649128485) (lf 810743601377476654) (lf 1107993268392067122) (lf 57727649128485)) (node (lf 57729259987013) (lf 7822230222052832739358) (lf 57729259987013) (lf 57729259987013)) (node (lf 6376087639) (lf 8855419057754612645974) (lf 6376087639) (lf 6376087639)) (node (lf 69827243663423) (lf 9076545758776975998988) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11879686289) (lf 963882481382768716) (lf 9076843030437243453514) (lf 11879686289)) (node (lf 12322848423588720623686) (lf 9150512894450206359592) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 62129453998121) (lf 141297579229210) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 909808493555761172) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13423149208) (lf 3440975) (lf 9076707892761608142868) (lf 13423149208)) (node (lf 93091568025198314593337364) (lf 1135023665269669972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465169) (lf 7600869300864496861228) (lf 5436465169) (lf 5436465169)) (node (lf 16846282987) (lf 1157559254988521498) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108525703317) (lf 927831143100301328) (lf 8781596019677272358938) (lf 117108525703317)) (node (lf 138001528610971) (lf 5829873772398985314328) (lf 138001528610971) (lf 138001528610971)) (node (lf 9003002018649834291348) (lf 9371765743541136310324) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68177774944308) (lf 108860308766770) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 8117414157133615890572) (lf 918823944785068062) (lf 1108019656671526948) (lf 8117414157133615890572)) (node (lf 2105535) (lf 7600977378459460927516) (lf 2105535) (lf 2105535)) (node (lf 104576584825608357357895706) (lf 9298077857433082495048) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 1157562559160598638) (lf 2056315) (lf 2056315))) (node (node (lf 401453) (lf 954862087988478004) (lf 1099005860212703282) (lf 401453)) (node (lf 15638143177) (lf 8043699237328807100446) (lf 15638143177) (lf 15638143177)) (node (lf 17114587295) (lf 141303216980001) (lf 17114587295) (lf 17114587295)) (node (lf 2105473) (lf 8560181039900245147660) (lf 2105473) (lf 2105473)))) (node (node (node (lf 112710479093899) (lf 3375457) (lf 909811792090529818) (lf 112710479093899)) (node (lf 65424633258023) (lf 1144046259834699888) (lf 65424633258023) (lf 65424633258023)) (node (lf 8855378520966094717072) (lf 9371783753541599313964) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69826438094895) (lf 141300398063652) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14362787998) (lf 783715955561054232) (lf 909818389160312868) (lf 14362787998)) (node (lf 8389107757) (lf 9372080980121890029592) (lf 8389107757) (lf 8389107757)) (node (lf 16577667287) (lf 9372080995515052818484) (lf 16577667287) (lf 16577667287)) (node (lf 9298276040563618513108) (lf 891820489163980868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270367) (lf 783718705078321192) (lf 8781532975879558823974) (lf 270367)) (node (lf 1613893) (lf 9298239962830412316700) (lf 1613893) (lf 1613893)) (node (lf 8191345281055680184474) (lf 9298113888429124780108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372081034555501134042) (lf 6125012663782550487052) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7449485359) (lf 981891933365026870) (lf 8560199085085080240196) (lf 7449485359)) (node (lf 8634058124478159274122) (lf 9372080983420424912926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1810649) (lf 1157533965281181708) (lf 1810649) (lf 1810649)) (node (lf 3440913) (lf 693635709831168020) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13892968593) (lf 3424633) (lf 9224119719063502241818) (lf 13892968593)) (node (lf 3825655833) (lf 9371648630159615164432) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610195) (lf 9371873825534146887724) (lf 64327403610195) (lf 64327403610195)) (node (lf 1080995317913600174) (lf 141303216980004) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 50031738724379) (lf 1144003925751349272) (lf 891820483057057828) (lf 50031738724379)) (node (lf 4228341791) (lf 9371657643955939688476) (lf 4228341791) (lf 4228341791)) (node (lf 8120901717) (lf 8043681238323460374586) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672215) (lf 1071965573770756166) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3154452519) (lf 819749701120606252) (lf 8781596026274342125606) (lf 3154452519)) (node (lf 47834058006599) (lf 9297933719155262193694) (lf 47834058006599) (lf 47834058006599)) (node (lf 14832853205) (lf 8855419053356566134862) (lf 14832853205) (lf 14832853205)) (node (lf 139105067049149) (lf 1071933684510392332) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7583703087) (lf 1144016570873266234) (lf 9224317901636362715206) (lf 7583703087)) (node (lf 114912724033677) (lf 9297996775047603634216) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925283) (lf 1157533965818052628) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1098959680723779604) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1187981) (lf 3473791) (lf 9076680874462378754074) (lf 1187981)) (node (lf 16711622825) (lf 6862963493724590800912) (lf 16711622825) (lf 16711622825)) (node (lf 121510330785941) (lf 8043618181331607306286) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011731607728) (lf 1157533967026012198) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 85837127663781805736280084) (lf 981891931620196380) (lf 1044946171204288548) (lf 85837127663781805736280084)) (node (lf 17114325167) (lf 6862999529118679597084) (lf 17114325167) (lf 17114325167)) (node (lf 1794139) (lf 8855392020763685584954) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 1157552661676752978) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10920940896786848227364) (lf 918829992434565166) (lf 1044943972181000242) (lf 10920940896786848227364)) (node (lf 12101532535098593321030) (lf 9297969747952281223198) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 6376054863) (lf 9298239994716249522262) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711704186634747966) (lf 909804095509250060) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 16174686353) (lf 1135019267223158860) (lf 9224471026222716846154) (lf 16174686353)) (node (lf 131405666967751) (lf 8855419032465845207080) (lf 131405666967751) (lf 131405666967751)) (node (lf 61579698176040) (lf 882794047985975322) (lf 61579698176040) (lf 61579698176040)) (node (lf 3391803) (lf 1098959680723894292) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1597579) (lf 3473729) (lf 9002893894868871446548) (lf 1597579)) (node (lf 3892756531) (lf 1080977171206242382) (lf 9224480037820018114642) (lf 3892756531)) (node (lf 14966972619) (lf 9298275998224501112872) (lf 14966972619) (lf 14966972619)) (node (lf 136904835899561) (lf 909815645750247450) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14027202705) (lf 734172510832263184) (lf 8781541976481743814682) (lf 14027202705)) (node (lf 67624059232283) (lf 9371720687753653223440) (lf 67624059232283) (lf 67624059232283)) (node (lf 119311307415701) (lf 9371864819434403758126) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 1157540564095877158) (lf 16443662547) (lf 16443662547))) (node (node (lf 121506572230805) (lf 756694358199435294) (lf 1044950569250865188) (lf 121506572230805)) (node (lf 1056831) (lf 7379535384781250838556) (lf 1056831) (lf 1056831)) (node (lf 67626206978075) (lf 8855419042361449857082) (lf 67626206978075) (lf 67626206978075)) (node (lf 136905775554793) (lf 1157560358258262098) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15637749927) (lf 981880387217866798) (lf 945866977925742642) (lf 15637749927)) (node (lf 13490512069) (lf 7379535385880762466334) (lf 13490512069) (lf 13490512069)) (node (lf 8523603999) (lf 9372063002007264231514) (lf 8523603999) (lf 8523603999)) (node (lf 140204578889951) (lf 1125976880844259340) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1269899) (lf 3424597) (lf 9224317874148572020756) (lf 1269899)) (node (lf 134153036562613) (lf 1117010366271782998) (lf 134153036562613) (lf 134153036562613)) (node (lf 7583965201) (lf 9371756731943835041836) (lf 7583965201) (lf 7583965201)) (node (lf 8389533741) (lf 91262015537185) (lf 8389533741) (lf 8389533741))) (node (node (lf 954862087519273109) (lf 1080953530431176720) (lf 9003056027753991962650) (lf 954862087519273109)) (node (lf 137451571470490) (lf 6420178589958019465240) (lf 137451571470490) (lf 137451571470490)) (node (lf 65426781003847) (lf 9371783757939645825076) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576181) (lf 141300800766002) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613844549658) (lf 954870333990141982) (lf 909818389160411174) (lf 10551960982613844549658)) (node (lf 1515697) (lf 9371864809538799108124) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 9298113886230101524552) (lf 121510733373595) (lf 121510733373595)) (node (lf 69277555056730) (lf 5682263784414951669772) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 368653) (lf 1116991674574110772) (lf 1126030756914511922) (lf 368653)) (node (lf 5235114059) (lf 9150512888952648220702) (lf 5235114059) (lf 5235114059)) (node (lf 761945) (lf 1157509776025010188) (lf 761945) (lf 761945)) (node (lf 2105599) (lf 8781559983183671934988) (lf 2105599) (lf 2105599)))) (node (node (node (lf 112711552966797) (lf 3514795) (lf 1107970178647621658) (lf 112711552966797)) (node (lf 12416639143) (lf 5756068777307456864272) (lf 12416639143) (lf 12416639143)) (node (lf 6040485971) (lf 7600977387255553949740) (lf 6040485971) (lf 6040485971)) (node (lf 140203907735787) (lf 111061479538724) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573028833030774804) (lf 878304192119652376) (lf 1107976775717404708) (lf 10330573028833030774804)) (node (lf 16980091067) (lf 6715326497336932417564) (lf 16980091067) (lf 16980091067)) (node (lf 16577650899) (lf 9150485880549023481910) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040562678857908) (lf 1157555959272161348) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319069) (lf 918826693899681832) (lf 7748524314949199642662) (lf 1319069)) (node (lf 5637767237) (lf 8043537107742221467678) (lf 5637767237) (lf 5637767237)) (node (lf 1810525) (lf 9298140910026889052236) (lf 1810525) (lf 1810525)) (node (lf 9372076526007534436538) (lf 7748326142271943819276) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 11879702695) (lf 1144021519950659638) (lf 9224317900536851087428) (lf 11879702695)) (node (lf 5167996997) (lf 8043555127638289121320) (lf 5167996997) (lf 5167996997)) (node (lf 2105561) (lf 1157560353560641548) (lf 2105561) (lf 2105561)) (node (lf 3408153) (lf 8559982885914686996500) (lf 3408153) (lf 3408153)))) (node (node (node (lf 95668115996810) (lf 3375485) (lf 1044919782925025306) (lf 95668115996810)) (node (lf 3825541145) (lf 7526983229984559317008) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158293) (lf 9298140892434703007788) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584211025) (lf 135250735710244) (lf 7584211025) (lf 7584211025))) (node (node (lf 120407194837147) (lf 783715955829489692) (lf 1098986069003108388) (lf 120407194837147)) (node (lf 4228243487) (lf 6641602571436743295004) (lf 4228243487) (lf 4228243487)) (node (lf 14564384981) (lf 7822338323837052616762) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371822294) (lf 1157562556476244038) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 819750800968704162) (lf 954857689941966892) (lf 9076870032243798425638) (lf 819750800968704162)) (node (lf 118211393167559) (lf 7600842271570151194654) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353237) (lf 9372081009808703979598) (lf 16980353237) (lf 16980353237)) (node (lf 1153060609606779068) (lf 7231871351402665394188) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7583703081) (lf 981894680869027912) (lf 9076897071433748742214) (lf 7583703081)) (node (lf 990906280989720716) (lf 7600977385056530694184) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16443580645) (lf 1157552657516003348) (lf 16443580645) (lf 16443580645)) (node (lf 3424553) (lf 7305658332095684329492) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 11342651537) (lf 3375433) (lf 8560181044298291658772) (lf 11342651537)) (node (lf 64325524299827) (lf 1144027565989544014) (lf 64325524299827) (lf 64325524299827)) (node (lf 16040714439) (lf 7527055302971760164908) (lf 16040714439) (lf 16040714439)) (node (lf 132506789159081) (lf 945840592800858138) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 29139004497941) (lf 774708755769425936) (lf 7748542322750639390746) (lf 29139004497941)) (node (lf 67624193450011) (lf 8043618164838932889616) (lf 67624193450011) (lf 67624193450011)) (node (lf 134705007206549) (lf 9150548926545760272430) (lf 134705007206549) (lf 134705007206549)) (node (lf 1126035163149394130) (lf 1098969579348983846) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 121506572181645) (lf 878297595452440606) (lf 1126015363751493668) (lf 121506572181645)) (node (lf 1056825) (lf 7896044218846057807900) (lf 1056825) (lf 1056825)) (node (lf 52232909840411) (lf 9150666026733141884986) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905775325369) (lf 1108013059601661985) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3959808045) (lf 1135002774548742190) (lf 1107996566926999602) (lf 3959808045)) (node (lf 15638012103) (lf 7896044219945569435678) (lf 15638012103) (lf 15638012103)) (node (lf 17114587355) (lf 9372081032898448162936) (lf 17114587355) (lf 17114587355)) (node (lf 140204310388927) (lf 8560172032700990390284) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 24740957921293) (lf 3473751) (lf 9076870022348193775636) (lf 24740957921293)) (node (lf 1098981675520925844) (lf 1117012565295038554) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448465) (lf 9371765739143089799212) (lf 14027448465) (lf 14027448465)) (node (lf 8322416684) (lf 3355738145) (lf 8322416684) (lf 8322416684))) (node (node (lf 14429708441) (lf 734172511369134104) (lf 9224443978236673507354) (lf 14429708441)) (node (lf 4094124077) (lf 8855148807692109463576) (lf 4094124077) (lf 4094124077)) (node (lf 12618104422856315822162) (lf 8043708256622689763380) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 139104933028021) (lf 141302814277682) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12819095707) (lf 1080953531370700830) (lf 1098969576328544294) (lf 12819095707)) (node (lf 2105521) (lf 9298113862040845713436) (lf 2105521) (lf 2105521)) (node (lf 138003676356811) (lf 9298239987019668127816) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204713140459) (lf 7231790286609372577804) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12617908397) (lf 918834390481076278) (lf 7453376426261984362564) (lf 12617908397)) (node (lf 129206509478091) (lf 8855419026968287068190) (lf 129206509478091) (lf 129206509478091)) (node (lf 663585) (lf 747674506507853836) (lf 663585) (lf 663585)) (node (lf 3416479) (lf 8781596011980690964492) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828892453707914) (lf 3441009) (lf 7305658335394219212826) (lf 918828892453707914)) (node (lf 135802505322663) (lf 6862873421732043227152) (lf 135802505322663) (lf 135802505322663)) (node (lf 133605361377491) (lf 9298077842039919706156) (lf 133605361377491) (lf 133605361377491)) (node (lf 140203907735727) (lf 115457378631716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14564139161) (lf 954852741401444376) (lf 111055640870948) (lf 14564139161)) (node (lf 12684992669) (lf 7600770212876601507868) (lf 12684992669) (lf 12684992669)) (node (lf 9076798002144061571270) (lf 9150666024534118629430) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440148023) (lf 1157562556342026308) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 981877088682983464) (lf 9076689888258703278118) (lf 29140078370853)) (node (lf 125908377247941) (lf 7527046288075924013086) (lf 125908377247941) (lf 125908377247941)) (node (lf 6241869853) (lf 9298276018015710412876) (lf 6241869853) (lf 6241869853)) (node (lf 8389615709) (lf 747674506507878412) (lf 8389615709) (lf 8389615709))) (node (node (lf 16040452263) (lf 954865386523361338) (lf 9224444001326417690692) (lf 16040452263)) (node (lf 5436448837) (lf 9371756729744811786280) (lf 5436448837) (lf 5436448837)) (node (lf 9445732885817342951584) (lf 88520618442772) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522841) (lf 747678904554389524) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113261375897738) (lf 3473789) (lf 1125984577425653786) (lf 113261375897738)) (node (lf 12416639145) (lf 8043492064049366286352) (lf 12416639145) (lf 12416639145)) (node (lf 102762974726248130400632852) (lf 9372026947921477763116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111225898279995991730552880) (lf 91262820859937) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 837756402579759242) (lf 878304192388087836) (lf 945864778902454308) (lf 837756402579759242)) (node (lf 12819325103) (lf 8043555121041219354652) (lf 12819325103) (lf 12819325103)) (node (lf 14564368585) (lf 9298077849736501100602) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280234678) (lf 1157540566511796298) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1384489) (lf 1116987276527599660) (lf 945863679390810162) (lf 1384489)) (node (lf 117661570228418) (lf 6862999530218191224862) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980353181) (lf 9372026969911710318676) (lf 16980353181) (lf 16980353181)) (node (lf 69827243728991) (lf 8560036924712169029644) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 11879702673) (lf 1144024267454660680) (lf 9002956974950468698186) (lf 11879702673)) (node (lf 52232104534087) (lf 9371864816135868874792) (lf 52232104534087) (lf 52232104534087)) (node (lf 1908841) (lf 84664811528218) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 9002758786880050085908) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 11275534480) (lf 3539273) (lf 9224263830953043476500) (lf 11275534480)) (node (lf 31339638464533) (lf 981901280086278228) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465229) (lf 9371729710346070769708) (lf 5436465229) (lf 5436465229)) (node (lf 1080992018976014504) (lf 1071945232335880218) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46182978224149) (lf 837759150552727568) (lf 9076707896060143026202) (lf 46182978224149)) (node (lf 8254873627) (lf 8043708236831480463376) (lf 8254873627) (lf 8254873627)) (node (lf 9003002018649834406036) (lf 9372026949020989390894) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 107762944606258) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8117288054694580748428) (lf 878304192522305566) (lf 1099009158747635748) (lf 8117288054694580748428)) (node (lf 1564857) (lf 9297996768450533867548) (lf 1564857) (lf 1564857)) (node (lf 67626072694811) (lf 9372080998813587701818) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812229816) (lf 1157559260625666158) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 475182) (lf 900818892459933748) (lf 1098993765584617522) (lf 475182)) (node (lf 14564270277) (lf 9297996769550045495326) (lf 14564270277) (lf 14564270277)) (node (lf 14967038111) (lf 141300800765985) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099733975230) (lf 9224254819355742208012) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 24191134990349) (lf 3391835) (lf 84665751076890) (lf 24191134990349)) (node (lf 65424767508519) (lf 1117024659922944112) (lf 65424767508519) (lf 65424767508519)) (node (lf 16174948553) (lf 7896044227642150830124) (lf 16174948553) (lf 16174948553)) (node (lf 69826572574799) (lf 107756703219745) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14362591384) (lf 756694357796782104) (lf 91262820859940) (lf 14362591384)) (node (lf 4094074909) (lf 8855419023669752184856) (lf 4094074909) (lf 4094074909)) (node (lf 135804250415315) (lf 9371927873127721943092) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 137449758998578) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1826975) (lf 1135014319085289502) (lf 7453367402570055188518) (lf 1826975)) (node (lf 1630403) (lf 9150566931048665137180) (lf 1630403) (lf 1630403)) (node (lf 138003407855771) (lf 8855365009061525962828) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578791643) (lf 9002677717688710758412) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 103365905588364) (lf 963870386754863158) (lf 9002902928456405270596) (lf 103365905588364)) (node (lf 8043708269824413548682) (lf 9150666011339979096094) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1827025) (lf 882782497342234636) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 9076897039547911536652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13892722827) (lf 3539313) (lf 8781397861293667696666) (lf 13892722827)) (node (lf 1515577) (lf 6641530507245635469328) (lf 1515577) (lf 1515577)) (node (lf 1089990970954113218) (lf 8043708252224643252268) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140203773255855) (lf 141302814277668) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1269787) (lf 1080953530968047640) (lf 134148203626532) (lf 1269787)) (node (lf 1564735) (lf 8855148809891132719132) (lf 1564735) (lf 1564735)) (node (lf 8120901719) (lf 9372062982216054931510) (lf 8120901719) (lf 8120901719)) (node (lf 65978684325942) (lf 945864784204152902) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 3490021413) (lf 1144006675268616232) (lf 9002920926362240368678) (lf 3490021413)) (node (lf 1026937276696404162) (lf 8043555122140730982430) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8389369933) (lf 9371900865823608832078) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 909804095509135372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3288719405) (lf 1080966176089964602) (lf 9002920943954426413126) (lf 3288719405)) (node (lf 121509793849541) (lf 7527109343968265453608) (lf 121509793849541) (lf 121509793849541)) (node (lf 1876131) (lf 891794094777704468) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 909808493555646484) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10035389090458612408332) (lf 3383707) (lf 8560172040397571784730) (lf 10035389090458612408332)) (node (lf 12416622745) (lf 9371657637358869921808) (lf 12416622745) (lf 12416622745)) (node (lf 119311307530389) (lf 7896026214343152943150) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506789224625) (lf 1157532867514368038) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 981886983952621706) (lf 954852741669879836) (lf 1107994367903711268) (lf 981886983952621706)) (node (lf 12819292319) (lf 6862972507520915324956) (lf 12819292319) (lf 12819292319)) (node (lf 14564270233) (lf 8855364999165921312826) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295513) (lf 1157559258209747018) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 57728185999397) (lf 819750800632234030) (lf 1126007667169984562) (lf 57728185999397)) (node (lf 57729796874311) (lf 8043591150937750011934) (lf 57729796874311) (lf 57729796874311)) (node (lf 6376087631) (lf 9298140915524447191126) (lf 6376087631) (lf 6376087631)) (node (lf 69826975227999) (lf 9224119711366920847372) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 16174686381) (lf 981896879892283468) (lf 9076870052035007725642) (lf 16174686381)) (node (lf 12322920488879407095882) (lf 9371873823335123632168) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 66527500509225) (lf 747686059164614682) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 945837291111596052) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 109962438312080) (lf 3457359) (lf 9224281845351552991252) (lf 109962438312080)) (node (lf 93091568025198314593222676) (lf 1144030864524427348) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 8043591158634331406380) (lf 5436448841) (lf 5436448841)) (node (lf 16040943819) (lf 1107974029354909722) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136316053) (lf 954852740864573456) (lf 9002956948562189631514) (lf 117110136316053)) (node (lf 104466222637210) (lf 6346382606463792283672) (lf 104466222637210) (lf 104466222637210)) (node (lf 1761367) (lf 7527109350565335220276) (lf 1761367) (lf 1761367)) (node (lf 65978550091828) (lf 141300532297778) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 1302559) (lf 918841536971112478) (lf 1126034055449444388) (lf 1302559)) (node (lf 1548473) (lf 7822338307344378200092) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 8855365006862502707272) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827377979483) (lf 1157560360539963508) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 4094009381) (lf 954870335466537012) (lf 1108013059601662002) (lf 4094009381)) (node (lf 8560262142083443769540) (lf 8855355976573503766558) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 778333) (lf 141303753916449) (lf 778333) (lf 778333)) (node (lf 1056895) (lf 8781541968785162420236) (lf 1056895) (lf 1056895)))) (node (node (node (lf 112711552835723) (lf 3408225) (lf 945840589646364698) (lf 112711552835723)) (node (lf 65425170161703) (lf 1135043456478969976) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 7527172396562072010796) (lf 1728595) (lf 1728595)) (node (lf 69276749652046) (lf 108856349065249) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 1253401) (lf 878297595049787416) (lf 945847186716147748) (lf 1253401)) (node (lf 8389107741) (lf 6198817663272125448220) (lf 8389107741) (lf 8389107741)) (node (lf 122609976631495) (lf 8043618185729653817398) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040563618513076) (lf 909834887673495620) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270365) (lf 810740302842593320) (lf 9002893904764476096550) (lf 270365)) (node (lf 46734412161093) (lf 9372062967922403770396) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675162) (lf 9371900864724097204300) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9372081034555501134010) (lf 693631311784656908) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 4228243495) (lf 1080963977066709046) (lf 9002920942854914785348) (lf 4228243495)) (node (lf 1679437) (lf 6862963506918730334248) (lf 1679437) (lf 1679437)) (node (lf 1810641) (lf 1157536164304470028) (lf 1810641) (lf 1810641)) (node (lf 3457297) (lf 7231817312605183361044) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11745353867) (lf 3449251) (lf 882790193923768346) (lf 11745353867)) (node (lf 8120639543) (lf 6346391609265000529936) (lf 8120639543) (lf 8120639543)) (node (lf 48933972369429) (lf 9371900847131911159852) (lf 48933972369429) (lf 48933972369429)) (node (lf 1144046262788145326) (lf 134148203511841) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 50031738740763) (lf 734173611149213724) (lf 909834881834975268) (lf 50031738740763)) (node (lf 8523341883) (lf 6346436651858344083484) (lf 8523341883) (lf 8523341883)) (node (lf 5973385241) (lf 8855337977568157040698) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672183) (lf 1157555959406379078) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3691323431) (lf 837764099630121004) (lf 9002956955159259398182) (lf 3691323431)) (node (lf 5302198343) (lf 9371720695450234617886) (lf 5302198343) (lf 5302198343)) (node (lf 14832853197) (lf 9150666037728258162766) (lf 14832853197) (lf 14832853197)) (node (lf 139104664395965) (lf 1098955282677268492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288703017) (lf 918844286085726280) (lf 8781695123058330501190) (lf 3288703017)) (node (lf 121509793800333) (lf 9371783751342576058408) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990851) (lf 909815645347594260) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 1107966880112738324) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11879456909) (lf 3506559) (lf 9224254827052323602458) (lf 11879456909)) (node (lf 16711622809) (lf 7527046280379342618640) (lf 16711622809) (lf 16711622809)) (node (lf 134704470319301) (lf 9297996778346138517550) (lf 134704470319301) (lf 134704470319301)) (node (lf 9445818464106941382832) (lf 909818394999078950) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 1071967769371164708) (lf 85837127663781805736280076)) (node (lf 17114325151) (lf 7527082315773431414812) (lf 17114325151) (lf 17114325151)) (node (lf 51133398278219) (lf 8043744288718243676218) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 1157555960211685458) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 11879653543) (lf 927837191689322542) (lf 1071965570347876402) (lf 11879653543)) (node (lf 12101532535098593321028) (lf 6863008537417445982238) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 8523604055) (lf 9372081014206750490710) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634616894) (lf 945832893065084940) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32439284441139) (lf 1144026466477916236) (lf 9224480033421971603530) (lf 32439284441139)) (node (lf 14027448519) (lf 9298140890235679752232) (lf 14027448519) (lf 14027448519)) (node (lf 65977744687144) (lf 1157532866709061658) (lf 65977744687144) (lf 65977744687144)) (node (lf 3522875) (lf 1107966880112853012) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 13020446858) (lf 3506497) (lf 9224254823753788719124) (lf 13020446858)) (node (lf 1482805) (lf 1080977173353726030) (lf 9003083092232709718120) (lf 1482805)) (node (lf 16040714443) (lf 9372062974519473537064) (lf 16040714443) (lf 16040714443)) (node (lf 128108474212521) (lf 1157536165243994138) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11879456909) (lf 734173610343907344) (lf 9002902905366661087258) (lf 11879456909)) (node (lf 4228341811) (lf 8043591143241168617488) (lf 4228341811) (lf 4228341811)) (node (lf 134704738771093) (lf 9150512897748741242926) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846348531) (lf 1157552658723962918) (lf 16846348531) (lf 16846348531))) (node (node (lf 103914386186381) (lf 774708756708950046) (lf 1071972167417741348) (lf 103914386186381)) (node (lf 499745) (lf 7527109337371195686940) (lf 499745) (lf 499745)) (node (lf 52232909905995) (lf 9150566947541339553850) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775554777) (lf 1157562557281550418) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 15637815465) (lf 981891932828155950) (lf 1044946171204288562) (lf 15637815465)) (node (lf 14027399367) (lf 7527109338470707314718) (lf 14027399367) (lf 14027399367)) (node (lf 4649007398023202455582) (lf 9372081016405773746266) (lf 4649007398023202455582) (lf 4649007398023202455582)) (node (lf 140204578824415) (lf 7305793435686459179020) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1663115) (lf 3359063) (lf 8781695095570539806740) (lf 1663115)) (node (lf 1098981675520925844) (lf 1135024764781297750) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14027448525) (lf 6863008545114027376684) (lf 14027448525) (lf 14027448525)) (node (lf 7583932461) (lf 91270269943844) (lf 7583932461) (lf 7583932461))) (node (node (lf 116560313385109) (lf 1116982327450206224) (lf 9076843004048964386842) (lf 116560313385109)) (node (lf 137451705688218) (lf 6862900447727854010392) (lf 137451705688218) (lf 137451705688218)) (node (lf 65427317907527) (lf 7600977391653600460852) (lf 65427317907527) (lf 65427317907527)) (node (lf 134706483601589) (lf 115459526115378) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1288081174635479071) (lf 963859941058854942) (lf 945847186716246054) (lf 1288081174635479071)) (node (lf 1515681) (lf 8043708243428550230044) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 8855401035659521736776) (lf 138003542139035) (lf 138003542139035)) (node (lf 69277555056698) (lf 666609713080860684) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 4094009381) (lf 1135006073083625524) (lf 1108019656671526962) (lf 4094009381)) (node (lf 6040420427) (lf 9298086841542593069086) (lf 6040420427) (lf 6040420427)) (node (lf 761889) (lf 76968230133772) (lf 761889) (lf 761889)) (node (lf 2105597) (lf 9002920912068589207564) (lf 2105597) (lf 2105597)))) (node (node (node (lf 774704907479523466) (lf 3539297) (lf 1125984577425539098) (lf 774704907479523466)) (node (lf 135802102669479) (lf 5829855753602429288464) (lf 135802102669479) (lf 135802102669479)) (node (lf 6040502355) (lf 8043699245025388494892) (lf 6040502355) (lf 6040502355)) (node (lf 132507192090831) (lf 141300800765988) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253525) (lf 900809545872900120) (lf 1125991174495322148) (lf 1253525)) (node (lf 12685058221) (lf 6862900449926877265948) (lf 12685058221) (lf 12685058221)) (node (lf 14967038151) (lf 9371864823832450269238) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 1157559257807093828) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 927833893154439208) (lf 8560181054193896308774) (lf 1319065)) (node (lf 117111747322053) (lf 6641602572536254922782) (lf 117111747322053) (lf 117111747322053)) (node (lf 6241869909) (lf 9150666036628746534988) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 8559982881516640485388) (lf 2072701) (lf 2072701))) (node (node (lf 16040468655) (lf 900822190994817082) (lf 8781695121958818873412) (lf 16040468655)) (node (lf 42336231399437) (lf 9297933724652820332584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 1157562552583929868) (lf 1777825) (lf 1777825)) (node (lf 3424537) (lf 9002704743684521541652) (lf 3424537) (lf 3424537)))) (node (node (node (lf 113260302041226) (lf 3391869) (lf 1071941381091901466) (lf 113260302041226)) (node (lf 8120639529) (lf 7600770206279531741200) (lf 8120639529) (lf 8120639529)) (node (lf 64327672045637) (lf 9371927868729675431980) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584210993) (lf 141303753916452) (lf 7584210993) (lf 7584210993))) (node (node (lf 120407060603019) (lf 810737553593761820) (lf 1107993268392067108) (lf 120407060603019)) (node (lf 8523341871) (lf 6862963500321660567580) (lf 8523341871) (lf 8523341871)) (node (lf 14564384969) (lf 8043699252721969889338) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371822262) (lf 945866977925742625) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 95668787273890) (lf 963864889196724268) (lf 9224443984833743274022) (lf 95668787273890)) (node (lf 963883583378350274) (lf 7822203200455068467230) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832803997) (lf 9371927890719907987540) (lf 14832803997) (lf 14832803997)) (node (lf 1153060609204125884) (lf 7305658327697637818380) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7583703057) (lf 1080973872671359048) (lf 9224480031222948347974) (lf 7583703057)) (node (lf 1695823) (lf 8043699242826365239336) (lf 1695823) (lf 1695823)) (node (lf 15638241477) (lf 1071945231933227028) (lf 15638241477) (lf 15638241477)) (node (lf 3522857) (lf 7453232284685629177876) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13490135185) (lf 3424585) (lf 8781541973183208931348) (lf 13490135185)) (node (lf 29140480991253) (lf 963886879429279828) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845519) (lf 7600842279266732589100) (lf 16040845519) (lf 16040845519)) (node (lf 136904835670185) (lf 1157540563290570778) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190542357) (lf 783715955024183312) (lf 8560199061995336056858) (lf 46731190542357)) (node (lf 3959840795) (lf 9371783738148436525072) (lf 3959840795) (lf 3959840795)) (node (lf 134704470204565) (lf 9371909855430677545006) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1157560355305472038) (lf 2007157) (lf 2007157))) (node (node (lf 121508719730837) (lf 810737553727979550) (lf 1071984262045827108) (lf 121508719730837)) (node (lf 401441) (lf 8043618171436002656284) (lf 401441) (lf 401441)) (node (lf 67626341195803) (lf 9298239979323086733370) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905641107641) (lf 1157560359734657128) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3892690988) (lf 1144009973803499566) (lf 1126010965704917042) (lf 3892690988)) (node (lf 128107132035269) (lf 8043618172535514284062) (lf 128107132035269) (lf 128107132035269)) (node (lf 14967070879) (lf 88520619204628) (lf 14967070879) (lf 14967070879)) (node (lf 140204310257855) (lf 8781532961585907662860) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 42333143965709) (lf 3490135) (lf 9224443974938138624020) (lf 42333143965709)) (node (lf 1499191) (lf 1117012567442522202) (lf 1499191) (lf 1499191)) (node (lf 14027432137) (lf 7527109346167288709164) (lf 14027432137) (lf 14027432137)) (node (lf 7516815404) (lf 10804936740) (lf 7516815404) (lf 7516815404))) (node (node (lf 14429905049) (lf 878287699444989976) (lf 9076897047244492931098) (lf 14429905049)) (node (lf 4094124061) (lf 9150296712871999160344) (lf 4094124061) (lf 4094124061)) (node (lf 12618104419557713788998) (lf 9371873829932193398836) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641205973) (lf 141303216980018) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14966579355) (lf 1080971123556745246) (lf 1107976775717503014) (lf 14966579355)) (node (lf 2105505) (lf 8043744272225569259548) (lf 2105505) (lf 2105505)) (node (lf 138003676356763) (lf 9372026963314640552008) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204713140443) (lf 7305577262904345001996) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 11812577420) (lf 927841589735833654) (lf 7748524331441874059332) (lf 11812577420)) (node (lf 129207314784459) (lf 9150566932148176764958) (lf 129207314784459) (lf 129207314784459)) (node (lf 106390194915959185433296928) (lf 747686058225090572) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 9224317869750525509644) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918828892453732493) (lf 3457393) (lf 7453232287984164061210) (lf 918828892453732493)) (node (lf 16577454263) (lf 5829873768000938803216) (lf 16577454263) (lf 16577454263)) (node (lf 981902380739748034) (lf 9371864818334892130348) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507191861423) (lf 141301337702436) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12416393365) (lf 963859940656201752) (lf 115454224252964) (lf 12416393365)) (node (lf 16980091053) (lf 7822131141761518780444) (lf 16980091053) (lf 16980091053)) (node (lf 1777753) (lf 9298239977124063477814) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 909835981346619425) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 28590255439909) (lf 1080956280485314600) (lf 9224263840848648126502) (lf 28590255439909)) (node (lf 8412670172896167502018) (lf 7600833264370896437278) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6241820749) (lf 9372081008709192351820) (lf 6241820749) (lf 6241820749)) (node (lf 8389615677) (lf 76969169682444) (lf 8389615677) (lf 8389615677))) (node (node (lf 16040583343) (lf 963872585778118714) (lf 9224471022924181962820) (lf 16040583343)) (node (lf 6241755205) (lf 7379517376979811090472) (lf 6241755205) (lf 6241755205)) (node (lf 1925349) (lf 747686058761961492) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 81367216193556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1187857) (lf 3506557) (lf 7305793443383040573466) (lf 1187857)) (node (lf 12416639129) (lf 8855148803294062952464) (lf 12416639129) (lf 12416639129)) (node (lf 102762974726248130400518164) (lf 9372062976718496792620) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074449) (lf 141298384650278) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 981871590655615114) (lf 900809546141335580) (lf 1044943972181000228) (lf 981871590655615114)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 16711885013) (lf 9371864826031473524794) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1044946175029739594) (lf 2039929) (lf 2039929))) (node (node (lf 31338833174565) (lf 1135001675037114412) (lf 1071964470836232242) (lf 31338833174565)) (node (lf 1646665) (lf 7527082316872943042590) (lf 1646665) (lf 1646665)) (node (lf 9298154428528259072156) (lf 9298276022413756923988) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 69827243728959) (lf 8781397853597086302220) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 16174686383) (lf 927853684363739212) (lf 9076743951245441122378) (lf 16174686383)) (node (lf 61028197556295) (lf 8043708250025619996712) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642313) (lf 88521021095962) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 882786895388885012) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 13423018128) (lf 3359055) (lf 7748542319452104507412) (lf 13423018128)) (node (lf 64324987297813) (lf 1080980469741125716) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436465225) (lf 6862999537914772619308) (lf 5436465225) (lf 5436465225)) (node (lf 1117020815994978472) (lf 1157555956453589018) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46182978256917) (lf 900809545336029200) (lf 9224281848650087874586) (lf 46182978256917)) (node (lf 94905178124558541550665754) (lf 9298239956233342550032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9002984002601856041108) (lf 9298276001523035996206) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 141300398063666) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414157133615939732) (lf 900809546275553310) (lf 1108016358136594468) (lf 8117414157133615939732)) (node (lf 1564849) (lf 9371783744745506291740) (lf 1564849) (lf 1564849)) (node (lf 67626072629275) (lf 8855355999663247949896) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302006923448) (lf 1157560360137310318) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1417261) (lf 918833290969448500) (lf 1126015363751493682) (lf 1417261)) (node (lf 15638012101) (lf 9371783745845017919518) (lf 15638012101) (lf 15638012101)) (node (lf 17114587343) (lf 141301337702433) (lf 17114587343) (lf 17114587343)) (node (lf 9445881521099197104318) (lf 7453376395475658784780) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 41784394776589) (lf 3440987) (lf 882790193923653658) (lf 41784394776589)) (node (lf 34638307680295) (lf 1135039058432458864) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027399313) (lf 8043618180232095678508) (lf 14027399313) (lf 14027399313)) (node (lf 69826572574767) (lf 107762944606244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14362787992) (lf 774708756306296856) (lf 882796790993436708) (lf 14362787992)) (node (lf 8389107765) (lf 9298239960631389061144) (lf 8389107765) (lf 8389107765)) (node (lf 14564384979) (lf 9150666023434607001652) (lf 14564384979) (lf 14564384979)) (node (lf 139104664330421) (lf 141304022384690) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14966841503) (lf 1144003926154002462) (lf 7748515307749944885286) (lf 14966841503)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 138003407790235) (lf 9298086866831360507980) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204578660539) (lf 9224038646573628030988) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1433647) (lf 963877534855512118) (lf 9076689904751377694788) (lf 1433647)) (node (lf 8634004080183119200394) (lf 9298239963929923944478) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2105567) (lf 882794047046451212) (lf 2105567) (lf 2105567)) (node (lf 3424519) (lf 693635708891643924) (lf 3424519) (lf 3424519)))) (node (node (node (lf 11745353873) (lf 3375481) (lf 9002758790178584969242) (lf 11745353873)) (node (lf 3825655861) (lf 6862891436130552741904) (lf 3825655861) (lf 3825655861)) (node (lf 1744981) (lf 8855364991469339918380) (lf 1744981) (lf 1744981)) (node (lf 1144046262788374734) (lf 130849265975329) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 32437673631771) (lf 1116982327987077144) (lf 135247849472036) (lf 32437673631771)) (node (lf 4228341815) (lf 9150296715071022415900) (lf 4228341815) (lf 4228341815)) (node (lf 5973401625) (lf 9372080996614564446262) (lf 5973401625) (lf 5973401625)) (node (lf 69277219209270) (lf 1157540566243360838) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 1368103) (lf 783720904101576748) (lf 9224281855247157641254) (lf 1368103)) (node (lf 1026937276964839618) (lf 8855211861385427648542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6241755165) (lf 9150548944137946316878) (lf 6241755165) (lf 6241755165)) (node (lf 139105067245789) (lf 945832893064970252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3288719401) (lf 1116994973108994106) (lf 9224281872839343685702) (lf 3288719401)) (node (lf 112713566560397) (lf 7600896320263237877800) (lf 112713566560397) (lf 112713566560397)) (node (lf 1990891) (lf 891801246838079508) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 945837291111481364) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1225023082331373585) (lf 3408255) (lf 8781532969282489057306) (lf 1225023082331373585)) (node (lf 16711622837) (lf 8043537100045640073232) (lf 16711622837) (lf 16711622837)) (node (lf 121510330785989) (lf 9150404811357684154414) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731804368) (lf 891803990382395425) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1286173) (lf 963859940924637212) (lf 1126008766681628708) (lf 1286173)) (node (lf 17114325175) (lf 8043564128240474112028) (lf 17114325175) (lf 17114325175)) (node (lf 16711884953) (lf 9298086856935755857978) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 1157560357721391178) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10920724719606218145828) (lf 837765199141748782) (lf 909835981346619442) (lf 10920724719606218145828)) (node (lf 99135754527527676485877828) (lf 8855247890182446678046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523604059) (lf 9371927891819419615318) (lf 8523604059) (lf 8523604059)) (node (lf 69826975227967) (lf 882782497342373900) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879653521) (lf 1080976071694614604) (lf 9224444004624952574026) (lf 11879653521)) (node (lf 12322920488879407095878) (lf 8855401018067335692328) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 65978214719560) (lf 88521021210650) (lf 65978214719560) (lf 65978214719560)) (node (lf 3506487) (lf 1044916484390141972) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1155211) (lf 3539279) (lf 8781596016378737475604) (lf 1155211)) (node (lf 134702591025301) (lf 1144030866671910996) (lf 134702591025301) (lf 134702591025301)) (node (lf 5436448785) (lf 8855247897879028072492) (lf 5436448785) (lf 5436448785)) (node (lf 16846250187) (lf 1157560354500165658) (lf 16846250187) (lf 16846250187))) (node (node (lf 117110136348821) (lf 954870333050617872) (lf 9076743924857162055706) (lf 117110136348821)) (node (lf 137451705696443) (lf 6862891440528599253016) (lf 137451705696443) (lf 137451705696443)) (node (lf 65426915254355) (lf 7600896326860307644468) (lf 65426915254355) (lf 65426915254355)) (node (lf 68177573347380) (lf 111055640870945) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 1288063580436160538) (lf 927831144039825438) (lf 1126035154961088548) (lf 1288063580436160538)) (node (lf 1548465) (lf 8043699236229295472668) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 9150512912042392404040) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979451) (lf 1157562559563251828) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3020201997) (lf 963869287243235380) (lf 1126027458379579442) (lf 3020201997)) (node (lf 1663051) (lf 9298077834343338311710) (lf 1663051) (lf 1663051)) (node (lf 778329) (lf 137449759055994) (lf 778329) (lf 778329)) (node (lf 1056893) (lf 9002902897670079692812) (lf 1056893) (lf 1056893)))) (node (node (node (lf 95118293082253) (lf 3440993) (lf 1044919782924910618) (lf 95118293082253)) (node (lf 93696104730989123407855654) (lf 1144050655733727352) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033618231379) (lf 8855337969871575646252) (lf 50033618231379) (lf 50033618231379)) (node (lf 69276749652014) (lf 108862456250404) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 1261056276323049492) (lf 810737553325326360) (lf 1044926379994693668) (lf 1261056276323049492)) (node (lf 12685107381) (lf 6346391615862070296604) (lf 12685107381) (lf 12685107381)) (node (lf 14967038163) (lf 9297996782744185028662) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040563618382004) (lf 1157536168062566468) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270361) (lf 819747502097350696) (lf 9076680881059448520742) (lf 270361)) (node (lf 46184589230149) (lf 9372080982320913285148) (lf 46184589230149) (lf 46184589230149)) (node (lf 9224371956933029609626) (lf 8855401037858544992332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9372081034555501002938) (lf 7231817308207136849932) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 7449468967) (lf 1116992774085738550) (lf 9224281871739832057924) (lf 7449468967)) (node (lf 44535388921925) (lf 7527046293573482151976) (lf 44535388921925) (lf 44535388921925)) (node (lf 2105565) (lf 1157552656979132428) (lf 2105565) (lf 2105565)) (node (lf 3490065) (lf 7305604288900155785236) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13892837515) (lf 3473785) (lf 891797393312727066) (lf 13892837515)) (node (lf 3825639465) (lf 6420178585559972954128) (lf 3825639465) (lf 3825639465)) (node (lf 51132995625029) (lf 9150548925446248644652) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144045712696787118) (lf 134151224066084) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 49481915793435) (lf 878288799225069596) (lf 945863679390810148) (lf 49481915793435)) (node (lf 4228309039) (lf 7527028272577902870556) (lf 4228309039) (lf 4228309039)) (node (lf 8120901705) (lf 9298059835337991585850) (lf 8120901705) (lf 8120901705)) (node (lf 136905775308983) (lf 1157559257941311558) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3691372583) (lf 900814494413422636) (lf 9224317884044176670758) (lf 3691372583)) (node (lf 5839069255) (lf 6862972508620426952734) (lf 5839069255) (lf 5839069255)) (node (lf 16980353243) (lf 9298239990318203011150) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 1107962482066227212) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 3288702993) (lf 918844288233209928) (lf 9076843028238220197958) (lf 3288702993)) (node (lf 990906280989769924) (lf 7600959370658021179432) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1990819) (lf 945844442366623764) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 1125981278890655764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 14026940557) (lf 3539327) (lf 7453376403172240179226) (lf 14026940557)) (node (lf 1531963) (lf 7822194185559232315408) (lf 1531963) (lf 1531963)) (node (lf 117112149942421) (lf 9371783754641110941742) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011328954544) (lf 1157536166049300518) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 85837127663781805736230924) (lf 1116982328255512604) (lf 1098989367538040868) (lf 85837127663781805736230924)) (node (lf 516153) (lf 7600869292068403839004) (lf 516153) (lf 516153)) (node (lf 67626206978131) (lf 8855401027962940342330) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955258445950812216) (lf 1098993768604794962) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 128104984289447) (lf 954858789453594670) (lf 1098987168514752562) (lf 128104984289447)) (node (lf 114912455614661) (lf 8043600158137004769310) (lf 114912455614661) (lf 114912455614661)) (node (lf 6376054815) (lf 9150666044325327929434) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186097745982) (lf 1071933684510507020) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 31889461510195) (lf 1144026468625399884) (lf 8781695129655400267858) (lf 31889461510195)) (node (lf 16040730831) (lf 9371927866530652176424) (lf 16040730831) (lf 16040730831)) (node (lf 136905372803301) (lf 891797393312587802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375425) (lf 1125981278890770452) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 581671) (lf 3522881) (lf 7453376399873705295892) (lf 581671)) (node (lf 33538661834789) (lf 1117005968225271886) (lf 9224480053213180903534) (lf 33538661834789)) (node (lf 131406606491847) (lf 9372080988917983051816) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905372803273) (lf 945840589646340122) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14027202705) (lf 878288798419763216) (lf 9076689881661633511450) (lf 14027202705)) (node (lf 4228341787) (lf 7527109330774125920272) (lf 4228341787) (lf 4228341787)) (node (lf 134705007206597) (lf 9298086850338686091310) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 1071947978161569825) (lf 16577880275) (lf 16577880275))) (node (node (lf 121506572230797) (lf 878296495940796446) (lf 1098993765584617508) (lf 121506572230797)) (node (lf 466993) (lf 7600896313666168111132) (lf 466993) (lf 466993)) (node (lf 67626341195859) (lf 9298140900131284402234) (lf 67626341195859) (lf 67626341195859)) (node (lf 136905775456473) (lf 1157555961688080488) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15637881001) (lf 1080959579020197934) (lf 1071967769371164722) (lf 15637881001)) (node (lf 128107668906183) (lf 7600896314765679738910) (lf 128107668906183) (lf 128107668906183)) (node (lf 14967070935) (lf 9298276037806919712880) (lf 14967070935) (lf 14967070935)) (node (lf 140204578824383) (lf 7453367388276404027404) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13624369291) (lf 3408215) (lf 9003056024455457079316) (lf 13624369291)) (node (lf 134152768102548) (lf 1144031964036055126) (lf 134152768102548) (lf 134152768102548)) (node (lf 14027448521) (lf 7600878308063751618604) (lf 14027448521) (lf 14027448521)) (node (lf 8389238829) (lf 91268122460196) (lf 8389238829) (lf 8389238829))) (node (node (lf 116560313417877) (lf 1134996725959720976) (lf 9224416956638909235226) (lf 116560313417877)) (node (lf 1548349) (lf 7600770210677578252312) (lf 1548349) (lf 1548349)) (node (lf 103367511432038939215151174) (lf 8043699249423435006004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028069) (lf 141301337702450) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 981874339568369694) (lf 1044926379994791974) (lf 1302683)) (node (lf 2105529) (lf 9371873816738053865500) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 9150548940839411433544) (lf 122610245066955) (lf 122610245066955)) (node (lf 68177976049722) (lf 6124985642184786214924) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 3020201997) (lf 1144013272338382900) (lf 1126034055449444402) (lf 3020201997)) (node (lf 6040436811) (lf 8043735266125826129950) (lf 6040436811) (lf 6040436811)) (node (lf 1056857) (lf 88520081571852) (lf 1056857) (lf 1056857)) (node (lf 2105593) (lf 9076707888363561631756) (lf 2105593) (lf 2105593)))) (node (node (node (lf 918820095555379338) (lf 3375473) (lf 747682203894595610) (lf 918820095555379338)) (node (lf 16577405111) (lf 6346364587667236257808) (lf 16577405111) (lf 16577405111)) (node (lf 120410953392339) (lf 8855355984270085161004) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192090799) (lf 115454224138273) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1515673) (lf 918823944382414872) (lf 107756703334436) (lf 1515673)) (node (lf 12685058205) (lf 7379409283991684235292) (lf 12685058205) (lf 12685058205)) (node (lf 16577716439) (lf 7896134305132256542774) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511255) (lf 1107993271278157892) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319057) (lf 954855490918711336) (lf 8781541983078813581350) (lf 1319057)) (node (lf 125907840344261) (lf 6862963501421172195358) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241869901) (lf 9298239989218691383372) (lf 6241869901) (lf 6241869901)) (node (lf 8389615733) (lf 9076491715581447454732) (lf 8389615733) (lf 8389615733))) (node (node (lf 12819226791) (lf 918836589504331834) (lf 9076843027138708570180) (lf 12819226791)) (node (lf 6241755211) (lf 9371720700947792756776) (lf 6241755211) (lf 6241755211)) (node (lf 2105553) (lf 725164212334313492) (lf 2105553) (lf 2105553)) (node (lf 3473689) (lf 9076491719979493965844) (lf 3473689) (lf 3473689)))) (node (node (node (lf 113261375783050) (lf 3416479) (lf 1098962979258777626) (lf 113261375783050)) (node (lf 8120639513) (lf 7822131135164449013776) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 9150666019036560490540) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584161873) (lf 137449758998564) (lf 7584161873) (lf 7584161873))) (node (node (lf 120409073885339) (lf 819744752848519196) (lf 1126007667169984548) (lf 120409073885339)) (node (lf 8523341855) (lf 7527046286976412385308) (lf 8523341855) (lf 8523341855)) (node (lf 16711885015) (lf 8855355991966666555450) (lf 16711885015) (lf 16711885015)) (node (lf 1117028513516011702) (lf 945866983227408458) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100066833784994) (lf 981879287706239020) (lf 891820483057057842) (lf 100066833784994)) (node (lf 113263121064130) (lf 8043564129339985739806) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353229) (lf 9150666041026793046100) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 11879702701) (lf 1117002669690388552) (lf 8560235117180634153034) (lf 11879702701)) (node (lf 44535523139655) (lf 8855355982071061905448) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547845) (lf 1098966829697499156) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 7748380189865518874644) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 13490266257) (lf 3457353) (lf 9002902902068126203924) (lf 13490266257)) (node (lf 64324987412517) (lf 963886881576763476) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125297862) (lf 8855220876281263800364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621449416) (lf 1044923634571608090) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 46732801155093) (lf 810737552788455440) (lf 8781559990880253329434) (lf 46732801155093)) (node (lf 8254873651) (lf 8043699229632225706000) (lf 8254873651) (lf 8254873651)) (node (lf 9003002018649834406084) (lf 9150666020136072118318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 1125991177113255974) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121508719730829) (lf 819744752982736926) (lf 1099005860212703268) (lf 121508719730829)) (node (lf 96718788214909369626001440) (lf 8855274910680699322396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694859) (lf 9298276008120105762874) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 1126027460996972648) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 376876) (lf 819754099167117364) (lf 1044950569250865202) (lf 376876)) (node (lf 14027399365) (lf 8855274911780210950174) (lf 14027399365) (lf 14027399365)) (node (lf 14967038159) (lf 88521021857818) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099734106334) (lf 9002893890470824935436) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 42334217707533) (lf 3539287) (lf 9224470996535902896148) (lf 42334217707533)) (node (lf 31339772796967) (lf 1135026963804553306) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948557) (lf 7600896322462261133356) (lf 16174948557) (lf 16174948557)) (node (lf 8322121772) (lf 8657453092) (lf 8322121772) (lf 8322121772))) (node (node (lf 14429905055) (lf 734173610880778264) (lf 9224470999834437779482) (lf 14429905055)) (node (lf 8389107771) (lf 9297870665461944008728) (lf 8389107771) (lf 8389107771)) (node (lf 12618104422856315822150) (lf 9150548929844295155764) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905641074869) (lf 141303619682354) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 122608365592731) (lf 1116982328389730334) (lf 1125991174495420454) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 8855401011470265925660) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 138003407855819) (lf 9372062992111659581512) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140411) (lf 7453151215494289850380) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 103365905588364) (lf 954863187500105782) (lf 8560181070686570725444) (lf 103365905588364)) (node (lf 120410282221707) (lf 9298140884738121613342) (lf 120410282221707) (lf 120410282221707)) (node (lf 1827037) (lf 747674512614801420) (lf 1827037) (lf 1827037)) (node (lf 3482023) (lf 9076842996352382992396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10671497355) (lf 3482023) (lf 7748380193164053757978) (lf 10671497355)) (node (lf 16577388711) (lf 6198808649475800924176) (lf 16577388711) (lf 16577388711)) (node (lf 1089988771796639938) (lf 7822347323339725979692) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 140203773485263) (lf 127550328438817) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14563877013) (lf 981874339165716504) (lf 127550328553508) (lf 14563877013)) (node (lf 16980091037) (lf 7895918118056491204636) (lf 16980091037) (lf 16980091037)) (node (lf 5973401685) (lf 9372026953419035902006) (lf 5973401685) (lf 5973401685)) (node (lf 69277286588502) (lf 909835985037639750) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 2953117733) (lf 1116985077504344104) (lf 7748542329347709157414) (lf 2953117733)) (node (lf 954875284611965122) (lf 7822194193255813709854) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8389369941) (lf 8043735292514105196622) (lf 8389369941) (lf 8389369941)) (node (lf 8389566557) (lf 882782497342259212) (lf 8389566557) (lf 8389566557))) (node (node (lf 1071961176731410598) (lf 981886984287633466) (lf 9224480030123436720196) (lf 1071961176731410598)) (node (lf 5167947789) (lf 8855256902879259574312) (lf 5167947789) (lf 5167947789)) (node (lf 1990885) (lf 1157516373631746068) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 882786895388770324) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1225005489071464460) (lf 3539325) (lf 7453367395972985421850) (lf 1225005489071464460)) (node (lf 16711622839) (lf 9150296708473952649232) (lf 16711622839) (lf 16711622839)) (node (lf 119311307530437) (lf 9372080991117006307372) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192074417) (lf 882796790993436705) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 981886983952629915) (lf 918823944650850332) (lf 1071965570347876388) (lf 981886983952629915)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 14564368537) (lf 7822347331036307374138) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393833) (lf 1157552661139882058) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241189) (lf 1144008874291871788) (lf 1098986069003108402) (lf 57727112241189)) (node (lf 48933166964805) (lf 7600869293167915466782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826911) (lf 9372081013107238862932) (lf 1826911) (lf 1826911)) (node (lf 69827243663455) (lf 9002758782482003574796) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 11879686313) (lf 954875282128011340) (lf 9224317903835385970762) (lf 11879686313)) (node (lf 61029271330891) (lf 8855364989270316662824) (lf 61029271330891) (lf 61029271330891)) (node (lf 66528037642281) (lf 84671052677146) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 891794094777843732) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 13423149200) (lf 3408207) (lf 9002920916466635718676) (lf 13423149200)) (node (lf 93091568025198314593337380) (lf 1117009266760155220) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965263) (lf 7527082324569524437036) (lf 7583965263) (lf 7583965263)) (node (lf 1117024664621220008) (lf 1098966830100152346) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 99516339658901) (lf 918823943845543952) (lf 8560235090792355086362) (lf 99516339658901)) (node (lf 138001394393243) (lf 9372080975723843518480) (lf 138001394393243) (lf 138001394393243)) (node (lf 9003002017000365523092) (lf 9372062977818008420398) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68177774944340) (lf 108856349179937) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 8117414157133615939724) (lf 900827138461597726) (lf 1126030756914511908) (lf 8117414157133615939724)) (node (lf 1564833) (lf 8043681221830785957916) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357961242) (lf 9150503904843137646664) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854496202495295672) (lf 1126030759531855982) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3288703013) (lf 927840490224205876) (lf 1071984262045827122) (lf 3288703013)) (node (lf 15638077641) (lf 8043681222930297585694) (lf 15638077641) (lf 15638077641)) (node (lf 14966972575) (lf 141302814277665) (lf 14966972575) (lf 14966972575)) (node (lf 9445881518900173848766) (lf 7748524300655548481548) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 41784394874893) (lf 3539291) (lf 891797393312612378) (lf 41784394874893)) (node (lf 65425170161715) (lf 1144046257687216240) (lf 65425170161715) (lf 65425170161715)) (node (lf 16174948497) (lf 9297996777246626889772) (lf 16174948497) (lf 16174948497)) (node (lf 62129856700463) (lf 107760797122596) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117659959279768) (lf 878296495538143256) (lf 891803990382395428) (lf 117659959279768)) (node (lf 4094009373) (lf 9372062965723380514840) (lf 4094009373) (lf 4094009373)) (node (lf 14564384967) (lf 9372062981116543303732) (lf 14564384967) (lf 14564384967)) (node (lf 134705544077493) (lf 891820483057057825) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1318945) (lf 774711505823563816) (lf 8560172046994641551398) (lf 1318945)) (node (lf 1728707) (lf 9371927859933582409756) (lf 1728707) (lf 1728707)) (node (lf 9224371956933029675210) (lf 8043735291414593568844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 138004481663163) (lf 693631310845132812) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 3288719399) (lf 981884785264377910) (lf 7748542345840383574084) (lf 3288719399)) (node (lf 8634058123378647646346) (lf 9298275992726942973982) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1826977) (lf 1157532865769537548) (lf 1826977) (lf 1826977)) (node (lf 3375377) (lf 6125012668180596998164) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13892837521) (lf 3408249) (lf 9076545766473557393434) (lf 13892837521)) (node (lf 3825655849) (lf 8043483056850111528976) (lf 3825655849) (lf 3825655849)) (node (lf 48933972369477) (lf 9298086849239174463532) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144046262788374702) (lf 130850541649956) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 50029859676187) (lf 1134996726496591896) (lf 137447141163044) (lf 50029859676187)) (node (lf 4228341807) (lf 9297870667660967264284) (lf 4228341807) (lf 4228341807)) (node (lf 5973385289) (lf 7527172404258653405242) (lf 5973385289) (lf 5973385289)) (node (lf 136905775538391) (lf 1157552660871446598) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30239724216359) (lf 810742501865848876) (lf 8560235097389424853030) (lf 30239724216359)) (node (lf 1630279) (lf 9150359766565317345310) (lf 1630279) (lf 1630279)) (node (lf 8389369885) (lf 9371909873022863589454) (lf 8389369885) (lf 8389369885)) (node (lf 139105067245757) (lf 1044912086343516172) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3288719377) (lf 1135009371618508858) (lf 9076743949046417866822) (lf 3288719377)) (node (lf 121509793849485) (lf 8043618178033072422952) (lf 121509793849485) (lf 121509793849485)) (node (lf 1925315) (lf 891794098737430548) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 1071938082556903444) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10035389090458612408332) (lf 3441023) (lf 9002893898167406329882) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 6641602564839673528336) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206611) (lf 9371765740242601426990) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731804336) (lf 891803994342080550) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 15944730714125) (lf 981874339434151964) (lf 945866977925742628) (lf 15944730714125)) (node (lf 12819226783) (lf 9371729701549977747484) (lf 12819226783) (lf 12819226783)) (node (lf 9150562459341049888920) (lf 8043735281518988918842) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 66528306077785) (lf 1157562556744679498) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10920940896786848227366) (lf 900815593925050414) (lf 945864778902454322) (lf 10920940896786848227366)) (node (lf 12101460473106039095364) (lf 9150395795362336374814) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 6376087583) (lf 9150666042126304673878) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634747998) (lf 891789696731332620) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 16174686377) (lf 1117004868713644108) (lf 9076897073632771997770) (lf 16174686377)) (node (lf 14027448523) (lf 9150548923247225389096) (lf 14027448523) (lf 14027448523)) (node (lf 65978214719528) (lf 141297579343898) (lf 65978214719528) (lf 65978214719528)) (node (lf 3359035) (lf 1071938082557018132) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 10403029131) (lf 3375445) (lf 9002956945263654748180) (lf 10403029131)) (node (lf 134702859460757) (lf 981902377450422358) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965257) (lf 9150395803058917769260) (lf 7583965257) (lf 7583965257)) (node (lf 137454927306954) (lf 1125988427864424474) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 98966516727957) (lf 963859940119330832) (lf 9224317877447106904090) (lf 98966516727957)) (node (lf 1126004373065261210) (lf 8043483061248158040088) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426915254343) (lf 8043618184630142189620) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028083) (lf 111061479538738) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1288081172622204954) (lf 927848736225869854) (lf 882796790993535014) (lf 1288081172622204954)) (node (lf 1548449) (lf 8855355975473992138780) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 9298086864632337252424) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727731871803) (lf 1126035157578367094) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 368677) (lf 981883685752750132) (lf 1099009158747635762) (lf 368677)) (node (lf 50033081294923) (lf 8043708244528061857822) (lf 50033081294923) (lf 50033081294923)) (node (lf 778321) (lf 693631310643806220) (lf 778321) (lf 778321)) (node (lf 1056889) (lf 9224263826554996965388) (lf 1056889) (lf 1056889)))) (node (node (node (lf 112710479126669) (lf 3473761) (lf 1071941381091786778) (lf 112710479126669)) (node (lf 11437512784544570728498) (lf 1144052854756982908) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 49483795300435) (lf 9150485875051465343020) (lf 49483795300435) (lf 49483795300435)) (node (lf 61580100878382) (lf 108860308766756) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 10330573028833030774804) (lf 819744752580083736) (lf 1071947978161569828) (lf 10330573028833030774804)) (node (lf 12685107373) (lf 6420178592157042720796) (lf 12685107373) (lf 12685107373)) (node (lf 135804116164807) (lf 9371783759039157452854) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 945863679390810145) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 270353) (lf 837761900606865448) (lf 9224254833649393369126) (lf 270353)) (node (lf 5100863557) (lf 6346436652957855711262) (lf 5100863557) (lf 5100863557)) (node (lf 9224362949183415074970) (lf 9298122895628379537484) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9372081034554964132026) (lf 7305604284502109274124) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7449600047) (lf 1135007172595253302) (lf 8560235113882099269700) (lf 7449600047)) (node (lf 5436448843) (lf 7600833269868454576168) (lf 5436448843) (lf 5436448843)) (node (lf 1810593) (lf 1157555955514064908) (lf 1810593) (lf 1810593)) (node (lf 3522833) (lf 7453178241490100633620) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13892968587) (lf 3506553) (lf 909811792090644506) (lf 13892968587)) (node (lf 3825639449) (lf 6641539514444890226704) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 9371909854331165917228) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 134149076582436) (lf 1974385) (lf 1974385))) (node (node (lf 49481915809819) (lf 756694358065217564) (lf 1044942872669356068) (lf 49481915809819)) (node (lf 4228309023) (lf 7600815248872875294748) (lf 4228309023) (lf 4228309023)) (node (lf 5973286937) (lf 9371846811632964010042) (lf 5973286937) (lf 5973286937)) (node (lf 140204310421719) (lf 1157560357452955718) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 29689901285415) (lf 918828892922937388) (lf 9076843010646034153510) (lf 29689901285415)) (node (lf 5839118407) (lf 7379481342685233922078) (lf 5839118407) (lf 5839118407)) (node (lf 14832853149) (lf 9298276019115222040654) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606975676) (lf 1125976880844144652) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7583703085) (lf 927851485340483656) (lf 9003083073541012045894) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 7896107275837910876200) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1597603) (lf 1157540562887917588) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 747678905359712276) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1450129) (lf 734170311808974864) (lf 7748524308352129875994) (lf 1450129)) (node (lf 4094124083) (lf 8043555114444149587984) (lf 4094124083) (lf 4094124083)) (node (lf 134704470319253) (lf 9298059828740921819182) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 945847186716147745) (lf 16577896691) (lf 16577896691))) (node (node (lf 86322065875085) (lf 1134996726765027356) (lf 1107996566926999588) (lf 86322065875085)) (node (lf 516145) (lf 8043591149838238384156) (lf 516145) (lf 516145)) (node (lf 67626206978123) (lf 9298122885732774887482) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445145505848) (lf 1157559258746617938) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12416524455) (lf 954870335063883822) (lf 1107994367903711282) (lf 12416524455)) (node (lf 119310502125765) (lf 8855256897381701435422) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523604047) (lf 9298239996915272777818) (lf 8523604047) (lf 8523604047)) (node (lf 115457138711701987074490430) (lf 1098955282677383180) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3624304691) (lf 963883580894396494) (lf 9076870056433054236754) (lf 3624304691)) (node (lf 131405532717255) (lf 9298239969427482083368) (lf 131405532717255) (lf 131405532717255)) (node (lf 132506789388457) (lf 891797397272313882) (lf 132506789388457) (lf 132506789388457)) (node (lf 3408193) (lf 7305793440084505690132) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p42358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b92600c2bb01f92f863d487a317c217b46004be18f521e8c5f08d2ca68716b403987af107d4d0699f88388f5f1ebc3dd533f90e61f623e7c7cf10454cf6260844ea67708b436a53398522080a99bc7a70f4619fc371933589361102999c7a70f4613243715331818a02d2997d32913f94cb63d387a50ba6177435d532b8c1e0622994d30526414c8e1ae8340a63f0cc498f53218f521e943d1932126463622993c50f088930062f98c00a64b3b241e18ef497c317bc5f053238c4a31ba990c7a90f4618843138c6aa63f1234985531d872a0d4298dc7a90f4e060c3084d498f661efa4fecd490f4627f44fd921ea63309f40c853178a6a384298ac7a70f4a170c2de86bb0d7a1a0c248528f82764a3a989d2c302294c4611a92769a930c8419587a30f5235243d28d4d0c4606bc626530f89a61c02426c7af10994c16195832103554bbe3d487a70c2200443074ccf8e020dec407c85d0d87213c40746bd8d86173c35e4cc5811212623f2c7b30fc9270e3d187a9199e1e9466a8621198a188c61589c113864c14977530d86a64a642f38f08a617179c1aa530980420012983c0770f721eb43e280c0a60b00ec0025301827e4c02981c1e52603108c03b52ff8a2a3baa97ec13d01854bee42b886590ce219297cc46b1042215a3e7c85b10d11f2e3d987ca8f5703e43e787ab0f86030a97bcf1d051e3aba97ad27910ad4bce96182a0a5e3031405852ef8f461ea466787a519aa0cac1908623035e30aa974c68925d14bb677183ed1e314bae01180f2a5d31e943d187390a663342973c4c125a94b960118004a5c708540a952e18f4616542e552df8abe039408b52dd8c121c5a96dc54b0ae24b4a96cd2d9055e0aac57652d995ca0ae458952d7a54e200296ac33306d54b4e95280fca5a317941aa52cf803e0122420c5ad108211b2965c5ad25961dea966c5ad24fa4b2e94f8838a5934a8493f52c782860b04174832ea58b4ae429c52c3803e00126dbc4eb092519f63d484330cf936d66da8db7065d4b063d4867ca57f15642ad83548fff1ffc18752bd880e172a95dc6610c7d4ae6226844f0d1214f295bc33106a54a86950830ea56b19fc37252b386660012958c61b0cad4abe30f85e0a55b007c02252ab8d0a1b8a55bc79b0f3e2ada954c7b310894a9e3d68858a54b16b43e78867107511a62a2857108d14a8e0a185690086045a234c4cf087a16b423488419076208643388208f631ec442085aca5431ff494fc87310e14a76885851122011fb643387eca53738e471a832ea53317941a9529789b211b294ac60d0e2d4a4e6d48da7065d4a461a2848e9ccf399c734832ea51f03f410d87d10fdf216c3f7528d8d0a1782945c2c504454a26146911ea50f0ba414d5273866249ca3bfc79b0af61dfa942c7810dd54a0e43987f6a50318642f0436586660d9293fc79b0afe1dfa93ec79b0efd49ee3ce8557061e03f43ff927990ce1f3a93bc7a10cd60c3c426884f100549d63ce87a10c5549ce23e8450904b21cc412527190e620526b1c7a90f4a1e8c6b186351ab949963d28c11190148ce3439232a4bf0f941d352438f521e9c9324cd199a218643d487a30caa0c6466886190f4a1e8c190924319a2101492f526f86da0dc41a88ec8a4db1a0435c525f8632334430c87a50f4616f42da832124be14e2665c7a90f4e17c42f98ccaa4cb17c42f98d76a4bf1a2492f52598c32489e3d487a30ca933463d287a306420c649138cd124870a6c39f5229841e054a668ccd124b213e4913815506560c6475381cf24523ab40aa87a70f460c9c18c86851d6209440de926524861112935c33507aa0d52930c45f0885334e24d844499a349642de85b50a724984340868519a23bfc66980071da9334e77d833508023c0c11c815506320c9c128836719a61bbc1c58ef899a71ea43d387a319a6332c3198cc899a3334470c8f1b24c70a349284cd18b7a16d429c85cf0bba498c0aa8319064e09446685269837a063a668c4f919a1499e22f834299a31e9c3d281ff19a2110a932c7a70f4606f463b8c750d8e1112931c2391e3613e4221833508aa117c7648355075f0ebc0025261a44e48a63d287a32451497e14d873aa4bb083c92dc16f02a1496691387a50f461a24914d2290e75495e0038ed0a4ab3c541f68ede99a31a4c34a8cd0a4a70f241d2409581ee0252928c239040530861078c17183a1884610524f8f4e1e9419383210d76492c110524d841e0802925c7a70f4a11fc35c524984220802923c01d00cd49161dd83a4a4871b2c920c6cd192d48be3658d60a45b0fb41d34c118f521e949178c10a4530c8418c829aa44f1e943d185d50c3a48a439e922d09f2055418c832b039e17642eb83a5079249040de9226a48348bc0c7523f87860e9291ec7a70f4612fc371523b851a080a91cc01d246f01e40335235868a0f72919c7a70f4648c626186e2a45f1ea43d286250c4e3242916ce051de206f40c9828d1d4530466088621181d48a613e9215245148ae1f6863ea45309f42ec85d70322068c913d21f1b7d489607b8036a44717642eb921ea443067c72c521f803a001290ece151de2144477d521b8bae175490cc4c108a5485e31286271afd48560de8192a42706f478352119df606f4741520f883e078c2f8866aa41b05840c4520b8b8e170c904c3630735) (q (ReplayFast.packedGroup 6 0xd4e428812190861ef203bc1210bd60ebc1a9868d0f4a1e8c3d38d8b0f521e6419685bd06421eb45208119167a333c55c826709c21c0442c885b0f721f6409d8a390f4a1e8c1958321152e07942118076999f04841d792ee948304841d787a50f4629049778ab8948300a409085eb0d1a1e943d187a71b1628e43cc813d04ce1384380885910b61ee45209303152d29063d381210f5a0ebc3d487d9801e184237cc7a70df101de03b802b036631ba3e4c67f0dc51eb63d38121075e1be63d4860e82430c841a985bd065a048408c8115003e4a5a090c1210f461e9459e813b0f4e362c51c85c70b861be413384e10f5a17b42f78d31180e0e6c00787e1152e00a40f28423260d1eb63d287a30f4e362c37c84e104ce493c59e46f982421e943d18b3d02760d4c34687a71b1628e43cc85c70b862ae43d6839b001a00443f08a97180e00a40f284230bde099403b86f90f7a13044218d7b10be4c3a3d6c3530f461e940908a41075e1e9c6c58a391a6217b437c86830d7211540498de28df31e943d185c30b7a12443d68d6e82431e8c3d28b3d02760d4c34687a71b1628e43cc833926c21f24698841f0bda13746f18ef9199e0dec17e830704b60994133880b1022203466a8c07157221cc421885b00161f6442f87b9152e02b405486f900ee35ec5dc80f7094204823e4c7a30f4a2cf43d287a30f4e362c3e4826504ce301c0088ab88f930e0c9b083530d1a1e943d187a71b1628e43cc8d951572138498985ef180e003c54b81e508461f2437e93151a9a0d146b7808d1bbe36146ec5315827600b498347c99472108c0f287a50f461e9c6c584e10276216442f885b10861ee43e48077018600b40468d4d068a35ba989c7a50f461e9c6c58d9515721384927c13b0d1a1e64380885f10861f240604d9587064d8409d83af0d1a1e943d187a71b1628e43cc800d00222a5c60381e5084617bc77c8ed71b0a3c3437d867f10b21ae442d83450f72353401680769b0b1e943d185c30b6a1b1425184cb1af529063d287a3075e0d4c34687a71b1628e43cc820504c24c5419c8ccf148234c2667c41f0bda13746674a41875e0d4c98a87a50f4e1af41a2932e875f1e943d183af260a31ba1d7c7a30f4a36141a98a3f14820cb42de8321262636142f181950bce171c2de8d9507ba008402287a50f462cf41d786b719720d4c3d38d8b1472493c69885ed1ca6378c0a5808b180e002c55c524f8bc61e943d187a71b1628e400783af180e1adc2f78cb90296394a6cac7a50f4628e43128d4c9b0b179c9bc938526b10ebe3d287a70bc6179c3d18d8b1472171c2e1930518de0ebc2e78d850f4a1e8c520933c9b0b178c2f383530f4a1e8c3d38d8b1472171c2e185bd092235bc3d685ed0bde34c4603839b0022003c55c8a9703ca28e421187a50f461e9c6c5826709b20d4c51f8a41065a16f419087e100524d4c046931316791eb66f18ec108c23be21a9c7a50f4628fc52085c70b7a4cbc1a985cd0b9e179c9bb930907b911a6341924e86a71e943d18a41265e0d4c9c28a3f243d0ebe1cd8d310bda4e2a1a9d3730f5a4cbc04487a50f4628fc5208a390f4e1e642e185bd0b6a0ce49b0848d1ade1ae41a986810cfe0e541d784cb1b0a35ec21e8d951df2199c234538f891a0d4a1d7c3af0a6d4dce9b99378a71b19fc9c3c5e30bc14dce997803b252f1e943d18a3f148200123d6d32f0fc200a43d287a3270e008401c87ad18de4dcc94b938b833e394a9b9d32f0f521e9c2e385bd0bc6183c1c083dca52f1e943d187a71b164cbc51c85c70b7a17b4698838307b91eb651c87a326e64cbc044868d14721e9c3d185c70b7a04ec2ab82bb01fa1f4431187ad07ba31b44118339091a4a5c62d5387a56628e43d287a3147e188c4b747e186661e9c3d287e1270e4cbc9c285e7091a1ae42ee8004a70f1f841999386a71313040595387800a4cb6193832104424cb29bdc33326f54e162e385bd07c54d862f39360a70719fc99b84550d7102fe09e826709c202fc9a68700a70321b43eac8430fa94dfe33f85e0a6ef171c2de93770bc14df62f385e0a6db4db459b8b1501b62b629b6d36d172a035c684537b87060d429bcc32b064206ca9bbc5e707c54dd619985e0a6cb06bc9ac5219868a0f8a710c3330d0648626fbcdf705260a3475a47e186560c840d793648f671ecc3f04df79c420a3c6fb5365804a4d929b9c62315dd4d962e385bd26c94dc61c18016a6df28e43d387a31a2217bc5ed536d81b203545d8536b8526064252cd36b14b200c4541536b805a00bc57753699d0a3c3411c8eaaa6c70ccc1c18352a5f70e0c00a47ab89b204ec133808d0f5531ae15d85570ea64bec37e4a3994721ea43d1832b064e0c8418c81b318d64d8c0cf9292a6c71e8c3d48a3906420cac0d99362a6cf0f0c6da536587c24d629b1c1a318d54ad63d387a325694d863d387a508f64d7e34186b8a6bb0c3c06088010f8b216c3e2535b90020c3a9acd32113f94d5e2f2860ea6ab102c32d52d7a5ae0c3a9a9c13d018601dc9a8c7c510b61ee251cc7a90f4628dc51c921e8fe321cc3f852a5a54a03ea9a7c2670dfa030c9a6c85f2697210c3e44e79a69639e41b89213a4263a1273cce79037a3b6a9a5cec3037a39ca9a4c02500094d1e3d487a30396195a9a2ced71dde0fb47834d2d849e) (ReplayFast.packedGroup 6 0x1d9c27c93c490e3126c251836b21d11fde60387f7231e4e9486647f790e21fdc405c19f031d1fde86790d11c5638bc0c7819303320684405823b04660c3c3fe880710e620243fb8845052a14442228443074a128424e854d077e16b2405c19304fa063c003880b0a222052438d3a710e14f260ab814ea74f067c9d34871837606dc0da90cf21a24f242228511206621c4116812718ea4ddc05884e90b1e102c2654871a1a218647178e2b0daa1b4c37a86ef10e21a0486953d3a6ee40ca438c76709f214143a1877d04fa21c40c8887303424f463fe830ea793126c251836b21914ee60af818f029607fa9d8c30f1012201a9d7d3cb0889301e9d593af180e4414928828d20764ee40c78007034643ac7aa840b27614f060938064a77309f49e581b52791301e11c93ab24a209f414693b9000e202c27c8815245e40fa40ac4f90c324f0436a86d30ece1bbc3a18681245e4102405c1a3032a111422183a5074e128424e83bb077e0f1c1e1862507ea206c40a884f10e620fc40583770bea301c6d293cf803a4f3603c8048a7734944146827d04724eac0c781b5277240fc9e493cb89f248ba9e4c3a7278f0f949bb53b9831e06d430c93b909f24f143b386d509464f029e2c6190e7e1d1431593c38cbe195a9e0c4f909364efe9de836b86660daa9ded22f206d4eee9bb9036a77311141d283a70942128c24e841307860f941fa881510e6202c0da815906ee17e49dbc65f0cb14ebe9d593af22194ed6003815f21da4ece0b5937180f24dc21b5c40b06d54ebe9d59251051a40f49d78007031e43b40d1840b1eae4ec6011812700f201929d7c1b5000e43b49d6c40b26ed4eae0cf93a9831e4e9e0ac814e903f0e9422283a7274e104c25084a307ea49c440f53a7874a111422183c70786127423653a582de4e8e0cf814ea6cb080c9b28444a74301e4031537780464dda9cfc50f074d31ce33091449387270c9208c72a73b211c9cdc8730fcd1f663ec860e9aab08b46aa53998a220e9a663c4f9074d270e4e187a70f46331a9cbc7690cc228e2975d34108891be63d287a30df133ce51c87a90f4a33cc38e8d5c9daf3b6c76f8ed71dc634743b48a38a45f049c9754cc98f4a1e8c29a86850e712f86107814c979b2f345f049c38f4e1e8c664922f1385332636386cd199134763308eda97bf1bbc369482b9036213c4154bdd8f522f745ef85f30bde346a5efc7a90f4e356c2f88d1c979b2f345ef53958a620ee2921c7a50f4614bc39c4bcd8d9a2f326abc6cd0405331e6638d5697ef2fdc78a4bdd8f521e9c5ee4bf59dc6490c7904bdf8f4e2fd45ef5393833e0642921c4a31e092fde76d84a31df52fd63d38bf524862fda693c20d02a52f7e5fa8d270bde2f7a97fd39325fe38329c9c5130a1e38129c8c7a70f4628e46c185ef17f94e3e3d487a5147235fc38e8d029ac313e42224d018e8e1c9a67fc7a50f4635849a08d010e3633fa9c2c7690e514de631089fca6b33bd43b49358a47b16f42da853d0f521e94778923d25de350a9abce111dde35ce28a83a69ac31e943d18d7319f5355613e82029a53144c2224bf98f521e9c6948d7d0be62fe2697cbd10dd132166b08c850c6a356a692c19d0321331e66386c91aa92fd63d48bf4999706d40c94cc39dde4d141d34cc187ca32360da865a980b1ea43d387a526ad2fd65fa92431a492f863d387a314722f8460285f11a5d31d609380b897e318d40c94bd1845a080a5e6c7a90f4e2f346658cc10bde330a5e7c00f00c92f363d487a7179e2f442f68bcc97df1c6c1d34bdd97de2fc42f68bdc980b1e9c3d18be1180919063b4864098e71e9c3d18c75191a1b243638c72991b1e8c3d38c7513861b2c6465377824e01aa5fbc5ed17ed35d678d8f0326c23b226b9cd730e3a35d29b9c27d03254d963668728a6af361c5ff85f31a554d06390871f00ed4cf614981929bf70f0c6fd4e91800e3a42607cc0f0c66303298ec18b0e3a321a673cce719d7188c675531587760e8a989d2571cf94c3e1b8833ea60f068c6df52ef879236fa94bcc2d0e423112927c3c91b89490631c8637147148f670a85151e31378e28a83a49a87350c6a086231889377e4fe87a90f4a34cc6ecc6331886188c69a40c38276023413180c28d431a8435885e09917162c3cb4c7598ea490464540cd819a02926cac2cf0ec5362e216855b0b9536162eb85cd271d19ae3d0866a9af71e9413a86ab0e2504660a181189adf07c40d74d4d8bca4c72698c4e50b1e109c2e54d138c0e182400b4cd58272104c667c5ad26820492603c79f09b216b259ec4d706760dda55cc13b055a036407c4a97827e00b42aa80fc948304ec15b802b01f91eee10782151fdd0ebe341833708fe114203bc077003a4a5a03bc5bd0b8e01dc1d783df004a4a5a37cc6850e750ebe195832126c90cb61ca860e80ef01dc1ca80770bca1be203bd2970f4a1e8c3d38d8b14720cb42de8321003a008c08b8b3d027629042f685ef1a62301c00783af00222a5c55c842304ce138403a87bb109e1f1c03b80c299730f841a74a419d561e943d183210632008c14d8e11051a344a42cc7a90f4e0e049ab47bf8d0e48f23dec3d50042011a3d6c7bf1012204a03bc0770f4a1e8c19685bd064e0c84044811904562cf40458cb8875f28e43d287a303c60794603800f152d))) (q (ReplayFast.packedGroup 6 0x8b40b3816b0bf617dc1b686251ad74e541b3487183ee4b0210dd41b0292128c6b5887103463d4410d81b503264f9481b828d21914f969f8941f21b1086ea0d84a31ad621c40d081991c7638fc30c814902d20594116816b21924f0c0ff82030dde1bd414290f10ffe4df43f690d904364c861e18d8988c20d0a438c6190292063c0da816902ca08b40b593c30dde43c49be90d9078621c26b5c4a1093a126ca0d861902920ccc1b492d506da0f941fc8407074e0e8c28884fb087a0f241e183bf27ca065431286270bea17e437786c702d64c840b286530c9a35ac6c484eb0ac61a8472e85caa7cb0ccc30c81490322063c93a827d036a0b5c0b4816525b608b40b587670da217e437786f50cd24f94820937d20694f960a4942127ca431aa10c27f27ca38cc40353e5a6fa4b0c7ad533b8ece4cea9e1c6d10bee1d9c9e14e51a836394481e8511252a0e9c24d84a307ca4b548764e51a836433c0a4941b284243b4251844509f6141427c84411ca2393c6038199034606847ab93f121be0f0c22b83a307ca0f9c9f287b1046e08c41874c078322063c13e81b5180e508e1168168a8430524a0d942103464b72a10c149283606440c7827d036a4b6c0b48767045a1b5424d93a707924b72a0fc3c3068610f41d2541d845a07ec0b1816b0299506e0cf93f6a83305ac0a75417a52a50561d393d789364f5aa09c16b02c950460e58164a81f0db419f540d88160d9a40ac18f074618b40da8814a81708340ff540988c61102a03c22d280b05a40da818ea80708b40c981b502d150061f28366a7ff1a043aa8740a76f063c31681b5276d4ff62308440a7f7083c0ff53f987860e8a9fbc14f031e4fd60b593f3836a05929f8c01f27df0cc400252dda5ba3d5a9bec3310d024df29f6c45f088139de8258e770a220a341d283a701be064c1e382e319a94fae06280a0a7d31ec443d53e786da0d9a9f2c61904061b5413e87670e7e19549f1c7450cbe18a29f0c3a5074613e49efc3e527bb4ddc91781b526e54f6e36785f50ece4f6632f8654a7af0f9496a53d58ba24b0a9dcc3c306854ebe0d183c90c5d1fee37786970c4217d23f3c7fb0fcd4e9e96a939587ca0e8a9a7c36107460db4986c3bb06a14c2e34a8200a607007c07f80f0a5bb0ccc96152d387920e8a3fec3c3067d1fee3fe8719033e4b4c0c7819124ea0b743fd9295224e39ac0a982dd04aa0aa414a928327a205c40a747fb89461274250912109361fea969c19f0ffa063c0c881b504fa4b4c6039128a5b718649e2865d24bf13e492f52d389464484250849d0936067c0c7819105ae49d43fdc1530e320aa473592d507ca0e9c1d1851109f60efc14a87fb0b594ae61028152a52b144422247fd8ffa067c0c8928f83f6054a3fec19f0ffa063a93dc13b25a532e609d92da98d70cc465c4c018f3a31aa59ec2b3251d21ce3cf934e90cf0cdc95c485b827649ea3d5c5510f55213e198930c908b009c9ca40c389b6030a05fc79f017d210e20d8b3c907f04ec600483d8f4e4b72404c7a725291c063cf87008dff1e7c37f46fb8f3e1bea07dc13b01f503e609d80f881fb04ec07e477b8f361dea3bec79b0ef91dde3cd87768ef31e6c3bc406f827e01ba038c13f00e11bf63cf86fc80e704fc03940bd827a02f2060c13d01811d4e3ce87528ff720243fd47eb90121faa3ebc8090fad20b6421882c9023210c40847df90861f7a40dc84f10351fa642787e88013216c004482990b620a2411c85b1045203642d880c8fe7216c3f9483390ce20ca3fcc8670ff120c643988308b5b21142d6483b907e16b241cc83d0b59201641d85ac900720e42d6430f900a0c3a3dac803061d00263da8008a5bf0cc490f411f8272047a091c1390245047609c811c80eb04fc03a412582720492664c61d1991322e3d18c8a9b2b1e946ca52d1827e4c0a55cc54b15714afe198930aa5530cc496852a386624afa94cc14325bd492e1989298a41f09c49454d63a482358a08ac14302290d4619883508227050c08941118286044208bc143022d0ed619a83b48cf71ea433d46798f5219e233bc7a90ced19d63d48674869f0cc41a7435586620d52227c337089d113619b844ca31f1e84907434d86620d321b4c33306d10d9e199836688a30cdc2284453866e114a1dcc335077105960a481649c5f1a0c92543b3866a0eca1dbc335076d1d963d287648e2f1e9c38b41678292059a0b4c14902d1058e0a481628f2f1e8c3cb47158f4e1c52389c7a70e251c463d387108e1f1e9c38747958f461e523c9c7a30f251e463d187908f1f1e8c3c747638f4a1d8a3b0c7a50ec11d7e3d2875e8ebb1e943ae4d4d86623532715c2cb254520060bb830f10021f8e42d87e2903f1d143a047fd84060a340ff820f041a1ff4101828d04fa414c9e5881e8ffb09f40da819f180e126c25187fc90e318b41d188158cbe0f9432c4807861e16b495488068ffb207c27c922f06d6412a3f3d0b3217e1f9c40a81928fcf42fc7118e2710e208dc1188e2b0332068418787fd10e61f9c0e04e2ba17e064440ac27d051a40c440a93ae90e306d4101827d0316301c40ac49b09460dac85b47f78fee20548c293a52195205611c8e2b277208e487d90f721f2494413e828d000e205443884449c574e9c0da823921f643dc928827d031621c4603c6d5088a) (q (ReplayFast.packedGroup 6 0x198433186251eae393c1d293b509f651e29cec49b0c7e0f941c183649c4f207c71391db800e43ba713c43b07d3388c1f4481f8876389ca36881e9c4f067c713818f037a06d425191db1a9a0eec1d183a507ca14449bb9082a3b7067c0c781bd274a476a713c43b103e388e2f2838106ce0f9475b83a2903f067c0c781bd07d30e74a2d43779cd6207c85f8377216e128c1f6944f07464a541b683c920624c347a585d327e10dde735881f217e51cc1ab833906ee4eec85e43779cd642fca428e271c4619849d09483273a31cc0cc81a107460e941f484fb06ed521628283ef074d520e37985f509ae1102a39c3571c4e388c19c849b093a12848a490bd28ba31ce330939d274206640d08c72a8bb0e8c1d283e509f21444a394c73878e31ca9d0c1bf0eea18f29cec6610322063c315862d05ae06e42a982af18e70efc1bbc80710761bd436183770be9207e0cf881f0b9a17649d08191031e0b5c63985eb28ba4e74a40d471246d51760c784a3228e4b7c7b283c9246d31ce0cf818f0fce31cc91b83c928ba0fb49a7545da5be3d92639c7e7094612742508c72a743207c2e694572742067c3f3818f246e3ade1dd937a903f207c0cf8eb70322063c16b945d0bd617949ce923728ff0eeca34d2a908814e768a3844528d20e8c31683e703b219ac9ce81c0a8d34c341cf836d06c151760cf818f0fce48dc0cf818f0fce06d40c8827d252a0eec2208455069e0e741b6838f289e412c9bb922f0a5a103aa27c3ed06c13ade40f8eb7277717949d0c38106ce0f94a344eb7833e063c3f38eb7246f0e8c31b862c9d6f0eec1c19437069d39de0cf944e903f128424e84a3033e515c8a3881f18e7067c0c781b518e644843168e770792008c09393a11ec939aea2e8e6b28fe4eec91b8eb7252a064c13e93d3000e43641e1944d27794f4e20593c787160d9a9dfce371c664f429ddd2371d6e128c24d819304fa0dac86c83c3074a13e428893bca75b1f7c1875237800e3adc9d681a3246e06d494a93bb21b240dc9e393f8a777186420593d2a46f06d424d84a306d63d4486c801d27f20f9491b53ad800e3adc30c93bf031e06d49d690d927f24a541f293baa75b06d430c9295102a0f0c9d69034a77f126c24e84a106d64efaa3fd45d1cd65204a3f8eb7000e432411c90c9040609f41469482a7a719743b386d504724f4aa41cd61277952061c0940ca8ff179475b849b22920e541a883bb094651f61d1947b874a0f9427c851127ba40daa3cc23b0466201a9dfce3b1c7e18c40c8881504fa0f1c1df880324e20fd41d384f90a224efa75bc19f0322063c13e8eb7036a4b6c3b393c9a7921b5275bc619033e20541df83c7032209f493a86310936128c24e84a1283e51d475b947787160da275bceb7100649c41fa83a709f21444917906ca8eb18640cf881528e30eec6a653b7903620ea8a4c38106d139aea2e91491cd64edca3890b507864fe41f283a5252a13e4a39d3dd206151c6a2e914928db0e54a1b924aa76f18640cf93b7252a064413e947127974fe41d393cb20914edea36819f0c321794a3483e5276e0eec1cf9447069951b60cf861906da0e54a36947187ca4edca37c39f088951b61b093f922614aa622a83549cd74524a2e8e6b25520d9c1f293f9216a4aa41b383e50bca51a2954c36d07021ff485a4e6b833e4a540c8818f24ea09f40da92db0ece1b54367825b05ae1c640a9814f055207ec0ea82951cd64aa2a35c4e70e2551a61d19467877650dc1a652a98ff21ffa947d18f0ea621944245149a8ba1864251849d0942519c85b819f283e44c440fc81f0d0244849149148903f17940cf8191073a448473b928f256e0d4422a83bb088613e440f528fa51e4aa2a33c49b06d24b541c0946187ca51840cf83a70746507c0c8818f24ea054c0a784fb077e39bc15482d703aa09744035465866217942f05463818a0062954d40b1fc617941c681ff040a083c8a4848d25521b04053856701fe0f82a30d3f92169517e128826d0165517631887e70c620e7421d945b8d8a1c643fb5459a5be3d42a2bc49b28ab0e0c1b45453800e4202a28c1a30792513e40f944d89f20e92a25c19f02a5512603c8016a88f115421f481f832218bc13e881ea88b0f0ca21c3a307ca51061b3836d0ff950fe1c18366a87b1bbc34d543b86664b92a1cc12700c5499e1e19266a86f11542205435878650ce28883a485330a5c14c54318d0218643a187410f0e1d5c197542f845a50b60e58168a85708440ff429985320cba72bc4f50149395642b88650ea539461ed83548437086c0a48e512836395487784a3252a40fc220844508aa13e472b81a31eb250ac7eb930301fe09f405390d1040a0802a15c46127e2438272bd41b1caa43bc0c8818f04fa06d4251814902d208b472b4e55a83605241998e5503463d64a169295285550b6199849b25aa0f941d3851128574b0c81f4e55a83605240c8818f04fa06d416b816902ca08b40b58e551caf1b5436987670dda1bbc88986811cae1734868844103fe115410286be9caf1a049be874321c213e491f4e559caa395c24d849d09420da496a836d07ca17ec2fc83a721a21bd4334866709f609fc4034e51a836443210dce510c32086ca13c1cb284d50a69ca8654a84f05a40b2822d0daa1d9c32e8657284b10a443854218da6) (ReplayFast.packedGroup 6 0x129673f81b506da47141b084a5093e45843f585aca38b0f9432c867d00f6491a8b0c14f03aa0702250c4a127a6388c9d591389bd74a2482444a1894237ac22c84bb0d12067c362819104fa12741c1836707ca0e8c1d383bb09f24dec1a785cd0bce11d43a187410eca455e18887969bdf45849718fe89bd71284205836709ca1864913819f0322063c13e81b50cb2197432f867d08661e1419485cb1bd61a2428e939d0e8137ae109839d0e321b143fb8383226937268ab86ef22b613ee2f3835089430da41c592d507ca0e9c27c840b0436116224ed139274a471222dc47b089d11661099159274a47f210dc68908a5084e22c849d252a372410993f907ca0fb49ef9441206d084e22c849d09424a546e4821302921c6410d85eb27f24cec0cc83a50a0a13ec220845708be4f7c81f8deb1bde410430c8e6b066640dc1f3880510762194426866b08b54f7e2508459074a13e49ef93f8a79b01ec02253bf83463d32603c6191cd5116622c8dc9093a128494a93e12069128622c83c31b92128486c8c0707da4e6481a8dc908b20f0c25090d9180e0f247a783bb0426007c1f683a709f2049c03c922f00c6012414b81c30355301e6e4845907861274603929520694ef60c0824302cd301e22c83c31b920f247a7801f21c2372422c83c307923d3c1dd849d0426301c0ca93cc8943127494a8459078637242509034a74f041407544a19b9211641e183c91e9e0ccc2508212a7431bcc63944a182924b0a24ec4591b92126c251849d274e4364a3d93f8893b128424e84a3093611646e483c31c6e38cc86c8369274231cc1c590dea743084c6e4845909460f0c86c849b06d20e2c10d4459a7424efc22c86f187da0e8a22cd3a1277a4a541098dc908b21bc49fa81a3267550862178678a7eb05249fa53bda742084c6e493bf08b21bc4251943302924fd40d1923727794e869d0845907761794a3453f586623d449619036a7430f241dd82131b92116437885e5066205242518f5125860d5481b84550fcd1bc61c0914906ce0f9437883a2a5bb183c887c4290cf11bc62f2849b28cd11666e48339277e116437892dd252a084c0a4933b0346443c1d194870c7206d4a1186d4a5bb0f246e48339277e1164378821302924eec3129295221e0eec220844508aa0e7c31f81b502ca05ac9c3836d069d443e198903d25863d5a378c4a3093a12848768e3b1c7e31cca3e4459a21e068ca2d8459252a084c9df8dc902920e8c1f2836706da1bc4330948727ea17e2887d45b08b24cec1094459a8b6084c9df83391b924eec0cc81a10c4a52149d08459221e179ca3f4459a90a18941df83c708b11bc696e903c88b311042228459073e18ec31f879b036a05a411686d30de21bbc7278806a21f0d5c72f910f0de65082a36c1ef00914eee0c78191036a09f40b4822d0daa1d9c31c863527760e9aa2dc49b25aa0f941d1821309360da41b692d507ca4efc6e4945b0c4a18fc31d818b0d9a1b1c10185f5219d516e24d836906da4b541f2818f03220e9c0da827d09f214440b2945b28c305ac9c34e5fa21e396c72f8c72a77f4efc109946d04354f761ca93dca77f084c6e4821b277e068c71185e5066205242518f51258640dc1bbc511074a14441dd8376a8bb51c41d153dd88aa492a9dfd3bf04264f7499d541f83964f960c18164a6770e940c781910c5e13e40da827d0e8a05a499d873ca7bb084ca38821aa79318649be53bf8426086c6e481490936128c8a490ef0c3243240c88815051a0f2481b93e51ea14eee27c873d273b1d1431553878cc217e2941c17d02c941d616787409d0f03b40a181070b9539ae34093869c4f0e549254dc9a836084a3f3c51108850dde1aa823b88aa110a119d05d27f64212109ce8706ee084c3f387191cd6389c0de9075252a0e941d1818f032613e40cc81a3034209f4a3787a10c661b5411c823b04660a5494193bf27a24ff46f58da52606372283ac49b274e5222743c2131cd60ddc3f38e2727760f0c7198e370936128c24e84a121b231cca3b90de9c4f43841e193f907ca0e9427c851127ba40fa40fc36d06791f9e109819f031e064413e87e7074a18bc27c87450e7a1d9c9e482130fce0e8c0cf83e5031e06f41bb8e6b0936128ca0f92d523611f9e0cf8213031e06f40da83771cd60f241e18f8d003a01e4033806307ca0e9c288812720e9084e1bb8213216a0f0ca2e445b8c5a18a40d0875284270ddc735819f0fce063c91b819f032209f41e1821322620fb425192952795084e0cf818f078639bc1e48f63077e0f1c0c8827d037206fc93a9485103e4a5482482131fc2358498142138882054c22d82130552201a40fd48509361274a3092d48fcf067c3f38e87227217ac1e19393031e0b5c0a9814f067e18b4154825d03aa107c93b43779cd60ddc40f8e27273a520c9dd9488a91707ac0e75489837a0e8c1f693bca9074e740de84a329064ef61d2819309f2144413e93bca90f198431e83a5032618a43b384f904fa1d1439e5483894638fc71d84a1093a0ce41dd8c731a9a43b2a3cc37d06cd4e769ce81bd252a064c13e93bb07460e941f284f928de1984a2d947387020d9aa37c6290c7a1d1439fc7670e7b1cfc2ea873ca8b748bc81e53bb837a063c312946f0c7d4e7624d81bd031e06640d181a12292128424e939d0f42)))) (q (q (ReplayFast.packedGroup 6 0x1c4a737c0491b5b36b40234e3da83605326f5c14d0426506c8828deb21ba4fe41f28c3f1eaa072c91c4def86e21ff26f5c149042630fc96f8f549ad74dec1c18cd5877635aa3fdc6ef02ca05a40b5822d2785128611681fe87b30e0c1b383e507460eec1a743918d124adc1aa8451089e1394250414d99aa053413fc3c3074a13e434487fa829b0f6413f814d19aa0e4400390d887230f6413f814d23b60f6400383909b9311441a684f9248936b616581aa87230f6413f814d072120561469248872330fc7a8861907224b7c03c85d3002e43241a8816b0472080c1dd815f031620521c8ce3d0c324ba41c9838f0722432413e925099ab0f6413f814d0426310600390ea987f18640d183c910290f6613f814d042642ec85f90b70d120f6485a8c2987862f161d284f90ff7114422a8342894314a46c543d9842642ec30c868928a23d2c25083d9217a1fec27c821b08a2126c22a847b21821bbc34b86cf0e8a1d9c39c47fb874a4c342e992de87b31a247128e290bca492c9868351216611f423a846f08f60e941ec8fcb218213e42e592490436164413e87428943186410990bb0d123894714836d072a42f41f483e50ff6126c27293db0dde43041c784a08ff70db410990bb0d12086c27c83a5089e115423d87fb21810fa61b6836102da0e9a13fd44504fe05341f44bc188f64ada3fbd25f0435128623d91c508a10fa61f484a121c21e161c184a589820da2250c40b25cd12761d1840787ca4b9a1fcc38328190fa610983e921b909fe0a690bf04fe511485a434988f2114213fc213217638a471286890c3209fc85e94511e960fe41a483a307ca0d9c96a836d06fe0df424d84bb27b6172c377847507b64afc86043499c4a38a41dd862506920db42fa86ef2182179c23d835486930d9c203834887f3084c85d8e291c4a186413f90bd0322063c40a827d036a0eec96d878506920db41bf837d0b9647149ff821b2182126c1b186ef27b50d261a7836708ea11bc1fc85ca84ff17941c092b706ce11d423783f92579053638c819f029a0f0c1d2862f0c5a0cfc1a18153029e151415a8695251d05b627c849b0435053610984a1029a0d24362827f093a05b400391b082db067c0c8818f05ae06dc0b681b504fa4f4c27c8533074e0f949f0449f81164bf224ec19f0d1217946a683bb074a18b427c865f08a20d14237847b0c26183c13c8712872347148df427f842612840a683490d1217ac0cf8391227239bc30c8191031e39dc13e81b505ae0efc24e821b278a1d0424d87670e8a1b3c36a862b04b6076493b827f223d12760cf81910a6637aa1c8c689033e17941c88def08a213e422cc3a507760d521c8c5e50d1218640cf8191031e39dca28827d036a0b5c1dd83bf06a20d541c6839108ea12949138dc90f0a172c73f8dac86930d2489a800723590d260cf8191031e0b5c0da947522b206dc0b68fab28e24e5491c414d8942067c3628459066e1a243fb8191031e49d413e82d71f1612748ef84f90a66147429483a5074e33441dd83c7178a11f4237847b088e458438783eb029a17349ef414d8d8a053424f8c3f19aa0d242f08bc10e761d94188831b059a09444b786cd12b12f066458311062a0bec0d58904829b1b140a6873b0eca0c4418e831b059a06245e0825102ae30a261fc6c506b2127c66a8ed90e761d941668c3f0d8e310276ccc8b06220c5417d81ab16912f161a7844f09ca001c76c838f0b95053636287670e5a322c36786d506220c4c18a8157047206ac0c4814d178a1a448cf416d833e0f2401b8035275e053c1d1862d02760aec20c816f02da49da8efc19f0d12114423e847b000e458680692e323bd3e2e0cf818f036a064413e86890c3239dca2883bb22c24e7427c83a707ca4e9491c8f8aa7c348e479e828d1ee9372630c8dc90e754e760cf818f036a064413e939ca2c3186497481b527a613e41d383e522c219629efc35106aa13ac1c791c5028a0ca40a383250312004a8b0d3df069e11bc8b092c1065247129efc67d08660ca41c991c4a7a706d49ced3c50ece086c24d815d0da91fde22c8689033e063c0da87f7093a37bc22884f9074a0e9c1e483e524723db26f7c47d08f637ba8e2c51d0a52172a8dfc6890e86086c2c885cb08ea11423fbc19f0942063c0da819104fa116434486191cee51443fb913722623d8c8df84f9073e4f143a087670e8a18ac10d849b0d9e17b41b051bf874e0f9491c47f7833e18643448e770776063c0da819104fa1fdc1a8834f0bce11d423791bf278a1d043d187850e8a1d94315831f0cbe172c1fe8658a37f11bc23a861909f214a41d383e5244e19648b085cb06524b028b0c4370ce2005c00a8277031139fe194831f0286051c73ac1ab00991fde30c86891cee0efc0cf8191031e0b5c0da827d094a489c32c865d0cbe19f421987850c560ca43a287410a3a0e4c2e544a586da18640da92750d120f941d384f9278a1d043b387450c5607640e0939b108e19ac10d849b06c21b3c73a86f50bde4f440a6820722411166250821308b246fc9d2913488b3084c22c839d0e321b143fb84a5228537263a2865b0cbe18aa252c331033e06440c782d704fa49d430c839d102a0eec1e483c7077e3da42528dc906a20d3c2e785d30bce11548ad869725c61d147f387410e764b0c24487850a71) (q (ReplayFast.packedGroup 6 0x4c363298796a5d309bc38a4307827e20ec41c87af0f8a01d418392fca5bb044c08b82c701494b6e2b282c1022d4afe2ac853ca57b0b2c0d7528f83da19e2944cb9d01aa2c8293ac6610c59497e344853308a118ee3b3863aa4570bc48efc26d04a1476e0da942297a306d40c58bd0a37f174400251ad8b2a103a8abc36d06d144de09581c700d5440e3a988650ffd0e461c8818ea1bf020400b50bd83460642841d2df07c13dae176829a97a32f440b44f578a66086a72fc00722cd396e15e829a9c97101c9fc4e47a5820c743b24e3d866e4b0a71cc33725c938267068e09065d38de37785fa9c6b1a04712c6b50e81388e11c81fe9bd708e40af4dcf885e4b026e4c5bf0b92050c0a383dd008d369e0d1818e99ab132c0594c7387920f0c7ba47f788be3faa39fc3c907863d8a37ac1450b7e050c2e2848f0141127610281fe87df07cc33c43e9816213a426543d9818a02921dfc00721050dfe950877c84271444a0b41bf8cb207e403341a1834600d20bec44106da126c1b4414d82fa084c1ec814d034206fc0c7837f07460e941f684f921b21a248ef437f8786189491590d8837f06840a6817d04261a241ec81bf07460e941f684f923be43620dfc14d037a0684109833707b20f241e190b5029249d20d0c14d02fa0f641bf81490342063c0d181bf07230e8c312863e83430dfc0a4814d02fa0f640d083a3246e0fb40d1945883430f241dd814d06fe05240be83d91a9a0e440d081bf87da51620d0c2130d1205341d384f908a211ec10d849b06fe198431d879b0ee6053433083bf078e06e40df81b507b205949dd816b034217dc37a86ef0de6396c403437f829a05f410983d90c621b141bf818f0326068c13e83e907460e941f684f91ea24b7c2ec873e87d306541dd86250c7e0fb49e78f5086ff05340be821307b206f485b83ed07460e9c1e484f91e96086c96f849b0ba64d3a0bec17d0426053424e87f7031d05f61bf81b502d208b40a683ef029a0dfc0da816502d605f410983d9078638dc71a8e391c660fa41e183570cc24e1c2fb836d09ba0d9c63983e50ee618ea0bec213093a05340be818f04261fde31284070c7d05f60a6837f036a05a4116817d07df0e8c1f2863925aa126c36a417d8d8a084c1bf814d036a05940b4816b06720d5c34483d90c620f240be85eb0cc24e1c2fb836d09ba1bbc1b383e5074e18ec27c877308a211ec72f417d82921a241c885e507024524a398dc9088e05243448451043611bc23d83631cee0e442f2817d25b90e4696f8f5686ff084c1bf83a509f2476a1bfc37f029a084c1ec83c3216a38d471c81bd031e189431f83e507de0e441f4c7fb21bd0e461e18e331c6e0d5c3fb437f829a0f641f4818f03460dfc1d1948707ca51cc85e8f57276a08e4867437f829a0fa40c781a30c4a18fc31e83e507de1e6c1c894730776084c1ec837f1eae0f6410983bb06fe36a46d28da7067205341ab8c73099a51e466a437fa5be0d9c73f85d906fe0df49748cd5a37e11d48d6439184260f641c843e9829a084c34483d9036a06f47148e2507220e8c1d2923707ca13e40d184511e9611d4237924700fa46b21c8ce251c520f247a592df0ba60e44986847508de37aa109c3d9029a084c1f490eb07da4fe486e83a307923d54a2e91030cc218fc0de90bb0bff052496f43e987b2084c2ff814d07b2084c1ab8e471c960ce41f48e2322061984a43863f07ca0fbc3fbc36718e60db437985f487d30ce40a683d904260fa485d83571c8e392c0da816502d205ac11687f709361b4c36a86390ee60e8c71193a122051fde8a4836922060db49c343e987b2084c1f485ffa88a43721f4c3d9042605340de818f03463d5400e8195070601e466a804887b305342ff83d928360fa40cf818f246e0f0c0de819104fa44c41f6928927950fa60cf818f246e0f0c1e481bd036a064413e87f70d123d8c1f491371ce639c43fd43e9833e198431587451b9d0f662ff814d07b20fa239fc68908a2086c3a0874308ea11ec3b2859122ad0fa60cf818f032209f49fb819f246e0eec6a68689033e48dc1e483bb037a06d41f486610c561d1471e83ed074e18ec27c873e9c7b3d946e7d23924460f94663874087d345147b583ed25be174c1f4835087b317fc0a6819f031e48dc1e481bd036a0f643fbd3bb09361fdc96a43d9833e0f6423e847508de11ec6e792e3029e4ecc7b74dcf9e4e373c6e691ad07f648e26f5c37d235917fe0a6819f031e48dc1e181bd042617fc9fb91348bff05340cf818f037a064410985ff283609f48a183ed074e449427c828d245e413a2ffc14d033e063c91b83c9077606f410993f71ed24b7c2e9937a829b38f42ff8deb0d1230a40a690e0a3bf11440b6c4552771053671e85ff1bd605340a492df1eb2068c1e4933b02da0e923fdc4c125ce0da421391de8bff05346f5868902920cdc71e87fb187e497c2ff84f9251e11422ffc68902920cdc30c85e1074e0f940e581650bfe196292fc149066e497c947c455277249d690f8f4ea4bf1a2430c844f0936509a3fdc14d1c7a18646f58689029251949be8c3f0292072c96f8f5b0ff63d5a8efc36904360e1c8e251db8982086a8dfc68908a2113c25891c4a35b47142e584bb043545863a0873b05ea322a8acc7430e723e2e16187649db30b243b24e7784de) (ReplayFast.packedGroup 6 0x28e426e823b06da1ea43d2879906560c9c19083190f9218a431583bb08360d446668ab30332068c22483c3078e36d41d3857f0b5a35240398079152911262f5836d07760d443d487a51afe4ed475e833b1ad20da424d844708923baa3e4c5f306da1f241dd862706a22cbca4a4b39a4461782597c3c3031e0e9c59d92411d852ace77b83c31d951f261d2823b1dee17b41b685c70b7a1f241ee92b708aa2acc779936108863baa559c4550f4e1e8c34686ef0d223bd434286e309362acc21f8eea95671ea41938321088e11f41128cb08f9308ec77b85ed06da17ac3d487a70f4a35041a893b51d7a0da424d84491dd61a243df84470d721dae5fd8ef488931e9c3d2843f28ea11549368ef284770db43d487a70f4a171c2de85b50e3208ec51c8b390e361d1c3b58ab30f920f746a0853708920e949af8ef288931ea42e385bd07ba16d46a0853714721e9c3d1845508924e443718d3d0d8e0d0c76447c9a56e2fbc597845506724d843e4849b087e0e9477547c994721ea43d387a31ae21b1c3e484431ae92fbe38c85bd0b6a14dc9b08b2f874a3bca559c7a90f4e171c2de85b51afa28cc6a2853d07c24fc41ee476b967208ec51c871d0e321ea43d3876b1a160c8418c829c8ed72ce411d8a390e361c642de85b506420c643b580d30a7a0a849c7476d8ed23c4a3b5c36d04760eec59c83510e8e28e43d387a50eda15fc3b59325165e0f0c5598cc11de52cbe51c8bef1d792ace59c86270786054c722476d86da0eec59c8351165e333426e841b0e961e64402876d24f22aca666cd910786364a597cdfb1c092ace2de87190b6a0db411d8a3916721c6c3a5874d156614dc3a385eb0f4e1e9459783c3276a3bcc34186b927220da2597c5bd0b6a14dc51c87a90f4e1e943d18ebd1d8a0f2434186b901f64e443718b2f0d8e4c92559c3bb0f522cc41a880fb079e0f2475e476d96721d2c26e87990836200c99f87b107761d1c11d8a390e361c7438c836d0f5216f42da8ab3199a14dc9c7835101c24c945d5876d0245333659c823b14721c6c3d48ccd01c2039c5d58ce985ce048a666c3bb16721d1c11d8a390e361c7438c836d0f521e9c3d2938f06a24c943638cfd08964e4435c8cf906763b12559c85f10f628e438c87a90b7a16d436286fd05fa099c130927d0c622acc29b80e7066e1a1c4e992ae95671ea41938321156632c404b8220967308ec51c87190f521e9c3d287990b7a16d46c384dd19d214dc6bf93410aea4bfc68680d30c5218ac20d85471b062ce40708ccd1769360e09d82b700624a92666c13905ce344255ac7a90f4a16f438c85b50a6e35fc2a392ff01a628e42ba87a71b0e1e64992876d0d921b1c6668d79015a02bc55a8bb5027a344609187b30b5933a63d287a904761c6419083191a22343467482a09a231e943d4823b0e3216f42da93411afe14f4674c7a90f4a28d471c4cc1840a19fc35d423b847633042f686610c461d1c3108d110e3a1c6c6c0871906420c6414e87190f4e171c2de85b519d2524c1ee93610a6d344638c85c70b7a16d4190831913fa0f746c09361053a14dc6884d8198da3c4a660c23b0bda1c641b687a70f4a171c2de85b5198219843128d4b07ba4adc6c185371b02143c6b68efa9b0711542e385bd0f4a1e9c6a583dd26c21a5c7898d6d8f521e8c1d183a507ca4d04665865a9983198431783bb07860d447618c6da8a22cee3d487a3031e33041d3423b8bda1c641b685eb0f4e1e942e385bd06420c6411d93b51d7a0f741b48b3b1a960cec6b693911b024d0414e8d0e96771e9c3118621260a312211dcd930bda107c38c836d0f4e1e8c3cc85c70b7a16d4a5086230e961d343a3862104763bcc63689fd26c24adc1f08eeb0a6e115401480431b062cec289850701f6110493c84d1100952861b68351077618bc0cf8e4484771c6c3a38ef326c23bac11d92b6a93f0a3c0c9549d8f4a1e8ca4dccc70e71300e1b687a70f4a30142f885ed180552660c48016a92f08540a852e3833a4b8aa4ac14f1c894e462de85b5088e14da9b7d3371e092fee3778ef297b32f649b7934127212f663d487a70f4a2fec9a0871b1a1a343c2f78bd897f71e949c794930bde2fec38e8bd6a9271e9c3d28d810e3a3412688c7a70f46360c9a08d10a9230cac18c8167039d337e9a087a50f46337c38d8cdca91f3c1c1b88edaa91b1ea43d1832b0632073c664c4050ca91be619083190df2332414d54898dde1b3a921c689248552162608452a9070cd4002547f8f521e8c1ff8654a8fb0eec19f547b82ca3a32a3ac45f087d51c61e283a2a8df26343198986a8d3064c92083a6a8cf4d040c9545d90ca2012a2dc84d0fa5516622a8340991f4cec7514c85991e1ea43d387a3190932463198c90a8a34d040c854418dde1b42a19c3a90a6d3866757828d1c31509e26492d4a84713241b45417801e0d9a9fbc38b0c1d4fd678187691e094f8678887691e194f7e1479250a7b7132437453d3a53e49f29e5c0af00d1303e3d487a3181d4f160038e7ca78706749fb53bb89f209f439e4c978dde3b7a647d2410f521e9c3d18c8f0c66325a9daceef1da20dc475e53b39dc63b2c1b88f10981f4e846078c12a74b0cac1938321063236f46dc83711b694e8692087a90f46315431a8c58a73b206c43c534f833a053a99dc28f0405))) (q (ReplayFast.packedGroup 6 0x351c69987472482521c976461f8ed6187c54a85c70ed6187c76e87a90f4a16d41dd83c91b822cec2078f13140b19841f68d5d0c4e281495d4b3b8f4a1e8c318801d00f201240ca8d8103222cec9dd8f1c952b3b743d487a307460f941f68f131ada195430c8f1c8c531dac11d85c70b7a0f742e185eb073618a454a8c3b8f4a1e8c59784f9032209f49a0873d15652a563d487a519fd18a6195832113b6277454a8c3b243e06ba30fc23b0bd61ea43d285c70b8616f430f862926c20f741cd8a9519ff18943138d2a952b1ea43d28d150c463462314c7a70f4a08ec3b5861f0c521ae422a8a95256a093c99b8ed5000e3a0a54ac23b0ed6187c31487a70f4a2a5435c4bf78946110254ac62908aa17ac3d487a50b8e170c2da8a95081e2fdc3308cff1aba346c313839b068a34ca5fbcefb17ee110267fc19f17df0fb47204a958f521e8c2de85b506420c6454a83e50cb6489c0da86190a6e0a740c98bef268235b4679c625271d2fbe7828bf508812a5654a861929392a562da85c309961ea43d2832106320a741d186250c4e0e9c6bc8d0d26822fd2314c7a90f4a1e8c2e185b506420c642ea867f0d021a0c265829d0c52195432b83e5036a0e8c1d381930c4a189c9a08bf51af118a62de85b50a6e17ac2e3840f1dae18a433083ed289e33cc5fa46298b6a170c26586288c3f1ea43d185c70b8616f42da83210632187c2ea867f0d021a0c2658537053a063c0da8657081e2fbc314cbf719fe3c6230fc76b0c3e0cdc7179361265a17842e385b5031e06d4314840f17de30a476146298f521e8c30c8c6d0cb62acc9ca461f8f4e1e9435c84550ed608ec3d487a30c3e31b40c78191167606d413e84f90cb61cf41f28ee307460d845598a9517e9187e3d387a50d7211543b5823b0b8e16d42078bef1df6064413e861f1d860f0c19e461f8f4e1e9435c84550f460cc4246932d0bc2187c314844297df063c502c32b064206d49d09239035d1dae11d8ed1140a3bd43b583e517de34f477887a90f46196c00381cb1cf934f611d87a70f4a198451c85f50d921bbc77986bb040a07fc7514bef8f521e8c2ea86551de219842fa8a390dde1da477986811ded28163b583e51da208ec3d487a30b7a16d41908319140a175434286870caa3bdc14e85371de251845ec4a058f4e1e8c3728007049e39f23b5ced1047617ac3d487a70f4a1e8c2e385c30b6a2fbc2078ef10cc228e468d8a031ab628146ae839b191e1dac2ea8d3d1dea1b8c24d83609ad706d40de8d909a7b1b1c1b0476b8bc24df43b54c8f9de23bdc30f87690e8e178477a867f1de52fbe7688bef1dee001c73e81cb190b05a41168c8e97df18649a393c484771ea43d18cfd04762fbc30c86570caa06d41f293471aea4c4a5f7ccfd06560c641b985c70b6a103c69e8c85039e052411d85eb0b7a35ac9da908317dd35ae64281b50f521e9c3d286611b0e521c313818e9a7b171c67e85b5081e08ec1b685eb0b7a523c7788ec306a20f8469e814d1e2934f63d387a306560c6434286e5247201e40e78161002d08ee67e823b06da17ac2e385bd1dee4ecc6b592b708aa0d441f08ee30f521e8c1d183e525da0d6432d9227088206d42ec8f05032638f46fb4cfd86da08ec69e8cfc9ad70eec1a88ab29a7b0db469e87a90f46186432b83690936489c1f281b51afe35d46b88eea9a7b34f46cd836d06ce0f949fc8d6b1d8534f61b9836d1a7936a60cf8c669a7b1984a008d83257617dc0da816b02ca06f469e8e8c9b370db41b98ef12802198495d85f7036a06f40b58d9182ca39f26bfc3c706e60db46bf8d83029a3bc26c1c66128020da495d85f7093606d40b586d302ca055c0a68e7c9aff0f1c3df8d7f0cc23c526bfc3330d121efc1b9836d0f521e9c51985f70bc205ac30c8f1528024aec0da81bd28f535f60da8d758f4a1e8c0c993bb074d35c63d287a303264eec222462989f21cf21e3c7a90f461864205865486e70dcc2f683c70be608ec1b68cfd09f21e943d186290e7934f634293328c5317ac1908319053618a4a1d4cfd9dee0d9c1f283a319f30eec9bd8ab2999b0cac19383210632067c733476b8d0a1daa660c053000932c602c801497f7017c0024b39833e068c6d444498b7a0c8400e8023022d0dce59c87a30f4a0f1c27c83730d0a1ce430c87a70dca1cf413e85eb0bda17cc314836d0b8e16f45fd8449049e32c49f883e106a132c673c819297f71e9c3d1837316721a149184b3986e617ac2f685f30c5208ec1b685c70b7a3bdc9d98331256e11541a883bb07c22fec3438b3897f73b8c78283a306b2110254ad36126dd0dce2f68a3904760db42f5837327663c8495b86ef0d8e115478e936108823c121b9c3c709f217b451c87a90f4a1e8c39e827d152a17542ed868117f632c477a837324de19541dd939499631bbc3648c9784063aba5fdcc971db92a563d283c709f21e8c39c86190b8e16d420787a5078e13e43d1873d04fa0db42f58a950322064c1a881a3036a48e49d24bef86da0d449da4a958b8e16f41f081930c7f06d491c43738b8e16d420785ed14720f1c2ba84dd04761ea43d287991b363bd476f8f1524aa0dcc6ae85490c7e1ec4172887b0ef51f2642a929f0ef511263d287a30b7a16d419084488c531ea41958327029206244a644498a724a1c39e43c78bda) (q (ReplayFast.packedGroup 6 0x1b1437183630c2e34ac60284dd1dde1bfc42e86c306ea2fe46a3437588360f0c1ba4bef8b8e335c3d287a9156605c46ae87a71b0e01dc1a585bd17de179c2f183dd1a8e4c943638d791ad2482c1e18c051d812fbe66b87a90f4a0cac1908bf91a8e30f45f78029079206cc72281a718d130f63d287a70f52361c03b8cd70bd24c9430b86c706c635e25f7c3830bca174c5f74bf999ae174c2e385bd07c20f741a380290bca2fbe6028c2e95670d2c3d487a71a122acc61e85e895672acc0b88bef17cf18841d14ab395662fbc0b88d7c956728e42f18bef0b8e335c2de8d0907ba05c41a58c030f521e9c5f393e11566335c3b4871b264a0e825f3ca390bc6171c66b85bd07ba1ea42da87bf0a6e2f9c7608f1107861c6c6a04be78b7a335c2da87bf0a6e173c3d187a70dc628e42e383dd0f522fe438d8ab39d962acc5f34bf98f5235641b18bf897df2fbc6b4c5e31806335c77781711ad64aea5f7ccd71c8a342475e87a90f4e2fba684c34b19ae300c2f285e71a123bbc77987471dee35a477a86ef0706360a6b4c7a30f4a17342e7873909f2335c3d386e30f7e126c2228eea9a1335a451c85e702e20d2c6018d7f1a1235f478e4d098ed21c6c78d87bf1a123bfa6bfc1711ad21d1c6be834b199a18b49b8924e9afb1e8c3d285cf0b9a526a6b4c5e70bca05c466b8c030b9e17343d287a30cc218847778f090e8e3c4439c84f9074105c60b883e5287e0d2a617d2df1b7905c66018cd70f521e942e385bd07ba05c44fe8c2f0c66351a0b8c1710ba61744195832706420c641e183c9243e36d2617cc030b8e335c2de83dd185e0f941a5832b064e0c8418c836706da35a419f929a9ad3171c66b85bd07ba1ea419583210356330e0cf8c46987b0e2c30b4bdda54e20e20b8cc0307ca0d2c66b87a90f4a364c7228bdd00ee18cc2bf8bff06ce0db41c18ebd02e20e2c777477599ae516475e41718f521e942e38cd70b7a0f746a383cb079a1e9c6c382650bd605c42f494590d1a1e943d387a91b0e01dc3cc8d690d7a136410287b10b5a217c37e877502a606949d84bdd87ca0d2ca1f8c0319ae171c2de83dd17ba30be319937897bb335c7228ebd0f521e9c5ee8bef9de617a430b836d067e189c0a9869506812f7666b8ebd0b8e16f41ee83e50f521e9c2f18eef17ba189c5f3cbe71a8a17cc19f4bdd99ae3af4722834b0f4e1e940a982050d7a11543b5d3e706810d2e66b8c030b9e17343d287a306961cec13e876b2482213c0cf818c909f2fbc722476b86420cac0d58cd70b8e16d42078c030f521e942de876b18ae357433086251a6a0f742f2938a8ed70c8419581ab19ae171c2da840f180616f43b586271bbe0f741a385e517ba4e2a3b5c7a30f4a17342e7834b0e7213e4190832b0356335c2e385b5081e300c3d485bd18aa19843108ddf07ba1794661434b86420cac0d58cd70b8e16d420787a50f460c641a58e451dee067c3b58c5718b21c7414e8c2e8ed7335c1a58e45033e3bdc190832b0356300c3d485c70b861dac3a38ef30bce178c1cd9345276a198461e476b8f521e94427434b98061dac1a5484f80ee18cc634434b86420cac0d58cd70b8e16d42078c030b7a35f49d08d63199a189c3a38ddf07ba0d1c1a58bdd109d35f61c88c029ae3117c1a04407880e0e9a6adceef1de63af43d487a70f4a171c2e185bd1b0e3014377839b1dea1efc775848f08be35a26a8c7a30f4a173c2e6873909f218cc1d04c039cb2067c6a88e591ab63c647838cd71de2174c98c8bd909f2300c1d292df25dd356e3d185cf0b9a1e9439d827d2725300e66b8ef11d860f0c2e385bd07ba354478387a90f4e1e9472c85e927720cfc22a8c030d7a08140a981510c4617cc6a24d518bca3b0c3d487a70c2e0db466b87fd1de134f62e993d49a67174c8df4d1d88024b5268dc657244134663d387a31a5933263d187a9199132460cf8e64990f01dc3d487a51922321a68ac0ff014d34262e787a30f4e334c3714cff840a115435e4ceba4ea3c3431785e30e8e3c6a66ec02500d5336e06987a30b7a16d419083190e32144c149853b054234245f8938e99af174c2e89348967718946754a959bee0c8418c829d0f521e9466d8cdd0c42335a3bbc027290517fe2ff876b87da49044058e408bff18c41ce85ff0b8e16d420786610bd61a343d487a70f4a0cac1908d5d1ab61a3c6a892bb036a06ac2f48c0f0696189c69946298ed617fc3148777167633fc1dd8a9499ff1e8c3d486550c32196c0da81cb0c3e3a4259dc6290ed60f9498a8a95803a0cac1908079035601223bbc6290bfe1dac54a83bb16760f9400e877700f23b8c024819518d92cee3d487a30caa18647718c6d033e390254ac5ff0ed61ea43d18a950caa18646b68ee2952b4e543b547778f521e8c3bb46298bfe1dac31483e507461bde3d487a307921bdc6e287778c3235f432b46298f521e8c32d8655036a1864314924f0def2ce463646299b4e371430fd467074917fe30f876b0b8e16f42da840f0bfe0f841f5c3eb152a0f246dc43eb86560c840d783eb07da28146ef43eb86560c840d787a70f4a1e646df92ef1b320e8c0d189fd07ce0fac62586f7189117fe2e385b5081e17fc31446f78e8e1d3c37786f727d21dda2ffc32b063248e42ff81ce940b1ea43d28a04952b1ea43d28d1d1db6) (ReplayFast.packedGroup 6 0x187e31487d907ca198c3d285c70b7a0e7c287851526823be470887bf0c3e0f744fe871b217a27e471e8dbc8c3f1c643d487a326c23c243a3807727c23c1c32d81b50c3d1f6633187190f4a0c8418c83a3074e4d5c99483c90a1e4d0438d8dbd1df238f414e89d68c530c8419581ab02e218a433187a90f4e171c2de8ab5140a183c3ec839507ba4f3c1a38b39181629ec4fe8c4703b218d4211866b06a601d2502cab506420cac0d581710c521ea43d1938b140a0f9432d9344940b28140b8862915663c440aa8663173a31b49094b9d98220e8a55acab3140a05540b886290cc60cac18c81cf156a05c43d487a70c22001c0b593a31c812ad69c58c6d1e212ace33187a90f462acc92c86190cae06d41f28d749567281466881550b8e16d41958319081e073c9bb47d982e21ea43d387d8940b281455981710c523a140b886290cc605241f283a30cc60f0c1e48c2f1d812ace0b88629140a3a1455a8ab30cc61ea43d2832b064206ac62b8be718a92ad60b886290f521e8c9a281cb0cb52ace0b88629271528163f0866302e21ea43d3860f06da0e543fe8e728fc305c498d466382e2198c3148eef0f521e9c72287ad8c221bde0b593a28cc7198c0a481710b8e16f437b8ebd21064dea37bc6f70fc23bca37bc3390dee3bc43d68eef0cc228e40b8823b0666198c0a487a70f4a0d0419f845507961ae45028681191d28163d287a70f52361c2e385bd07ba351c0b8845509b21ae4341867f0d022ad477b47e186721bdc77887ad1dde19840b8823b0d1a0d049c385f50d1e05ac6ad47ad90b23af472281710f521e9c307836d0c2205ac3d2814f02a20cfc1a082050c4a189c22a86bd1b0e1a4c77946f78f521e8c37b86570c323bdc64286628f33067ca0246638cc60cac18c81cf2626198c37bc1b508160f1c96a8ef709364b9c0c992eb1dd5199601193c08cc739f492b86631cfa19940de8ef08ccb1ea43d193548cc739f492b86631de219946438e7d02e21ea419986f71dde198451c8987191e4ddc66846f7a78e19963318ef102e21ea43d385c70b6a103c33293f71ddd19961f292ba8cc739f43d487a30cb6102c92b46058992094227fc7a70f464f6a1a5cd0701aa2cd20b8ccd7069605c43d185cd0f521e942e784ff0e763bdc32b81b50326063c14981a31c0a34f46dd44ff8f46173413e87a902e2332c32b434b8b9a1ea43d181710caa0f9498a85cd0f461ea40b8865507ca173c32b81b5293a0d2c666818e86971e8c2e687a902e219541f28d73069613fc6f8819f18d90dd61ba8d4489ff0c8419581ab0b9a1ea43d181710cae195402c92ce87d71ea43d28d4286970d2c3d185cd0f5205c432a83e50ded0d2e3d185cd0f5250a40b8434786560c9c190831907924d9a0d2c5d30ba24b920b8c1a5068e0cac19081ab09fe0694190832b03560d1c9e785c30b8e06940b8860506960e6c2f38cd70b6a103c190832b03560c9c0c483470b9e1e9c3d183eb181e058437283eb0b8e16d42078321065606ac3d487a70f5a198c7778ef31dea19843778c668cc70f246de8a051b710fae2e385b5081e3bc478383eb1e250d2e2e985d125ca335c0b8816b034a0db430283830cc60d2c9c38eee8697069466b87a30f4a173c2e6834b0e721cec13e84f906da0e0ca3486639de21ff4761434b8b9e4ccc66b832102e20694302832b070617a40d5834706da4f3c2de85b50a7a0c6419082a1065606ac59c87e1247a0d2c3318ecb249e0cfa331c769264a4a5a1a5d3591ded069666b834b034a39121a5ccd70b8e16f41a585e50bc60f743318321065606ac3d387a51e26396476183c3033e312c3328c488cc70d2c3cc83c306420cac0d585c719ae16f42f283dd0cc62ce4427c01d1a651eb64fe87a90f4a171c2da840f1bbe3764661884e8f330d2c190832b0356171c66b85bd0bca0f7419383192536067c331832706420cac18c929b033e335c61d47758f5a0de2332c68f0685198e4fe87a90c2f311c2ffc63307450d2e1a585e70bfe396430b8ec28bff198c33085fe8cc70d2c2f38e530c2e3b022ffc32b064e0d2c2e38cd70b7a179c1ee930506420c642ff83c307924f3c6da461786961e9c3d2816d0d7a08140b8816b02a117fe3d48c4709ff4f3c59c43758f4e1e946a5862318910d2e0d28e591cc2394c2ff836707ca174c2e8832b064e0c8418c83a30792487c94941a5833e50640b8ccd70f521e9c6018171156601dc1ba86610c6a069430b83911ddd06961ba8c03156601dc31a817107220db41ba81a50c4a300c559866102e20d2c66b85cf0f4e1e947228eef0bca178c75e8ef30eea0d040a9845f0d263bac6af8363089d069660183750cc2335c3d487a7034a3bbc2f28617281e3af20d2cc03156601dc1ba86350cc219940b8834b0b9e1e9c3d287a30f3213fc1a38d3519022fa46a5836300c209943718d3f173a1b1c269857b02720b9c73286ff10aa218494f93b10ef60694675434799ae171c2de834707b913fe559807718060dd431a81710f4e1e9427f8d5f192a016400b44ff8f521e9c30b8ab300ee300c1ba863502e2174c2e887a509fe347c5fd8c7e89ff300c1ba86611b2e2acc03b866302e20d2c1ab879909ba0de43618d511e220e843b784ff10750dd6559817106960d5c66b85cf0f521e9c3d287a31b0e35745ff826517de))))) (q (q (q (ReplayFast.packedGroup 6 0xcd40b887a90f4617840a4948d1a350636196823b066a05c43d487a506560c8418c83ad268206342f081ab053a256c4e9862313ad063619683ad0bb2063438d823b265e0ec4a41823a831b0cb41d693410c6208ec195831907d6101c0e783c7075649940ca818c880f0fac19683ad26821e9c3d18d2d065a01dc3b48c9103190fae1968077075a4d043d487a506420c6431a829d1a190f1e6b18c86875b0cb41e3874700ee1da41908319053a1e9c3d18d01051e37dc75886e30dca126c1d686610c6a18cc75581710f521e9c307836d0c2205ac1968321051e08b424d87a50656057c1b08e6d1d3605841b181ab263a303a1d6c32d0e8e08ec19a81710f521e949c78a350a62178475383ad28ea10fc2038e94878f0cb40b887a70f4a1e8c1e386e307d61aec10284491d6211a6147820088931e8c3d386e30c6208ec19a817106560c9c18c8769147201dc9978623089209440e789c307560ea451885e0889308ec19a81710f460cac19081490bc20eb40d58c64878f05c43d387a5078e0fac35c86bb08aa0814196849d08d20a3c22444698b8616d47588e95272e4d842348eaa893b0cb40b887a90f4e11241478eb1272e1da47559329103e183a234c85909951126196938504023ac21f5c32d1e364bdc9c243c78f4e1e8c372822d078e4bdc64b43c78f4e1e8c372832106320a7431881710f4a16f42da832b0d721aec22a8d19039e48cc05783c707d614ec6fb8c7887d708ec19a85bd0642009c075809d02324cb496143c7a46618c499b921086e708ec30d9220867b08ec30d947e865b05c43d487a7067a0dcc1968f1086e70cac19383210632399c1b983eb1e3a1ea43d2832b064e0c840cf81ab1d6a088c6104373867a08ec3d487a307760f546e281a3031e49d40da92b11e310cf61b983eb1e3a1ea43d285c70b8616f476583c71e220e6c9d984491e0a123c22f833d1a46188469044499d960dcc77185c70b8617ac1b8839b0892126c11d833f06820eec22a844d0a622a52224c23b06c20f9419f83bb079e00946e2922307690fae1b983c707d64d849d984691d950fae190832b035633341b98eb51e0a1e9c3d185c30b6a0fac30f844909963c8462e86c918bd11a60b887a70f4a1a0ca2c86b887d73c1430f8bf4878f1e9c3d481710c2205ac7348ccd029d0dce1b98b2f1e210dce1e3823b06e6186c78c8661147217540b887a70f4a3ad41f58f210dde1b2478e849d0d750f1e11d83730c360f1a1f5c3730baa4cca1b9c32b064e0c8418c8eb506e61efc782861f1e3a0fac75a81ff045a13fa1f5c20f1ccd0dce75a823b28fe3c643308a391e420dcc1f586c70d9211a42248f0488d305c423444498f4e1e942208cff03fd0fae11d947f078f3c64330834686e73c841908319053a08eca3f8f190cc20cd40b887a90f4e3c743778a331a1617846fb868b080221121a3c5f506da10041b3423b868e08ec31485c70b7a0dcc1ee88591e220eec33187a90f4633341d1927507ca3c64646818e86e718a41a3823b06e605c467c4373868e08ec1f58373140a0f1a1f5c347187a281411d834706da0f1e19f8eca86e70d1c11d81710f521e9c1b683730c1e3c421bac7a90f4e0dd21a3c6290cc60cac1908bd9068e00042ee8bf903564ccc5f7804b1672257c1e48c60868f2f6431483330cc605c4002801d068e05c43148333000a008c5ff85e1078e0cac190801d035e11245ec932f0cc61ea41f592e72436017439b8b1f1b4638540d1861687d718a4199800500462ffc99983c706560c8400e81af17b24cbc33187a90b7a16d429c83eb243a185c0d18c6097ff1e943d185bd0b6a0c8418c8bfe98c3198c0a68dc297b3171c2de83e117b24c1400e8bf917de315e03c804498ab118c2214c498b060b9c9654c4785ce1df261ec23b0c5205c43d487a70c1e345c67e8f109877126ca044c2fa53e1df25cccb1d173203546724c118a6603b258fc7a90f4a301467387a90f4a4a243118b9b01aa2c7a602cc2d15ce03545a54c03957a2d4c06c8b46878f0f1c3144bff8d120a6c29c873c97f7111c29c4bf98f4a1e8c2ec85dd0e712fbe3d287a306420c642ec85dd0e76039c14d4be98bb2177439c80e90e752f9e03c801497b3171c2de83e125be0f725cec0fb25a21ebc3e94b3b8cc23bea597c1710f521e9c9fb43eb8f521e941f58c4518c6188463043eb832a1ea43d2921707d508ee3d387a902e208ec307838b0c512ad613384e10dfe27f633587d9909a21721a3d37b068d187e0b887a70f4a4e0a203c171255108ee30f840709f21f640b8823b0e3218a44fe8b2f156a0e0c66f4b2f8b8e16f41f08a058c5205c49bd49fd880e198c3d487a50b8e16f4195832107ba28141a381af13fa1c6c6258d47074618cc6b69306940b171c2de83dd0c3e101c27c87d9268205c411d87190f4a0644502816b0bf22cec55ac62906660c8418c92f2940b187c20384f90fb21c64314833306420c649798bd88fb31c64195832706420c640a4829d03122f62203c6630e3218a42de85b50fb2101c29b47d98cc60e943ec8a050cc52ace1d383e519a64b52502c65b165e09f467947d9940a18a40b88eb68cb7064431387268c3f18a40b887d907ca4b5424d861f0cb62acc1dd835508aa2ad421f8ef8956b4b9c3144ab38c3e28161d286628cb7187c331923f1d81) (q (ReplayFast.packedGroup 6 0x2fee138826902cd06c62ac858717f506b60d6831d036131ee00c801309ca10d41514c6d800607d40f4806698d30794211866a98cf0bdc2cc864b0f2d318e13384e101824d4403a4c6186620ccc2dc85bb0735317619b833309ca132a61ec2e3024930e61de83c1107130de19883351843159c1ee4c1f84ce1bf260ec5130885303e27584e306d12ffe17a85910dc21e5a5fcc02508020ed25fac81f0cf62fbe21b801697c3186c20283b497b309240b44bcd8ebe1d942d7855d0f2e1d0a59dc55d0ec52ce61ac84448f7f0be43df4b2f8e7a1d0c3408764963f0bd43c94b158caa2a5632e8a8d83da4b0251cc36725aa1e8e2c387a2940b0f1419f49c3a8ba1d4a42cc50f088521162b48118903f10cc33d48098ac20a8a3fdcc731ef11fd62ca87948fc30b0402247bf8b2a4c323d6c27701611ea62c4858f08a51e9e1b883408f4b14bc10d47a389ca0c823b8c5970b3219723b7c46706811db61dd80468e9b138c39bc58f05451be63c086e28dd3195c32e942502c91a8e29783b68d17007403c93cf008e0b2c08a46638caa016432b4629804a18741db461f89ce1c5230bc5a30b4e16a438e82db220517de2618687089d172e13c88088b8f0b5412a87fe8b87098434886fc8b7b164417a86e10f2516d627284f3016913fe3238678893b4b0433c84498ec61864203ce6b0ec90eb66a684950932130c343855908a50dd627a871686c31a8c16485e1068f18643b1433d8ba61842122c55b0ac211420c0c181048a059a03bc0770ff50cbe03b9430865701dc743432780ee471214cc07705310c8603b8d8a863301dc69842a580ee4b1a151c0770b9508ee03b832e84530a3c1498fb8844f0a8c18882a4831b08a418d822682e3128c1b040778f4e1ea40b88077031a1a041938e61033e08ec2248f08847701dc0c68681068e0c9c789823b0c3a1e943d18321063249d41dd832b0e7a0edc013829a86570cf411d80770c3a1be40c68681068e0c9c789866114723abc78d84f90a6a111470c8d56864f0d1c03b818d0d0208ec30e92430f521e9c3d285c30b7a0cac19383210356088c20383ad0dde127472c866118ce32d46c38b390c4e1a541ba8d6707aa123a24ec49d080e0eb4377832700ee0634340832104460cac0d587a7033e083c60f449d880e0eb43778321065606ac1a387a90f4e3ab471886611b510eb60b887a90f4e0eb471887ad1d551126a0c8610875b08ec03b81710f521e9c3d287a3075a18440b5832d0892080c13e828d0e7a14d46f844498f4e1ea40b8861102d60cb42038239263638a21d6c23b00ee187437c83471ca60eb49c5924d065a08b49b4816b29225072203c32700ee0634340832104460cac0d5823b0c3a1be41a381710f521e9c78a8eb1192239945f0820f02d6307430886611e190eb611d80770f4a1e8c755820304fa0a3498b873c868f01dc92c840504750cf603b823b0c3a490c3d487a50f463a9c19e8657036a064c13e828d0e7a14d4706433d847601dc30e9243067a3b542da85c30df2132c0c686811dfe3c0c1d68ef90dde1ea43d3832706323bec59d85f70bea35dc0b5836d06b22f3495d93f304a10cf611d80770c3a490c0c686811dfe1be478183ad1df21bbc19e8b3b068d0eb63d387a902e218440b5823b00ee1874921818d0d023bfc7538e4d065b067c5f0418d847601dc30e87a50f460c8418c87390e7614d414d4077847606342ea8cc9065a1e8c19583210632101c51c8077053a0eb4756862309fd0eb6203807714720cb411d87a306560c8424e932f0c4611240d58c5907520eb2224c32d0892101c03b8a390e961d34311932f06420c6414e87a3065630e439481af0082010c2898029151a2e7458a449da482101c03b8a390c46063a203c449031a101c33f832d093a1d1c757871b0e3a1e9c3d18445093634ba24ec23b031a12742e38df6893b0cb424e87710ede0c8418c8407053a1ea43d2832b1a1a18d43198c7b19ea073c0aa80611726093c3d287a71a1e1b1465e825b048204943ef87f4893b0c8418c818d080e0a7433f8449065a1e9c3d28f131d5a1d1c1478d0f0f4e1e8c101822d0dd2080424d86930881101e30b8f15080e1b2430f832d04061272203c61f0f4e1e941908319053a101c687461f865a185c1478eac880f185c224832d0e36101a30bc32d0ed2112421d8cdb1c3a063411d85c7804e1774a414449831a0cb42e384490d061a1c30b876d1e35185e2e3818d08921a1c196849d051e1d1c30b449d893a3ab230bc32106320634224829d0b8e1a1c19687a5065606ac61b819f19221da472c44498b8e0cb40c687a90f4a0cac19083191df6112433f8eff053a3a9c3a3828f1a1a18d459d8c7b1df21f840e745c780ee28e419687a306560c8418c85c70c460a7475384ff851e13fa2e3c3210632063414e868300ee28e419687a30656188c3a392f709ff06ac61c449d8ed23ac2224d3f51df510fe1a58bae880f3c549b28eac87d7069c0a943c781ae2c4a1d8cc7b18fa1c6c63c43ad8f464d0438e8c6486e70cd4984418d831a0cb411d833502e21e943d1832b06420c6414e8373075a17840d5895b12de1c744b643ad831a08ec30d832d075a1d1c7898ead0f4e05c43d286bb040a11a419643ad831a08ec30d832d1d5a0a3c1908319053a0dcc3d2832b035630da1b9c3730476) (ReplayFast.packedGroup 6 0x2074429939b0dfe1b143cb86311a3e49dc59886490c962c9457a858107ea001c0e040958e8a099c27087490e7a1e740a1814714ae16dc09b85c906520c5c9608b3103ca108c9d8830f10c204849a580950dfe49dc36286310f2d02563a2873d02860ca42e492c1166217b458b886f10c2051c52b84e104ce050411f862117321d3c3a9868f0d224b4404a92fc8e9f13842e285b7028617242df83170e9e153c60f8b290d8a0d143cb83dd07c60e6c01083ff19951d263ce8143028e295c0a08ad1047e16dc09b85c906520c5c3a4879326da160c54f85eb25822cc40f2866106fd2a7e0a0814315a2160c3ce814714ae04dc54f8b3103ca108c9d8880710c21d3c3804a9f8282050c56885830f3a051c52b81370b920ca433c86310efa21dc43d887d254e4ec438081d70e9e2bd43d8864d08322c923a4c79d0286051c52b823f028204dc2e486c50e9217ac37f885510c24a7c9d881dd03ae07945758af516620fbc32586310ef24db23a4c6c5047e1e740a1814714ae04dc2e4832925823c3c59881e50bde188c9d88ae115d6218437e85c30d1a483c57f4307855e1e743a2814102862b4416c814714ae2aa411f85c5064a04dc2e48329060e1cf49b6850d25821c5438b8f0f16621b14346866103ca1de443a887d10ca4ec43a9825f0a9e2bfc3578b288a1b051c0a2850d0c1a004a286c147028a0052281cd2b0c0e006a183c7450b8a16dc1928317060e1e5c3c987130c321a043a0430782820514281423f8b6e050418b81450e320c1c3c9823f0a071b6c36c80b6876320e4141c829095508fe18385bf063e1c643b18141028608fc14180db01b21c7c56b42838e3216dc18b87930d8a1e540a38143153a0a0c28183b101ae29542118419161e192458345038516138413385bf063e1c643b183c70f3a14342818147026e050c2e48329087e1ec42f5885f25821bf43a488070e96035c52a81e5161d1d2e0a3814114c207945c742838b7e0c7c38c8763078e0a2c2db83170f2a1e4c362874b05052a760a081431722035c58843c78282050c1e3474b828e050c1d880d705c6295457984230c962c3a1d8c147028229842118419171e19245c3428b8282050c0a28a9d01ae2a92141c2fd06061434281813709c21ec442f83b0847f1c642db8317060e1e4c36285bf063e1d8c0a385c90652051411f92c1153e0a0c5458d0715623414681826709c21d2c6a487cb25a203dc97e4283828e050409b828305162aa406a8bad175e29ac5788baa953f051c09b8143028a2c3459a8b3314ae2a7c598828305162bc63ce826709c207949d8874b90c20ec63a386fc847f1c642db8317060e1e4c36287950b7e0c7c3b18141028617ac1d8829105060a2c3a5823f166603545d6423f95521b140a3813702861e7c13384e10dfe215442e88610fe221349d88d2d087e34bc06a85810afa295c5928b2d047e075c32986e115e134be3188147028229ac63481d71756192c5b34d2d8c62051c0a08d1f01aa29ac6348419175619245cf4d1f8c62051c0a18a5718d21064598864916491d2e2df831f0e321d8c0a0814319f61d2c59a4cfb81aa155c5d74aa98282050c0a28aa901aa2a7a21fc79f04ce13845ee86fe876318c40a38141026e050c0a28b8d1516341c5868ab11a0a1e742ab826709c21bfc42e885f109a31a4681864919e2160420c87b0860f16fc18f87190ec6051c0a0813702861724194814526da1e6c21f8d1f171a2a2c6838b0d1562160c2ab83b119f607940f08d0317ae4b04304860b1a0a3364270842110760c1c3d780f700e133ee0a18b0d0b7e0c7c38c87631a0e155c15d8141171a160c17381451562051c545879b026e17241948cfb276221f4430927d0d8a34b468192c10bd634bc682860719b2108426f88069a5f16fc18f87190ec6341c0a28ab109c21d1c3804d2d826e4ec442981451562051c54585c5064a108c63488070bd6138438a8d0499f705045c6858305ce0514558814715161e6c2e28325026e098c12c826704be2f5c65d8d05193e34ac68184231a5a1c5467c86c50dba33dc93e8cfb099e4fa2696c5eb0c1a19ac66c885109be1ec2695c5c90652348e30492c0876316fc18f87190ec605040a1936d087e347c5868d0705762e342c182e7028e2a2c3cd85c9065218c433c8d030c6a079421183b1028a2ac40a38a8b02822e3409b8329062e073c6918cbb02c22f5c13180750f5e1ed2691c259275a0492690c4c9049e02da21fc14102861c8438e843e9a3f05040a1871b078f0f1c5c94d1b863e0ca40d54d199c060f246d04d1789465022687c55b27fd34366868fd908c2438a686c45f08c63f3a685c13b027e04e4526800d158d34260718cff8abe045a67ec793180e1e5a021c043108933e613a86af0e2d33d62408487054533ce127942c99d70da421392d499d30b141104ce7859a079c0d44ce5876e10941dc4cdf8ab60f8266dc4290cf5335e0d6895e99a316643c9474d884a1a24122868904361d342284ccd88c2110a665c61b07713326306839a9987051c0a180468c0b0c940a08317028a02c430280b2997b1e0432a4cb58282051412780b0992f051c0a08064992b051c0a0840100c932461068200991f05040a29388991b1c0c35d4c878e8e18ba642c0f902464cfc3e64c81a5fa1f149ad4c7f8b0633a263ec2bb0ea5))) (q (ReplayFast.packedGroup 6 0x2cb458742fd8286025406b88eb11d205040a282fd07de169c54e43ef828e050c06b8a5515e6108c3d08577051604dc27083ef10064cfc61e43ef82860c7c2df854916260fbc3b142fd8186025406b85b702860c5c17e87970f2a1b143288a9d0e9e152458983ef8e560fba3a7c0950516138413381470286035c52a842303ca1e840618577026e0c7c2df8329100e1ec442f86fd0d1a1d940d592d88ca3050c06b88eb11d205040a285a796221d2405b42fd828e050c06b8a5508461e8447588e90aee0a2c09b865107de0bf454e87491616135466742fd89c20bf21f7c14311d623a418f85bf0a9215145898b0906971a843b242fd828e050c52a842303ca1e8409b85ad1a9201d2061c1470286025406b8a5511d623a4145814105fe0b9c17182df26da2bcc58084ff16222c3c54e842318c502560a08143012a2e341f78d0301860b9c171936d09fe31e2061c143012a2c340a08b8d13a2273c2e4832907de340c33c92c1080e0d2c15d85570c62051455880c31a0a138413382fd028e2a2c11f81370b4e4db42c1877d10f621f43d893b10832075c678864d18f1169e2e483290cf2051c5458141171a04dc27f864918f233c40eb85810832201a2d1c583188d112672a8700880f0c7c2df844887df02540618d05028e2a2c0f28423028a2ac40a38c631515030e17e8095139e27440a28ab102862c340a38a8b02822e3411f85c5064a04dc18f85bf0b4e030c131825904be2f5c65d8c9f1a562c44681936d0846160c1f787650e26172c1a586c519b2155c26f8c4887df05145588143161a05045c681370d1a1abc3558cf70696154426d89c285fb02544e789d102822e3411f8143063e17242df83290f421e6c3ce8d9d1a064db41a5872b080e4b02061c0950e9e169c17e81451562050c5868147151605045c6823f0b8a0c9409b831f0b7e0ca418787ff02424d2c2ce886519b2168c5eb80c319ee0fbc3b287170696181c68184230c4601cc61a80290365168e04a874f0b4e0bf411f85a28e9f273c4e88141171a050c17382df26da2c4465d45a7828602545868141171a0c7c2df82b30576327c58b834a8b4705145588143161a051c5458141171a171409b830f0ffe4d2c432859d19b2172c1f78cf709b62bc22ced34b0242137c42943ef8d1a1aa41a585570ea50bf60a38a8b03c207945eb8d2b1a05025611f8147028204dc0a18aa9012a0354156892914d6249c17e859d0b4e168c26d84d509be13845d38ba9172e2eb41f7874926da1d3c54f93b103c207945a188f917552a7e2e2814104c6097c5a18b730d5e172a3a7c5c5064a050443e886f0ef61b14389868d0d522a7a3a4c5c50b6e0c9418b86d90e2a33f438943ef8282249c494814305aa0b6c5be8b1126d90bf60a0809501aa249c0a38a6b12520ab4554823f064a04dc0a1831f05fa2d0c0f0826307de4db45988bab0f42108c3a482d516fa2c445d685ef0e9e4d4c039808901161ee45b992a70e021a34115474f8282050c18f8329005200ac0d98c028e93098c0f0830f0e9204843a74b31828e05042e48329165b19e43b9c649093f13fc03443ef9552098c0a3814101aa29ac0f082ad026e1724194879b05b61d249d8830f01ee21f409080730b3e108c3be8bab0c6219e217ec141012a0354493814714d624a4554823f026e050c18f85bf07de127c17e825904ce097c5be8bad16e634ac5d5842316224db43b986c50dba2ea42bd877b10f61ec467d8b178d561d923b9c14102860354494892716224db40a38a6b08460ab42e28325026e35ec38a8e7719f62ebc39e85eb0d1a3c7c3a9886b10da21343d8877318d12c462e285b7064a0c5c36d871519fa39da24fc287093d2bd6192831704a113fe2e483290c9619e224fc09501aa0fbc0a3814114d608fc09b8143063e17242df8329093e075c0f28b67175613fc33c88f90c6219343258b97173e4db459784210afe1d8c3be8cfb27d12a7e3a98bae893f025406a8141093e2dcc554814714d604dc1f782ad26b61f14187812110a62e5c47c8bab063e16fc54f87650d6a2bc45d3449f826e025406a83ef055a4d6c3e2849f15512bc604692fc953f025406a814102860c7c1948baf14af188c0d58c0291f31724194860b2581214e210881da5fa1d3e07b807287df05043d0879f175634ac5d640959552051c0a0813702860c7c2df814515a2295c16c8095166a1d941f786ab0d522bfc0518b290552097c04784db1b1a1d245708d2b16620794640474983c232021f7c5bf063e050c04a8b350ec61d94340814115a20b6447c88f7155217241948b3304ce13841f792c116621d24395874f05522bfc35985e08e9f050c0a38a5708460794133879f026e0c3c0908143028e01d452b47498286051c52b83290b92025459a8aa91666099c27083ef25822cc40f2879f0b7e0c7c3b2868d02822b4416c823f026e4db42c18281276221f4430877d0cc21c021f7c14316661e7c2df831f0ec61d94346814115a20b640a38a5711f223dc09b85c9065217ac60387010cf2218459881e527620aac0d58aea860f16dc18b872b271a33f204ac14102862b4416c814714ae2aa42e48745055e0c1c599826709c21d2439e80950bd61d3c0ee81d703ca2bac57a8b310c960fba3a7c7450e7a1384133879d0286050456885b7026e0c5c9d893d110c2) (q (ReplayFast.packedGroup 6 0x1b7c2ce8ac30c3a17843a087650d621acc5668ac10146023c0fd8dd08457050c04a80c301b2036c0a088dd11b60c7c2df822b055e0aa456b8ac10eca0a2e35983608457030c04a80db01b205040a1857526da15cc5658653157e0b5c3278631028a2a6446e88db0ae22b3c3a48ad504ce051c52681b315a6108c0f2823f026e49dc2f68ac706c60d2c2de8ee102d2001c74741b3812a030c06c80db0282050c2e483290cf206cc2ba857326da192456541b3812a030c06d80d9051606cc0a0814311ba236c2e483290cf24b042038ad7055e15243ce85eb028e051411f81370f6216b441c886d0f9620343a9822b158e0dec19c82fd15aa34ac00d42fd8d1a05040a28143153217142df82670d1e4bf46628acc84571a3414581410286237446d85c9065219e4960840715ae051454c8325063e140c56a82670d222b0497e808904550a2e0a0814502862a6426f84e1158e140c56a41b38186050404a80db01b2050c46e88db0b920ca433c92c1080e2b5c157879d0c62051c5268145153208fc09b859f083210845658ac70a1a1934281936d157e2b5416d81d704ce0dfa061c095047e051c0a0813702860c7c2e485bf06520a2c0618913158a298448887ff05fa2a7413381b30b3e108c20c8b8f170e19e4286864d093a18c49b68b5d078e0b940eb82bb06fd06ce04a828b05fa2a7427082670ffe05040a180c3158a152c0a38a61047e04dc2e4832903664db42ba87b10b5a21ec32886790c621df417f881c8ca3025414582fd153a138409b81410286030c562854b0ffe06cc9b6857510b506ce04a828b05fa2a7427082670ffe05040a180c3158a152c0a38a61026e172419481b30b5a194433c874a8ca31ffc04a828b05fa2a7427081410286030c562854b026e06cc2d687cb1a921ec442f82671222051c53089130b920ca447592c109fe17ac2038b5d0e020f1c0eb868f10a601cc5c48651170523ae0a080c30ffe025414582fd153a13840a18ac50a9604dc0d9885b8b5a099c0a38a610e971d2c40ec7cb1a9220720d9c09505fa2a740a0814301862b142a5891112260a2c18f85bf065215c428585090ae62e2c5c3850d171e06cc42d864f11d60d2c3b18a57078d0d2e3c0834a91d705041b183ff170617b4776434b8b8a16dc18f85bf09961a243a0834b08a1216e27081411222050c56289130b6e0c7c2df83170f2e1e5436286df0b3a18743a085e10eca1acc34686b116d6307c5c4808b25f116762db85c9081e12fc77341b38186050404a8573170e14343a5857117160a2c17e8a9d09c2099c488814714c2050c56289130b6e0c7c2e485bf062e17ac0d987970f2a1b1436f86ff10be16745c18363235a18743a7d38d0eca1d020d9c5eb01861d2c0a08b8f012a050c488814714c2244c318840718d20f1c4288121036514362e483290c9219e217ec7ff0282030c4888913012a050c286874f05fa15c42ba8b8b0e924db23ffc14101862444489823f02860c7c2e485bf06521e843cd879d1b3a2e3c9b68b9325820c1c3b2474f8282030c4888143158a244c04a828b0b8a0c9426d84d509be2e245c58b830e924db4281874b0ca21d3c38a871719f21b743548b6b16f60f1c15a808b04be0b8442d474f8a061d2c0a08b8f0a1a051c5308329062e17ac3068b4104c601cc3dc81210fc621440bb866b02aa18c431a81cf16b919460a0814714c2050c56285c90b7e00a401692191709140e2e483290a0514360a0814714c21724194842308422e3c5c185038c0e4b0217ec0950282050c0618ac50a96051c530828b026e172419487b10b5a21b46a487cb05fa2e3c9608d2b0c0e2d045c181e104c6214a17ec0950282050c0618ac50a96051c530828b047e0c7c2df81e505fa1a343b283c70367188c6018141028e29840d983ef805201ca0d9c31f065206ca17ec14102862b1418f85bf18fa2e4c3b286a90d562e245b5825f15e1030e04a828b028e050409b8143063e16fc0a280d70aee295417e936d0f360fbc587842301861d8c3b28b2f0d1a18742818a9d0d521aac5848af90146151426d808f100a376c410851108d5140e2df831f01861d8c17e8b2f0c3a17343b2868d028e050c04a80d714aa0fbc587842302824db43cd85770516172413384e10a1a19442f68b030a06050c04a80d707de2c3c2bb814105fa4db43cd814714aa108c14584e1047e04dc3d8887b17e2168a328c1371dda1c042808bdc8a1b1bb40a3814314aa2c3c21181370b9216fc2f5860f0e02217c3d885038a8e151458292351611030e28181470286025406b8a5507de2c3c21181e502820bf49b6879b018615dc145823f026e0f1c39e85491e2e1984787850d153a099c27088070f621d4442f87008a07051c0a1809501ae29541f78b0f084607940a082fd26da1e6c0618577051608fc2e28325026e0c7c2df86310efa21e443d884d0cd617ac2d38763078e15243d884e1153a140c38b45a7863e16fc30c8b2e8a071a3443a886510f604dc0a185490ea61ec415a84db15f21abc58443ef8282050c17e936d0f36030c0a3809501ae23ac4748577051608fc2e48329028a19e496086310bd6101c3be83c710ee21ec43e8549254e0fbc2818a9c87df051c0a18a55026e099c27087010f621d4420c93b1160e075c3268af285fb051c0a1809501ae05042e4832905fa) (ReplayFast.packedGroup 6 0x1d942e6865f0b6e05042e4840f06960e043078d850d56371c6f681ab1bea08340cf8b448697380c6fc83c30bfd0bf67098e0302822ec4145c6350c660e420d9c141028603bc04a8e1f0366028c311831f06520a2c38f81ab16a50a2e0a081b30146188c18f832903562d1a0d9c141028603bc04a8e1f0b7e0c7c3b180a30076363c5d78b930a961c841568bb903660a240a0814714e2079409b830f0faa03ec015802d0c5d06ce0a28141155e24c4499825904ce2e045888bb681b706d40a3814107ca01a2051c0950282050c0778147063e17242df832901461d8c70f80db0cf206cc5d78b930e421dcc5dc41b3865217240a085bf063e028c3b18095028603bc70f80db258219e42db83170e8e385c1458b8d1226244438d81b317290a2e2db8141062e1c7c38e8929124e2ec40d9c7930c864e3206dcb8f17561c7c5da40a38282050c077809503660a2c05184ff1742194c17e40a3851606cc0a080a316c614345b440a3851606cc01d80950282050c077831f0b7e05141a5861901b60d84555892b125a2ed4051876486c305042e483292582192448f891d080e2e9206dc6190f0205040a180ef1b1e17141928147026e0c7c0a287450aae0aec3a086810e26385c1b08649170e2a9c5328ba305ae075c1338691061e036c5b743618576155c1928147028204dc18f814515562e3c5368bb305ae075c1338691061e2dd406dc7d501b50d2e14581b3012a05040a180ef05fb18ec709428b836602540a0814301de051c18f85c90b7e0ca42d38b2f0cf218745c78ba105162da4031818b003a06bc5aa428b9c06051c0a1805f07460eec0238d18836700ec04a8141028603bc18f85c90b7e0ca41f281b30516169c59786790c3a0bf45d5428b87ca051c0a0849f07ca051c0a08bb50e5601a42df831f02822ed43b2892d125605145558767028606d431e8e1301470a2c3508b750146022c6e341b387ca02540a0814301de16dc2e485bf06520c5c3a2873d036619e43cb8bab0d0a1d0430e82fd9c060e7c5cd83e1003a325a0d9c7450e7a0f9404a8141028603bc0a387811c3637d403484ff039637cc57a823916fd036e112808901f100ee04a8141028603bc0a385c90652236c5628ad111ba00ec56986792582101c56b871f1c3e1dcc39e403b8282050c5688ac501de02542db85c90b7e0c5c06d81b315ae1c7c31086231c3e2b2455e873d0f2e1a143a0861d1c060f8401d823f87460f9464b422b836a018a0d9c141028603bc04a80db1c26198470788dd11b60c7c2df87630eca0c1c56c8b2f0c6a18cc30e83911c05036e0a18141012a03bc06d8ad70b7e0c7c3b186190eca050c0a088dd028a2a6446d828b0d422b0456680a3011e371a06dc65f0282050c5688ac501de02542e283250e8a1c7c3118e1f157a1cf43c086190e82386c2e786810e26385c56a86910dde2b04061ce0f241e184204ac5c5064a051c0a0813702860c7c2df8145047e025406180db01b22a6452681b315a61e840f2842304560bf4318834b26da169c16d87630efa2b5c43a8879253e15241578865109a200c3a9866b09c21a342f5871715a90d2e17e86310456050c04a80c301b6051c0a080d9149a06cc56984230f42237446d8137063e16fc1a5836118d221443d885490a8a2b5c56687630eca1cac3504361812a030c06d80d906960bf41158143028e050452681b315a6108c3d0823f0b8a0c9409b831f0b7e17ac1b086c50f021d8c56b8549055e188c40288391806219495387530d1a1c5c56a85ef0b862aec9078ac086c317ac1a58143028e0504526842303ca1e840a28a990b8a0c9438a8ad504ce17b45638143028e05045268145153204dc2e485bf01821f1c3e287af107201cc2a3854500522b2490c8acc85fb08ac0a180950186036c0a3814101b229340d98ad3084607943d088dd028a2a6446d823f0b8a0c9418f85c90b7e0bf43b28ad70a920abc1b0936d0e7a0b6c78b86210c6619845648acb1e1e0f1c26d84d509be13845668acf158e2b541a287130c021b5c1ee83ab0bc10f1e0a0814502862a642e281371006201c94f825904ce1dec5618ad50d8a39da1b0c143012a030c06d814101b216fc18f876515ae15241158147149a06cc569842303ca1e842db81370b920c5c3cb879506961a143a0883b0c3a1ebc3108ac907de0f821a5c143028223740a28a9911b613542708acf0e922b5217ec22b0286025406180db028e050406c8a4d03662b4c21181e50f4223740a28a9911b608fc09b868d05fa2b5c2a482af0ea621b43d884db09aa13845668acf15aa1abc3a48ac126da097c30b42fd8456050c04a80c301b6051c0a080d9149a06cc569842303ca1e8446e81451532236c09b831f0b7e1d8c34082fd0d561ad43598ad5159a178413384e10a8a1cac3d8936d05b60a0418742fd8b7e0c7c3b1822b0286025406180db028e050406c8a4d03662b4c0f287a1028a2a6409b85c906522b04154825f05fa4db459782db0c3a0c3c09092d100520f840d78ac9005e300a17ec14302822b042df831f0ec61a040a38a4d084623740a28a9911b616dc09b83170f2e1cac36285e10d421a9c56680a315aa1514047843f0cc23792115c0950186036c0a1814101b223740a28a9911b616dc18f85bf062e15c42ba850b0a1215cc567936d159608ac3cb87950dc2)))) (q (q (ReplayFast.packedGroup 6 0x20fe0da941302a120f61468837a806080a40ec28d2499201e1e186f08e6f0ee467287369003090c3d681668fff0bac0b447f18b76170424c47d78f021ce23e5c17f02cd1ef63778ca08ee7011c16580488e9f060c0b3474d8216029a3a5c1450286027a3a4c2f90f291cf62e785cd059e0a9439d472b8aba1d72326c20f0c991be610783fe8dbf110424d94768daf1e0437243ff87fe054236ac2d510011b462e7824f0f0214240b386e50972180c13c87168d67085432646b18dda1a6a351c5590ac20eda350c20f1c4519a62c586548c9f4cd4327466794720ee2285c52f0a161d341dc465f86da0d02328c3e5284d193e8ab8340892f0e2ca114495892e16e424a464d86861a7431381528c7b143c1e183a116720cfa31dc50f247d18a614793928c2f083ca254469841e11a2300c3d7054517fe29d803a8b970a441004225827a08921d6c4ef0759171e09c8c488657007c195423f827e08fa2d6c2a90b8d0cbe01d832e8b4f04f4439445b8d06116a1a5c1d90695167630c928c86c31aac1b042fd89c20bf22a4c55718f915062f3848d256d14fe30c8cbc8a1b138460f450b8c3a1a8a284c6852509141634286f88a07155c41f44ff84f220f2021c2cb0085127e0128c94893b0bec668443f89e2172a1bac27b06e9101e2b58d9487ff05ac250816687df15042d7853e878f093c0b443ab89ba17b437f4361859209d43b085b90e2d0d2e31b866a860f0c8c18e82208483030412087f10f810bf613386fe847f0aac0ee93b084574bf423688210f850896270826726b906be01083b681df1a1c261845281b7101466540958ed21b5201dc1430076051c04a81950455025606d803b077639fa01dc23f012a05040a180ef028e0c7c2e485bf065236840d781a300760f8468c8a7a807705040a180ef012a08fc194831f035e36840d1814714f229fc17e871914a20ab42a5803b0aee05145238325073a187428c88370fae03e4044808b011a29dc53e8e3504490bf60a3831f0b7e1d8c70f871f150108fe04a8141028603bc11f82fd1c0600941dd831f0b7e0c5c1db83b30c3a186c3b18e1f0fea330c0a38143063e0ca46d081af005a068c52c8aeb0e362bb217ec3bb028e050c1ce8d19003a011a11fc141028603bc04a814701b606540d18da10457007402240db812a05040a180ef0b9216fc06d822b1c0608fc1f0422b831e00940a3814104550a2e2a4871f0a31036e04a8141028603bc18f83291cfe06bc6228c2d01b6380c314831f0b7e1d8c70f871f1895036e1d180db031d06ce2f187030c1d030e2f187030c21028e28783a4807702540a0814301de00ec05181b30516030c17e8335060e1cac2df831f0eca051c0a18361069606540d18da1004201121a5c5c50f020c9438a834b1c1e051c0a0831f065206ac52d8b570bda2d241e38da1005a4df419f8df88697050418f832906950d8618f814106520d2c20343078b7e0c7c3b281410652384c3308e0f060e0d2e6f681ab033e241217ec141028603bc04a80a303660a2c0618e0305fa1e040a68e1a85fb16fc18f87650cbe16dc18b8e130f2e198470785e30e06183c1a582fd033e37b21a5c14702860c7c19483bb1cea346217ec5c90756007464b8dc9070246b2061c03b01860ab414581b3014605040a180ef012a16dc18b82fd0f2e1a143a0861d1c060d841a58621075608fe00e823e8757050418f85c90b7e0ca41f081af16950d2e0a38141063e0ca45d78a7116b2152c1a581ae86c30ab40a381410c46068c5d78a710a962e7217ec03b01860ab414587670366028c0a0814301de02546c785c5064a04dc0a286310f02186470d87410b9e1a2434087131c2e0bf470786ef0cd2199c5d68aad0a961b44a4482d504b215c426a880685fb385c156865f028e05040a285eb0c1e0d8417e8bad155a2ddc537854b011631a4a2d80f886c30c9418f822285fb051c0a0814505fa2ebc5388aaf16f231a404588510faa2ae217ec5c5028216fc31086910d1e2db49488b7081870a2c0d980a30cbe05040a180ef012a171419282fd0f02186470d836117261d0431185cf0d022d1c3898e1717221a4437780c316d50d861b081b305fa18641458781028224440a38a611226028c01d8095028603bc2e28325063e16fc3b284071c1e1c545c885ed17060f1c6d0802d07562e121e3c5c5028e050c2e480210f7a0ee41ff839a8757050448885c90b7e00a49be83e286c306cc17e8141028603bc04a831f0b7e380c1b08765078e0eac5c243c78c32050448883c326fa37e21d5c619028224442e485bf26fa0f721b0c0950282050c0778e0303660bf430c828b0f02028c0a38a61084600ec5c6854b028a2a946c785c5064a04dc18f85c90b7e0ca418b8b930e820aec31086890d022e14704871307c214145c8802909c24a9217ec03b02822e342a58911028e2984489828b0366028c0a180ef012a16dc2e485bf062e384c3cb86611c1e0bf430e872b17260aec3108b8507c20d2e0148b9c85fb1a1418f85bf0e9d0a2e0d980a3012a05040a180ef063e16fc2d38b2f0e7a1874145834b17290a2e0a0814301de025405181b30b4e0c7c2df8b2f0c3a00ec0a38329055a0bf42a5828b14e62e74014802b035e2d6a145ce030516384a1a5ce131c060d2c64b801d1a3217fa1a5c3291c26198470785bf063e) (q (ReplayFast.packedGroup 6 0x62c5c24a5b833e068c6d245a5803a04fc09c85a514c615a4418c0c50225169609c813f043200742d282c114c2062c52e805f14ca009406280ad022629a42b2855f14ce368c535843d073e3b922d2c13f0272045c2b4856b14c6189c5384219803a04f409f81390b4a291452d82cb1c56086453145a5803a01fc95e8053010201fc012801d027a04e4550826d001a0a942d287ef8ad2044c1ef809918d5169609c8b4716922d3409e8aa1004a00745a585a5051a02b45a8836506b23a5a2d2cd9f07923802182c91112260012145c905120e001210cc13f0272044467f81170112025c04c8a6b0ad6297c5338a7104324a1c53042198d2a16a42d28309060a168438f875310c621a441887ef10460864236828d0676367c502828a9b77044496d80a49b0f00fc6c34db99c9e37841068ea89b6b10c401f856907c136a619d843d1d7d368e05681130abe11326d0c2f31975295e165823b03de295a6cec0e105824a1a52bc1f1002523e623b8d828043008452b82a30c0223e242dc26910b5366e0e48bd89b33027c0528565022d36566ca8d979b2e144428991bc9b2f470c28a91b69b2b41ec838850f20dd364e6c990452076143c81c4d93a53a145428990f69b234594829851522a12fc65f8915d209e14548a74bf197e2144c287904c97e32fc482c4d7d8d4635f26c7c55b075214f26c6d0430ed240fa3fbc7f7226a44ec2318fe08fef36343fb8fe69b1b119c230915a9b170aa46c24d878ad2045a6c2c25d27a11fae3f5887c9b071a0c2284d8185e207b411d4d7f89e21c3a6bec4e30e6d1f5e30c87d69af702ec05a4d79939a0d7c4e44d778ab2138c2c382a29aeb1ae416482209a93352495b4d6d885600526b5c9f919ae188c4fa4d6988c2258a6b3c26f0169358e085856c9abf0f0c4f94d5d819202d2386c70d09ea02d40598d5b85e609426acc59701711c8e28787229aaf0a7417480b89aa3089c14e82ed01d9352e2c887429a930d543d184509a8f09a413980b49a8b174c13882750c29350e4c9899706b226726a0c2c90445202695b835109c6202269fc1a712b934f6075858d01e134d64c389550c46262a699c14900091cf618e873c8b8f1e6c2e3450b8c3a142a646c5e3191933462f18cd09a63052471e434b882e0d2a697c145028602846e64d2d81fe03aa695c2730445349e22a8d149a3f0ccc90f4d19857e0a6a683c1491a0b0cd49a4449f804a127a646c67f1919340e25193fc99fb0fb4220944f06760e8a67dc007216533e627186e68497092c0e3816899e307dc33c4cd98946447230dc61b26fd334633f87030d712e661008b990e4d30762308c1c998b0fb49cc4cc38a26475265ec7690e4532ee135825099430bec3cb4bd18d821aec3518bd0992f006400a81f50311325625b838899031ce43a082ef053531f629c803a989712443604c49878a0e92623c28f1921311641284ae8b9708342e54c1f8a1e50549934c038a1e49822ffc56509210a7e18b85bf063e0a7c2ff4bf18a2245525eec2110b952f5e147883697a313b42484bb983e229ba5dbd2d70df92ed62c887949767067c9344bb185264e125d7c0c900312dde5bb86e2975b1c0c0d9861503ee443a5d5cbd1290d2e9633f8ba4975349f45d3c1250f671ecc43e43b388020d9c96a836d0936111427c947d07652e9638186be97471c0c3714ba18d7e1aec3aa8490973f0a3c82c4b9b8d821ae413a861e97331d1410286c0972f084487840b7a84e02dc03083c6972b13241b54b9385f2194c3fa4b91897e0da25c7c2430f95193e22f864e971b0a34101815d032502de12784c92846059c00880b6901f1bfc4078378971710241fd82a2970f2db47de4b81878a0d0a5bfc55d0a712df618a81aa96f70f3c0d1927496f301e40234aab86d6102c0e5942d2822505c9e54667851a485224fc49f0ccd05f6230817d15552dde37382f50fe9199e5fc84010ccd2dd62dc85c107ba1a2a5b9c26f0e2d2dc61f2863e952b14fc54a86710cf92dbe0b78af096bb099c5ae4b6d833e2daea03940a96d30f940354b67a07a178c8204b6385fa2d769a680c096b70d6c19f4b5986be4a525aac82308d51f9e22f87e69687001c85c4b41800e413259cd0fd0bc643e259ac5e720692cce00390ba96630a346484b2f8f021d0a596c16f269d2c5e14690bc96270a34924911296230f3c1a14b0f88c22c2e99184409613072c3744b03841a3cca580c3cf261d2be622f87a695eb0a4c32d46b388ce1aca579c007217d2bc6106815095db06d41e345fb8dda17ea56bc06b0b1a14ea568c00721692b360cf936a959341ec1469172958f05a41358164958b0a340c84799849e1e62561c4b90a09193622f864c958305bca4b4abd849e059a558c19f1a4d2abe23087a6955b109c00a4aab88c20d02554c1ab15392a9e2d785bb081d2a7e0f5823a952b17343c08a950a7d17e61b8814f261e18942fc4a9d808a01242b4811495030db4a2c4a7f8b124afa53ec0ff014129ee260947694ef10941ee4a7387720ed42c3855b0a7529be16281aa94db088c16380a094af050c0a380449473138c24c49338a224a541af83a6925b0af4111492984e6028248fc10b014123e6085804a91d70e9c1af844490e70a349c9485381ce214a42dc2e9047518061e886008fff0ba43ff438987120da2429c2c10229) (ReplayFast.packedGroup 6 0xc9400d8145028202c418b80b30986094419b8d33004a006c19b8c8f004e05140a080b1028e004c0b580b3064a0c5c261825102c205242db85c90b7e4b94034853d081e18649be829f15e2371c40e8de6853f398c0a68e42804f050c0a2847d0141006e14f801b004e32d445d401b853e006c35b802702820514058824f000e245c697401b853e006c0138cb5000e3a2a013c29f06ae181200dc29f06ae1814458829f06ae32d401385c5064a051c2e48329028a179c2f1839b0035009e2508cb5053e22ec0a081450166126c65a85c90b7e221c0008003003e009c2ce83e10d4a245c1aa46a5800e39c47448cfd1cf5128614f83570942181200dc189003512860a281410166126c18f8317053600ec27c844512150a7e0a081450162290c14f8dd509421a941928141063e0514302867f01661b7411086f508aa118435f85e71d7118162e285b70282051466a429f89421a940a081450c0a02c4059814911ba08b424d8923053e22c45238a49116e3aea524c777247637e2523c6050d4a290c0a0814501622374059849b045a05249fe88b11bd2291c0a68dda948f1ddc91d8dc6948b0c7c18b829a910f05040a18a44853f05240a08143053e4fc44438a459ac203b2443c149053e179c2e485bf004e0f841aa429f910e0a7a521c143028a0284491c9170d4912863528143028a1284050891788aa1bd60a08145266a02ca250c4a10de91d2e1c0924a8deb379c0a08145016208b49fd8dca8943128410682111cb912860a08145094202c235bc141028a30ec05946a58282051476986a5045a02c2352c60511ba3c040a483330286051449186f514863774050874b0d6e1a942f089171161290e0ff820d1c911bd677e86f528563772491c145028e4bea458c29f0282050c18f831711620a7401380ea922f18740a68ee6922705aca4b4887a6fa1874443429f8b6e0a7a485c141028a02c4059824f09923a040038ed2920f0f240d18c8691bb05040a28d209187008c07648bb800e3a0245bc14d1d8d22c62db831f0b7e0c5c14e85370075221e2db831f0b7e0c5c44348ad8026060c1cd4887853631f23ebc6850fad120e2418489054522062b58118909702b400c48198bca1852409c4ed1cad1f96276844e8eeb05ec0e181648b5713a4277844e8b53139490445a185260a3c81944fb8c32443a1fac313062208821bcc2b7055a30b21a5c6e70f250c36397849c8613124427d8492860313742f9877500e905de0bb907d198647420bbc13723b2145483f41378a22143c8444111900a0216419851880b70214054805b027604fc09c8a4d11ba236c08880510009044609d805b0272021409f8a4d00162aec040807f11b6342c46e85ab0b520c3418485a1157e0d2c569811110320c040bb8137110105de46d88dd06f2204c3f28177037a0fd4440481186b20fd2088c1390276016c0428d0b027e29340058abb0b5616a418492a7101a212c565811110222b6436286db15aa17cc37f484b827604e446d88dd027e330452643018bd64b02088c80d254e016c09d8139157e021409f8a4d00162aec685826d0b5616a418483010b4218e440886c524fa21e440d83f506b22b3c08886dd0dfe2b52408c13706f217ac2f98ad509ea4ba21a5c13b02722afc09f8a4d0b5616a418683090be20d2c0bb81bd0cd62144408800706f10d2e2f888db11ba1f8c425834b11033304565413786b202b456741118bd617cc56a86dd0c3d021609d813d00b622ac09f8a4302722a64456804f0009016e04282f3026e016c13482c7047601fc45b8085058e04f409f8d9d05e604dc134823b110e295c461405b916e22c40428111117622dc042813d027e0b04483888110fe230c02d8004920f22ec45b8085027a01540278830910f07a40094111824e36640884831843220c4443800491872924523818b149522ee45b88b1010a0bcc09b82cb14ae0c8c0d448b781520212458c085015204f409f8079003a220443f8004910f22d40c588b8906322dc0c588ba843323044618004810b04e409e8085116222bc9728218810b031404245a585e22a7a145c43107bd02160428219110e169409c856502320b2c011828a8b4b242c4438831001a002c0428219027216941a78e27256e010c2f38b3f16922d141ba8db90be62d5a2d2c0ad0272245c08c82cb120a241c2d2844d122610c41f14917815a15a42af8109089a35bc489c13916a22d245a58b531b522d3a485c26d058e0882443c08514b520c610c8139027e221c44292e48b4b03940024085843204fc09c85a5043209b44188917020a04dc09c8085054a08ec17889231226062c48549238272007c96183051237062c48449178272241448392c29063086409f8139007a169644288872585086610c85a502720a2c48b87ef859600f46b745a58432169403c89168b4b16943f78830922f04fc09c89168fdf15a42b285a5043204fc09c87ef122f221444380048fdf04e4006834f14c21fbc48b833b1232246c00249179246248400247ef922a245c00245a5843204e409e88b1115e001210cc13d026e04fc09c801d04321694522807f00a22a8c0c58aa50582216c6dd45a58432009400e813904da169403f808100a2003415287ef14ba03140898565069e297c530833b1706062c5af4a619b6606747194a5f9712062c5b24a5d96c2))) (q (ReplayFast.packedGroup 6 0x28410e85d900020edc14e80f102922fc46c9820506c70d8c0cf88e086c7067c4b1896b12b6136455c87d1254e0544132816f0e0108764b38a2b142227cc47b82b709b200c409d80fd0fa21f54953882308da0cec4f18363053a08744e743638f3e0b4c008894b03b60994187421d8476074410e82650022252a10ec79f02920c3c37e82d50d8a09444db40f78002012c2ec83b70ba60d542ee8451062609c41398269043a0a7407880f712ce233c50889f311ee02340188f2f044b0f0c79540f78002012c07b88e111fa237c45588e711d21e7c0ed82d50556089207bc5d306aa365407b8363079e27dc4638379138e03643d5436392c600c44f740f781ee0d8c4e580d91e823d0c31d8f4886c700040468461043203647a142c5805600b44af40f79e5e3cd428a8f22818703dc06185670ad6277207bc2c501360634945832304e6247c0d440c3858a026c2ee85d30d7209d411080f709f2030c6b181ac818729bc471813b1142026c16285dd0ba61ae413a822101ee02243468a490b7616e42d785430bb20c540e881f103ce07bc0d683d70a06030c309871528460d8c50c8a35248e1e84211840f1072195c36c8a248a07229c28187d510da152438c871f053a224a061c09b14920b142ee85d30d7209d4110808901ee228447181f103ce07bc0d681d1062a04ec34680c306c7140c3e987d50f5e21b42a487190e3e0a7498089d28187174c04d8e510bba13e4228868d0b7616e42d78543143228d43d084231072289492385a906c6030c26548e38ad2228447d88ff0f3a026c47982c50bba174c35c82750442028407b84f901121a342a18149000206b45378e5100820f5c18a81e703de220c47188df027e108c41c88f5149623b452680c304a2239c055815701da2912526c5bb0b52491a525c36d002d22860f98a6e81ef228407b85690ab623da07bc2c50bba026c2e986b904ea08840d6810b01ed228616285dd0136174c35c82750442022407a88a1145e156c4ee48a181ea292428187d3035a29bc3d780f703e207cc2ad88a125a228a2524c029035920e62b8843d099e2d5441c4a458bba09140a485d90536343c5f8409b8aca158404d89dd835a03de00080471772012a04dc565148a23842b1896d0ac2257c2ec80010096156435185bb0c4225a404d818d060e1abc4ee84770cf229241e783c92002436c07b939320de09f40784a4994920f2c7a94a4992da18844b489670bba17641e1839f1f12258428786490e723e4a1e5c5dd0bb23de431493931f5209f43a0409b8aca2914470856312da0aec3ce855912ce15844af80010096176435185bb0b5e0224245848308f2026c45a8a49079625b4310896912ce17740a485d90e7e0f0c1cf8f8f12c21d1c9348f931f1a192439c43cb9f4a3e1c7d093ed0796135465c4a498bba17641e783c921b646ec9c9874704fa1d048de4a45800215942b0804b0ab2176435182050b7616bc522818d090611e40d18001033e3d547a78f5b1ea63d343f38f3701e209f41004a478e320a72522c48b060e1abc4ee868d0ac615840008565009616ec2a18a43056e29144fc8a3b0062189451a92c10bd6291c15e82210626094c139829b11ae034c27080fb25ea1c02523c5590ac628bc2b089f908ee15942ec80010d464ffc07889d71b2a03641e18f40948b15842b1856514860adc245830708ee1abc34685d90002012c2ac86a30b76150c313862313e627dc4fa92c10bd6291415e93ff01e2271c6c9871f01b2069c7a44a4584420c4c1298273118e138422487190e3e0a744e34a4391fe189c47749dd8b7616bc2ee85d309420d542b386b892472ae407c895b01a60bb472d491784ca17bc37f490b84ce030246ec1e500e9230e23e801a91774b546758589054522de09380b2916303b4160829c915b0314059417b82f605fc11d48878ad60b3c08a485b8d0a18645974809884a0e341a847a38b1e0d4421286028e6f113c53f84528deb1a0c23d801a8d6f427c14790608d5b17241db803f01411a96a1b80a08c3b187424f401b8036113a34ec427086614fa302c9db13ba178200dc01b1a91169600d85a48c07006c40444838036120a300c01b1b01172600d8d7c8b8b006c39b45bf803635da2dbc01b10b514c600d8b8a8a17006c285452f80361802250c01b19e90f7e00d8c7a8653006c3d14077803601da193c01b064d0a6600d82988643006c190431980360c62192c01b25c10a8e00d82a28477006c11d431f849e059c373860304f21ab4276871681b7009406d431787da35ca0a3c02517c1051638e869c828706745624141833a063a01dc6850dcd006e00d803b063e0c5c14d81410286230a013c19f0c5d006e013814500363a7c68d801b028e050c9568db1079251320a2c5310a6a22c2013c01b004e3a9427c8141028a01a666980b2804f0c7c18b829b003637d41928141028605140348db10652346c1ef80271ba203dc05984471c5a08840ce8ae31536023c57443df9d3e36c40a081430b9216fc74983df078a068c6024329803637d42978eb3003638b414fc19d26d501a619b832502820c5c0a280b10166130c1288149243d006e0a28141003602cc18b8147191e01a419280b10986094400a85c5028e17240a288ac80d3006c19b832502820c5c0a280b10166130c1288d3300d2008c522803a80d3) (q (ReplayFast.packedGroup 6 0x6aa061c0011aa1026e209839f07e5025e0a481e7039d00861bc83cb0bb2025c0108d0f057a03dc2ee809b0ba61ae413a93eb044100863d581a300020de41e5855b0ff603c43d585dd048a03dc04d85d3012e1ae42d78543004223fc50c89d7145e0adc06c80fb0d6e030c3e68507087a1c8499f8a25147e1b643c9849d05a6048c498402186f20f2c2ad87fb01360d8c01089cb1422036438f80c286c700041bc83cb0ab61fec07887ab0bba091447488f713ba0f5c43440c380020de41e5855b0ff603c423687aa80431eac15c83cb0ab6177407b809b0ba6025c35c82750b5e150c41183630042088418880c30e3e1c744938a3105b203543c980fb0db21f3450f933f0afa048a061c5dd01ee026c2e980970d7209d441183630042088418887ab05720de41e5855b0ff616bc2a189cf12221c6c2bb80d713b203ec3c987cd0d8a1b6441289cd087a133c255402180020de41e5855b0ff603c43d585dd048a03dc04d85d3012e1ae413a80c30b7616e42d7821f0c46218c4e7891101ae238c0108869833e364a431c0010e3e1c74514892714620354471804503f208ec17c818b13050d8e41180010796156c3d585dd01ee026c2e980970d7209d42dd85af06c6087c31188690e3e1c745148863146121a600083790796156c3fd85dd01ee026c2e980970d7209d42dd85af139e274c38d89d910c7127417d8cd104761e5454681f90c92019a1b1c00106f20f2c2ad87fb01e21eac061886911c6177407b809b0ba6025c35c827504420c44411800106f20f2c2ad87fb01e2091445089cf0e36145428989d906c63e82411c7ab057200041bc83cb0ab61fec07885dd048a025c34680c30a861524431886d104a1f5407d80fd011a208c4e789dd10d3000462b48238292000406c80d704320c1405589cd0ae210f426784a9000e45723d5c3cb0ab617741228379012e1a3407b80c3013625b44b188230f55210e07d93810a911fee00087fa9047030c07b896d06f2238415d83cb0ab6259c2ee809b0ba6025c35c82750d1a150c00085d90e32343c39c8549057a0bbc436822105361f54044892301d91eae00087ab12b61fee15e8d508f57259c470800104fa036438f80f10a9241ac84f886310da0a1421e933f0faa259455c808d116a02ac482857702450f2e1bc80f70186026c2dd85d306aa15b41e5882312be25b4470895b0ff600b444588430c4225a40fc87ab0cf1210e2908525079e0f248b4828d20dd1fee06180f7104625b41bc88e105760f2c4ad809b12c6257c2ec85d30002012c2b683550bba025c35c868d0b76150c3fd87190e761524434886d101a1f5407d80fd01aa022404689050c420c1c45a8969258219e405586070c9225944ae896106b2210a3fdc2bb0a862774069852301f61f544368753051e1fea4eec8a11f060a347a448a185260a3c79d48238796174c06180f700020de4025809b0ada0d5445088ff13f2275c01889290a4614844718293104524a60cf891f9e9e0f0c7a948e3833e3cda450c8e30796189c1bc80010186012c0d189c71142208a471c3cb0c4e271c1bc88ef0a8603dc04b868d0002030c02588e3057216ec38c854910da1f5431189f5034603f404483070cf2192c0c5897891c717742ec873b0c4e271c4fd871d0346208a224c1a301f50f2e07b83790892290c22482bd07960a7417780f701360de42b6822701d2034c2ee85d3012e1ae413a82210112150c15b80f90f9a4cfc4718627147e31fc49848e393f631fc48c4449857a0f2c14e82ef05a603dc04d83790ada089c07480d30bba174c04b86b904ea088404480c30a8625b4470896f120a0aec2c18c8487970af406180f701360de42b680970d1a16ec38c87350a4a0a6c18a82ed05d60f2c4b688e112de24144aa854910c64a7c2d186310c6a19e44b443cb83460af407b809b06f215b4292829b05da0c5416987350e3217742e980970d7209d411080890d1a16ec2a18a43056e03f43e687d5253e21b41e5854913f10f2e3128627146a28fc49886790b0618c43be43798bba03dc04d85d3012e1ae413a80c3040a176416385690abe0884081810b06f20a6c11382ef0e710de62ec85dd0e820de4471895a86f3177422885d306aa0de44b6892907950de62e985dd08a20d541bc891f07950de62ec8001076e1774228896702a6364a04bc0f70186026c2a185dd029200042ec818d06f20b1c2b4855f0206042c04b822308a20edc189825304ea09c414d874113ba25b44b388b512c6256c4b5893717e2364c38f84db055e1a3c0b7844893bb17642ee874108a2174c1aa88e30796247c494c5d900020edc51781a71b250f2e2ec8001076e208c49489f9145e364c6ca83c3079524a6313871f13e5247e2ec8001076e069c3138d9313e5238e4eb8627138d22860cf828f1e99208e0cf8f5e8f57257c1e783c9028e46f48b4862921b516a609380ea843b036410e845f0d6d140e003817688db067c822437981364fac0c643638002176427c83b90b5e10143ca421d81b242bc147906681ef026c164856b01ee0634494822281ef15742ec80010ace0edc2ee809b08a215ac16480c3040a150c34686ab0eaa03dc1108089014208741bc836301da0bb407843638292089c6c9836317e10de62ee809b0aba11442b387550a86030c164856b0d1a1aac07b82210112) (ReplayFast.packedGroup 6 0x15642b281af132212840788741051a0a3c82241af8042269401085650ac226541b1862712ad042e2ee80010bb203c43a08d9281fb00842dd85dd0ba6052400085d9021603f40d789a5033e255c0d6821d0ab215842b286a3133e2654023862103e226840d592c1057e26440788741051a0a3c84a9059078641ec1a884750702140a10ec0fd004206bc0cf8957035a00a44d285430bba174c36089991ca20de44ca855b048a15a402083d711ca223c15d821d057e06ac18a81f3053626840698b9c86f303f401081af033e255c0d689990052269408585bb0a8618844d081f3258206ac2f582a705960afc4728991051a0a3c07d87d10faa203443685490d1e268c30389930676135c20d837a835f03f401085d3000217642b3855d0ac603dc4ca83b706aa06b44ab81a71251041e9c080f881fb042c2ee80fd0ace00842e985610d8215a4053855b033e083c000887310c64c6407840fd8216083410780210bba174c07e80f7035e0de41aa86c1044a400c1e1944d0216083c2ee80f70042174c3608355041a089480183c30ada11444f98107203e14444314379835e03f407b85dd0002176422a85590aca012c02381f103560afc3a093b9000215942ac80f1073a042c1068379090e122c23b900507963eea1bcc0010aca1564078839d021608341078379091211d481783cb10c50de68e6886920ed06be07e80f70216083410785dd000217640d785590aca1a8c025804703e206ac15f80f10e820de400085650ab203c42ec86a3091611dc7df83cb20350de64399090835f03f407b810b041a083c01085dd0ba617643608225202e06bc291887310c50896010874c81fb067c085820d041e00842ee85d3000217640d68cd7044a25b4310896901fa0de41aa86c112460f3c8dd88a12005248e01080010bb23e9479988a1876e157c053437999ae00042ec86a311420ce41e7837909163e92450c1ad0aca23842ec80010d46335c2dd88a1058a222c0fc92c11a9a0de424591ba91433e947c3848d1e5d03f60d6819f19ae042c106822512da18844b48207041e00842a187cd078622842ac856512ce23841cf80fd12c21f5443685490e320a3c38d895b12de0bbc488c6490fe922862ee85d306aa1b047c742258042174c00085d90aba158c2b583b706aa029c1bc87cd04490de679783cf2001042e01080010bb2042c45083790ace15742b1856b01ee0edc05381ad1fe2067c1e948a1821600842ee85d31142159c2b485610d822664053819f12ae06b41eb83db22d23fc423391889143008445080f7035a238e0cf8956914300844ca8001134a188431389a112ae07cc0d681ab0596011c010895700f206b2085c10b0042067c4ab88a10ab6159c2b49319094122860d680210bba174c4ca80f70786269431089a103e606ac16582bf0942156495186c11332029c7f6916f08c61d1c8b5851d22e512864c888e5134a177400085d9133e03c43a080d90e3e41aa085c5d30942042c3e6819f19ae31cc1aa848709123dfc10a8f288f9b069c1e48cd6821712842ee80010bb203dc08587cd0112085422a85590aca012c02381f103560afc07887411142121c23b85dd0bb21d0447193b920b5238e4349173286a4652450c863234e21a628a852081ef00042b5804b008e0b3407b47cd8942174c1aa80210bba042c360821522de0f0c4f784610122464c477855f08a1128601085dd0ba60eec12285670ad2158408586c1042a464c0cf83d3035a0f6c6c4916e87a7258c04888e086f3042c10a80210b7216bc2ee85d306f2158412286c1232646240cf83d30a5e45bc0d68d6886f3042c10a8089004216ec2d785dd0ba600042ec87cd10d2011c02581f103560afc1bc86c1094211dc5e8855923061d04078918d20be144c290c293139d0de610a80890ba600042ec91890d4649ac29083b722de469c28d85232326218c230837890d300842ee85d30bb215942af86c1035e46223e6c10b042a022401085bb0b5e17742e980010bb21f3436084a108ee2f448b48f79033e0f3c66b47cd8ba600042ec91891efe067c3518cd706aa0f3c8b7410b8042174c00085d90f9a21a4053810b0ad2157c0d68355076e22846399169079e3de2450c19f12bd21a601085dd0ba61f343608ff9033e21a43a3869508da258c0d68e511fda14847f889110786156c4f745218b7216bc00085d90a5e14841db4869804217742e986c11ff228644b681ad1ca23fb422f8ff3048a11444fc851b07863fc23e6c0010bb21154351855910d21f347f893b91fda11d44718ff30e8e143c51747cd8e3215642b285610bb2000435185bb0b5e122c241847911421d1c4fc8a2f1246460c0cf851312da417c3e680f092470f0c287916a914345bc8c491930786143c4f9486990d215642ee85d91222122c45091a6922317742ec8ffd1143067c45048e38b7616bc25084831ff121a62ac85d90bba1a340cf8869114211b2434c5590bb2000435184550b7616bc241819f0bba1764434918d11434c643a04869833e05249dc911f22e649a40a6916d0fae45c2431cfc5041a419a10ec99f0bba00042ec89910e8203c410e8d949047208c10682152331208e813820f1fe91f3615f80c28f570b34283c1f3035511b67fe820f205d0f2e11489cf0a2a144c80a43798526272a1b1c001057e06b402380f783e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cc17491de8a0f04cc283800107a601aa245c5dd000217643a180f30915141e000859300d606d42c885870bba176428393730e85141e2c985870002148c0798507091642c425e828d240614444e745238002089c17588b08a0f164c2c3800101e621a4245828f097a273c287909c891746a4434906887af17741eb44898bba11cc227447980420da425b853087eb0c1c0a483f5039d0f6e17a825087af13ac272844e87a70524059922b01710bbe2ee844f0b0e1142139c5dd09764b542c48452848b00842ef8001008e026407f92c4844b05240108001001609dc0648189054607bc2128048843b024404788aa83330f4c4ab41799476286434989a4820717742e9818d04e635d207ec5d3085a10bc30740d7929a253c2f689408187281c1ac89e680830b0c14e4021843a040c02080c30bb2000401086a30ac2035c07e81a30332257c24483c902f108760108103090e066602080c30bb2000401086a30ac203f40d1895f079e0f2486d41038bb200842b08041018600042b2804b0d46115407e8f5302064ee47a7410d800e3d42081c001004215842b280410186012c07e848709120f6a020c0210ab20104081810d10d200842ac88f908f2176400086a301ae03f40bcd0cb1fa6084487e410d8042156402088f908f217742ec85630e82035c07e90d71fba084488d410b93b218e44ba41038042156402088f908f200042b280f101ae03f4819904104223ed207bc4c30939030e01085650ac20d8a020c5d90002008435185650ac6156407e85dd01e21d040858379139d008607e80210bba174c02085670aba15ac1aa8451014e030c1e5810312c603dc0d641038082159c07e85d306aa00842b580a70bba157422880c3079627bc4798001032a00c402583da81871774020855d08a217640008567076e174c1aa856b01fa1d543ad80f7018606b40788d9311ee27cc4b380311251010606b80fd004217742e986c10206029c0208fd9021a05e41e98199079639440d6419981ae008408180a70bba174c36080fd00823f64086809108a2147c28e822706f223a20bcc0d70042040c05385dd0ba61b0407e80411fb2043404881a314863d6c1228e510795043606b80fd0bba00842e986c10082434c08180a71fb208242a18a1911e604340d186271eb627bc2ad824507ae284488390fd0a1e1444421410d92c6008408185dd0ba61b0407e8041000206b472890e3068603ee03c876c8083008408180a70bba174c36080d701fa089410e8e5107962864291856d021a0f5c085804101860afc4b1874d0b72177401085d30d8203f41128103014e087472883cb01ae28643488a170a4604342b683d702160104061831b0e2e17ac15f8963056a150c479802905de034c07d87d10fc613fc4a3825d03b605e2020c0d701fa08940108103014e17742e986c1043a39441e58a19056a150c479802905de034c07d87d50a4604342b683d70216122c3488a1702761e742dc80010bb21ce414b8041142a13fc4a3825d0a0e01144b181f903325084187864b037625f2020c0290c46258c0208b9d11350bbe07e82250206035c291810d043a15b41eb810b0042029c2ee85d30d8239441e58a190d22285c2dd85b90bb2364c39c82ef05360c7418d82bf0e26258c3eb86790e9b188c50a45238042040c05380fd044a17742e986c1043a39441e580d709f21d344e58523101a433493090c6901b08441468fb48a4703f411280210206029c2ee85d30d82087472883cb0e9a272c2ad89ef01ae1494291880d04220a3c7ee480da1960f0c863474d80020874081855b06c6012a245c0d701fa052485982111f95089606b80fd0bba114428f851d044e0de44eb8695139508760108103014e08940108103014e08740d681a312c5089606b80fd0d2a23fc04881ad094225b2086ca2f0d2a2842081c5dd0042174c36080d701fa00042ec85690abe0d541db8451021a437486390e321b608447e7822502063d3c81a84778a22494a1edcf5b043b035c07e8f2504223d32086c5dd0abe11442ec80010ad20edc2e9835500421b0406b80fd021a432c87e90f70422117c7e989ef044a06be1e7891e821b17742af84510ba615a41aa80210d82035c07e83c313f227cc4f786950796441c08185112081035e06b80fd004217742e980010bb2159c2ae85630ad60d541db899f08a2266405383cb0eaa1d6c6c980c301e1035e07e80210bba174c00085d9035e1b044cc80d70ad2157c1aa83b7133e11441e58103021a32046c940d7804206bc4cc85dd0ba61b0407e80a7043a11dc06b92a30a3a0f2a06bc1af0042029c47289990bba174c36080fd0002267c228856d07960f6c95b81ad12ae128404688bd091603b448680d70b5f068c79b44a183463c92245c0fd004202ac006899d111e10f40158f5488ef008405389990bba174c36089a501fa00041138477133e114406180ed07960c4418d848b1fba446c231910a8917008405388e5133203f42ee871b134e122c45e808d0e8e3f62245c5b90b5e02a40558e270e2e0d2a23bc0fd0ba64a8c28f83ca843b00840d780a7133217742e986c101fa264410e92a30796147428f83798b420de21e5cd0d21ba441c2338fd486f3435c1469044843b00844c888e5134a03f42ee80010bb2267c078874101b21c7c82241af81fa00842ee80010bb2) (q (ReplayFast.packedGroup 6 0xadc57d423d97c62c646528ce104ba0b6c1564091809a152c362829d047a024428c839f0e422a2464e8cef160e1ca45ea4721873e15d43cd82db24fa21d494f927908921f4415b8afc88930aac06c84488a331a7c018802f14aa294c527872102964402048c7f301220b6c1728c7881231e6c93f88750a3249e45868c9f19ee2a2c0488a408fe72a4c5928cab17da353c394c02f0e51146643c87af253e104c3f982b715c2146453a47f388262bfc5428519806201ca15bca5b1b1508f63cd86c5047a2bac61a8c1b1786314c09d82db0afe4f4c6c5423d8d8a15d415b86dd0a32294411e4519984a2eec60482e102ae1faa11ec57505b61c8493e887510ee20cc3f98519073e30645df8c0d184e09740ab81fb04790ade2ba879b056e0b6c3908a5124fa21d441985190a2e0e7c628843d189d0ade6198a79182a2b9461884cf083a0adc016809124f529462ba872101b22b8c56d8a51027e30ba3e8cae1073e2b7a0b1c04d0a96058c36e844d14b20a743e84a5997d62c8c5488ca88fa329643e88a8318451f4657b869f0fa20e7c59b8d650e522ff257bcca3031631c2548ca91189a34ec577c25d029602440158b3c95072a0c5778c6518be316c62c813f083a024421e839f1dd220e23e8cb271aa62fcc394c09104ba1f4234fc19f1ea50956287872882c7058c14e869f04aa32fc615818b18ed095612a8bc717b6062c5e44255809a152c12a8ced189a062c641425584aa296457b81571ec23d2c5e581fb029630d257bcc1315ee32240a5809116792f2e7b38f4b073e052c62c469f809a2f2c6548cb3193231c46568a5902ae0e7c7b343479a4634cc38a87110b721a7c2f092c10cea0c741a34d3386464b02617c79b05b630bc6c54d2f8f3615ec36692cc9a471a9c2fe83230e2134862b387628d571cc459d427584ea1aac1114d1b85ce1dea686c3b50a562922685c21528791dbe1b8876e99ff16242c6806a99f311ec6c14cf58bca230a285c0250a15136e18385b68457136c1154cd5884e10d40324cd38e8a186434287810fae1cec27c827d2616110a661c3f707692f062f38bc0998312d46ae4cbba56e32e62e7844e996b0b0408c4c8f89364cc25c1d45517060d9a5ecc5610545071e0e38bd8990b161c29e41c983921ba417a81689903126c67e4c7f803a4f3263ec689066e4a02028c18300a131ee2c6853b07de0094030855b076931ae00e812718d631ce11d8299274d31ae00e81c500f6018a61dc4bf185b114c3fcc44f0ab34b5467585890ab2303c1514295855207ec2d687f9052930160ed82b1061d1f3e3a987cf08d516de15e85b68953200c41284a897f71cb49554be18b12109415148098bca51dc713937b278e138c2b0858f10120a8a5c8c38117212f462768cf880a305941988395002e01446994bb9879e068c3174b838b1e2e0a5cec68708a2113c28d84b305452e2e13482510622088a5c4c7810c3214fc58a86711b9d2e163b682470dcd2e0e1a892b7084a120a5b2c0a504d229b25b0c0c516bd2d4e06280a501422fec5a94b5f8032004c21a839a897b0314228844f014a028425e82c70abe088c5abc27107bd2d560628a6d94da02925a9c2c704452d4618e832304452d3e13480b0969b0f3c19f4b4b851e196a18fc5cf09860c7c2fb4b4988fe497a5a3d2dd014117262e48450968b13a40504b2981020192533c57b14cd0ab62ba879b02760ab45944b3f83ee348a597c7810c32195a408c41510212ca6390837e95d3160c31c8ba88fd749f43f581c095b30b7c2c0812495ab0be43c94ad3841a08448204acf89ca0a8a1a9cc6906a623723dcc5970b1e02ca185c7b90f5e1f1441d830b01812b2e13c823a957f1a0c23f844e957707dc305881e9083135c19d8840954b1aa438b4aa3863a19e22fec5fd25812a8616c8122953f1aa438945af833e16ba54dc1d700e9152e2a58a9b1636151458e4a9b8a8e1534594454b8aa215542a58d368a0f13642834a99887a15c41d846bd840a1bb422a86930d7a0cec048900294ff1584538c42d054529ae00e877294d313d413d871294cf1b343bd48118af22042532c359095d298e36c946a91bb108c46e4a61833e068c7a84a5f89d20a8a52ec42104be4d4a52bc2bd05d608ea393c20108861a543934a4d83464ebc525c71f032129262788427054529164bd8a030c6a282a418c00110610ad615482b513ad290e43d87df18fd28be00984350031287e00390c8936f176433686548edb008413c826f04f61db42d983df016926960a480010bb21954491c1cf00cd1db613d826f016a248c13d826f0ed9248e13d826f123f139c05a48f993be10d444c48f7936e267c0fd89ce91e7131415148ab8b221ce2450c939029625523b6c0210eda0a8a447c593099521b64b0835912c9210e47688f506b223c2406c08f011623ca15bc2ad056e0acc60a47d58eda02d23e8c14b16791db62c980b08e9b0a142c1874c87b7052413583da8eb7052465d474d851a0a3c2b6c1230f661dea2b5c7a103c64f422b2c57d0b06289a283c69304c21bf2245c5070b2e163c05c8507081a16242d980210b620c942cb858f0916177422983e5029200042b280b3037a09b48ff825127320ba407990a88acb17740a480010bb202cc1e9826d04a20ba44ba80f30e860a3414790b08917052424585438172) (ReplayFast.packedGroup 6 0x174c1a892ab0bb2177439c80b309ea0084000838f001a0a8c2c48064861325b43128a3485734aac2ec85dd0e761bac05984f50042174c15c88ad09b6312a15cd2ab0bb2177439d86eb05d21db439c836303e602cc27a871709ae0ae418e8297061218344ed430989ea00843b687170ba600042ec86131a1a003429c858913490ae627a876d0e2e00842e9829b047614b427f82a3072e184a15bc76d0bba174c2ec86051232257c4fc856505722a14346843f125a0ada13ac8ad061107ce50c836d0ba60d4495580b309ea00840f988ad093107ce95585dd0dd61db42ec873b05d202cc27a871703e6174c1b683510e7208b43628719089e135c309816109fe0a9430d800b0cde09d44fa841f079919be8b690e127f6472213ac33b04ea286c172897c89ff13d43b681850e2d135e010837b063a19cc14d852d05450dee01080010bb20a6433c910f0b660ed429c41f38ba60db41a885d925561db42ee873b0e721bac1748363016613d4362802100021c640f988a10e0619bc11d82a50b6e2a1c153804b09fe19b44f782b7064e106c19d88ff091e24842e38a1a83e7174c1b6835125561db42ec85dd0e761ce437582e906c602cc27a80210e32286438b866f047616dc1538a8709fe19b415b82a3064e15bc24784d7054a13d4010848f08361db438b85eb11fe029c02d837b0d8607cc3cd883a83e7254c50d896f03e6269a26bc4d709a22832543c0210a7e1624541c3fd054519be2e9866f0c2607a45974a198bb2177439d87390dd60ba41b180b30d8a28621b1cd1901ce0d8a50cc68d0bb2177439c873b0e322a0c2b28a8514321344512862712c92a164fd89f905ce168c43a887b10ca1f7c2a4812311de034c53ac2c1053528660108a750a9a154c47f8a190132214a541c9051262189c48c48a1a5561774375876d0bb21cec17486c50292000438c88a10476062415285b7054e0afc02582b711fe27bc53a8a79920a189c4984a758836171c52dc96f0c4e28fa4f7c36d06d20dbc2688a6112c923fe2a9855511fd0ade48c89fb128626544af81390aca0b9c12e81db056d228695585dd0dd6176439d82e9016613d41b6873900420c7414d852d054619c459781eb03d2005a1e6c9ef123222844fd427588360cec506889b1436134409f83cd04e929663d0879f1465276e4ed895d0c4a279252ac77d0b4615ec4924a5385f20bac39d4a5185ba0b846494a4f8e82162c39d4a4785d209424cfc2fb00d5190e2bc88650c85228626b85c690e3160c5d38778908b001c8364841800e41fa419c58306c1190e09f84d10c8520b62ad85870545204e278839a900b13d405c858d05451f3e80e9009245a40522a7c54f0f9d1fce17e84e1269a4bf20d9ccd127c606ca3f1c1f500c51f4679f8f9d1eee20747a8477f82c608441078f248ebf0f2493a47558d0e114a394c3c516b60e8a390c371270d05860f482f102c2073a388c75507c11c3606280148deb179c37a46d18da21672353c877105212ba34cc8250f8108f6366823c8cf716c42dc94328c871084402461f82d2062213ac57b04e9186e30d861f0a9e1544590461f8c362c6c2ab8d388c3715342a98555165517f62818bf08a9713d400c4519827e1ec2026c54b10e201341998331073614622a5c5fd0a9621c430d8a8d02c9186e273870c8bfb152c27a84e71ace1c422a5c7050b72391a13ac79b25990136026806f859209d2026c04d00de1db44098aa507b1146696081f9002d11261718ae880df01340a4876d056201bc224841d89ea1072224c76d00421c5415186d90db6166405c43478db602d2037c04d068e01ba20ec4f100310d1e05d83468117022c046899880df01342248021083a13d41ba82a3098e01ba20ec04d068f05243b682b1258207e4009430f80aa004a158c1f7031101be2ee84490dd61b1401087050d520a8c2b7824d258207b4037899d1332269c45e8971099e02a4172890d187a2ba43ed899710521624255843d133d01be96081ed03f2000403788d902eb02a4031406f8f364b040fb81f903a20084151856f0f5601bc4508955130224e44be888d11720ac4267825d027e02a448482e7061e4d6c41687e3095e001c0ba406f8f364b0418e81d100420a8c2b787ab05ca1464054805b00de097420e854b0562052c1a393b10fc621f40ba81bd24f9152e61e8904883b09743cd933f0fbe362c43d8c050ef6291c4ad406f83ee07e418e81d1126e152c44487dd0f5e01d4037841d005200ac4a1884511bd152e0fb8c3d1205146601082a30bb202cc3b8867488931db40a4861f0e2a1c34388437f8676153411543618836153442043478f360b949ad42b78f360dfa159c20f0d310246902902508c647f2026c091063a0c8c02687170b721d92026c04d068e1a9c2ce8674812301341a385fd0b3a19ea026c347009a19fc04842ad9fe63fe422f8fec847b0b843bf41f382960f2a0b1cf5b16063dfa026c04d01234b0418e875e809b0d841a386c50d1a1a9c35492c1167e178418a81d1063a07cc0f681f91a4219d42038b3b0c62190c30d8645009a058c3cd8091047a302c60b8ae7177a310c172813b05660974964423d8a961b14156829d047a0ada156c54b163a329c5f28d3715de2a3a11ec2ad04790ade64d8bd319c62c145778a86855b1e6c16d927f10ea4a7c93c844915ba))) (q (ReplayFast.packedGroup 6 0x52405c82f5016609b41288781010e15ae000856a810f052404381ce8ad702040314087810e00040f48cd5002d1596076829a8a87263436389888a5b276436389d48a331464106820f201d14665cb8fd08a2f1d9439d44d7800e44921d6c6c70d9627021bdca3d0d9a26f21a2c0c905450a0e1b484f10505016e02d824d819202ca02dc05b0042177400085d9068a01ac031842b05461624126434580b60f4a16cc27112590ade21b86548507008445d424d81aa1d0a0f9c149148d03560a4854280b7177400087190d8a1bac95581f300b6035449289350af61e6c1268921099e0a0c398830505b61dec43d82750b1200845f082a312321044215854d0a322212141c4cf126a15ec2ee85d90e321d0c49382c305d20a6c2a2843d01a6145c1418834849b035449a89250af6016c0f992ab0bba1bac36280210002176435484ed049a1d0c3aa82c305d20a6c24980ed013202ca126c4ed0d521e6c037890d0042174c00087190e6216245f0830514920a8c48c835105b60aa4214842b0fe21dec4958885011221d443e81e5027e49e49d88a9704be236c04c88ae81ab016c0f992ab0eda177437586c50042177c38c824d016613d41a282d901aa16245f082a307ee0dec50d92c501a60ada1bdc0b309ea1db435483ad1549035636285dd0dd64aac3b681f300b6093417880b309ea0d1416c80210002176438c87430eaa0b0c14d80d301da0adc06a434585e200842ee85d90e32104415185890e860b0c14d85a50c02034c15b8a37084622a216cc5dd0dd64aac3b6824d05e204e40f986c50bb21c6416c874305860a6c30080d3056e289c5188a37099e15143d08a9885b3177422a844f255602cc27a85650272016c0f986c500421c64398858917c20a8c21483f70a72034c15b837b144e276451b854d099e0b643d08d10849b016c95581f30bba008400085d9049a0b0c1a2424da5561db42ee86eb0d8a000438c824d09ae0ba414d823b01a60adc3f1895289af4aac02d80210bba00042ec83458e86162413a82a30856018a126d2ab03e6016c037876d0bba1bac36280210002176438c806308560d145d18705009a0a8c12685890e850d160f9832180421d9213ac4f5016509362b2813905d20a6c11d80d303e20adc08f89a7131a28dc4b787df04ba0b8c3d08c0481ab286c35480990925016e95581f30eda177437580010bb2016c3a182c300d600042d2806480b71774375824d03e61cc4955806f0eda177437586c50e32035402d856504ea14b44ec89a71202254c16c82a9059e09741a287ab0c020c821a2c139146e15ac99f812484eb016c0f992ab0eda1c6413a89d912020b3c11d81ef03d20c864b7818b131909d62b286c50a59016e95581f300de1db42ee86eb0d8a000438c8305124a24d446d890d05b615ec167877b04764a7c02d890303de07a448d890480b707443cd82db00b6362a06ac1f30e621c6436280d501660004006806481ab09d4513893513b2282c4f5857d05b203541ac84d1024612bc41487da84eb09d426b8321138a0d1448a44d7924a27341a2c0d5056d0c8600084d106420c1448e82db06b21a9c3bd432189a20adc68d80d510ee27244148a6483e74aac2ee86eb0d8a00842ec87190e761ce417480b309ea07cc5f092d509ae15b419082750b3e0d144f48a251262282426883590d4e346a2cfc8db11ea09d442188ed1a361344353456d81ce29d213ac59b04e90d1626b80210bb2177439c92ab0dd61cec17480b309ea07cc5f092d50d8a1c642ab8321068a09d62cf857b0afe09d44f04345a55617642ee873b0e721bac17480b309ea07cc0108be125aa0c842ab813b09ae1e6c3628719068a14b61738ba71a350d16492891d09fe2452190c76d0bba174c21683210a5a14ac14d82bd0ada1c5c40983450d8115b6216802107ba0d1471344d7804217642ee873925561bac39d82e9016613d40f98be10d8a289c49a8a3f141615f409c879d09ae0a6c68c831d058225bc480855709fe27ac3118a370c0e373a27fc4d106b210541e644d78f3a00845f08a0b0a5a039c19082a3120227ac208855709a20d641e6cc45100507ce2ee86eb0bb21cec17487390d8a1c641b181f3063a0a6c069837b14f20adc52d437b923227ec15bc56505ce15b20f9c1f30c62174c2ec92ab0eda177439d87390dd60ba41b180b309ea1b1401081490e320a940e782b706f611242c482a314921044215835109ae1c0c247861b09fe189c1e686048c4f34d42e3863512d1171e3128627146913fe52d89fa89af0524a4c42b78bba1bac2ec873b05d207cc3188149039e4aac3b68739016613d419382b7031219dc2248427093310ac00b4449948a51bc31c8637146d09d64ff891d04ea282a15bc5f701661c0c1d6427589a2171a0f9d2ab0eda02cc27a81f304ea17dc15b8717075b22b41d642b98cda2a1a15bc5d90bba1cec37582e90e7214cc14d831d25561db405984f5064e1b140a480011746062415b81cf00c601b4215843511f224544f5844912ed0ade34e8bef150d09d638c92ab0bb2177439d86eb05d21ce41b181f3056e02cc27a8001057212645d184d704ea0a6c18e8a87258210a426dc43700c909d6010852d05461a7413a44d78bba174c36088ad09b512663b685d90bba1cec39c836309ea1c5c543860712ba189c4f442b98572) (q (ReplayFast.packedGroup 6 0x842ee80010bb2025c165823b03e2346408a806707ee1d04715824503590c262ee85d901c6190a11fc001047e16b418481ad0102011a184c23f0612109c21584d88c4300c444b44d982d6005a184c121047e16b4310843500020b1626c804b061100c6162803111151886090823f0b5a171e04084388b5b05ac2abc42d0862005a27fc1ef002d0c366b585c70b5908fe0908001047e10d4216830c89b300040238d6a847f0484000823f084a10ac186c0471ad600040238309835a0c240d685c70c4225a211fc02d02421b1411f8431016a002c4a68949128625144a088df0f4215e447f813b09fd08fe675805b05f600b43c0823f06030004033423f8292073c04b81e918fe0652090c02d00b6177409086730dcd0486054812083c717745c241a983ee18e20cac949126e251411f8940824310dc219801480e305240f681ce805b016c2d98ca100e20c3401684330fb218e2016c0710eda00b418d8323024206ac4b5412180e21db40168a330aae016c2d98ca1061a18c431289f7108610b463489e70fb2463c06b402d8aae04fc038876d14b2016c2d98ca1061a0c6c1918411004200041808851109a04843f683bb07fa136401684d31eae086c39681ab0092045c47f8846805b01c42ab830110a204843f684d90b66016c65083fd077621343b68a59061a078c18d83230b821044000802d035200a402492d1032a1c120d4c3bb027e00840d48765101e154c423c83b0af22584501802f25a1136618d832314424b44014802f03522592016c02109a6138426c8a21119a28349688493005200b40178099035223823f6c3010aae01c402d85b319420c3418d832310861fb40d5895e8fdb2144090884724e218c42088425085a21843ec87ed129121860f080749087214409085570822077403a47ed928a20444a0464381c21d02180c55700b616cc650830d03c601c418d83230c6200841808a2118d217b44f081ab0eca10b44b285c713e10c062ab805b0b66328418681e300e20c6c19186310c860c040d5896912be31a421685ed12b90c0618d8631004207741808c690c4617b43b289f9085a27a2180c41113ea10942168a0313ca0d64180894d0fb309dc00a464380e2016c2d98ca1061a078c18d864306360c8c01087050c4206ac3b2896c8e0b0c6c19181ab12d1190e01087650b8d16b64b4862112d9155e038805b0b66328418681e306360c8c2ab81ab1115155e451831b0042188c3b288a6861b10dc42141e380b600040f1842918ce019a11fc35914c1078e34680710eda094c18d83230b66016c6508631082206ac0f1889f1146229444584d303be08fc2f78889055309ac3ec423f93fa1c020f1c1e300b60c3434680710b66016c6508d470c620c6c19181ab0aae04fc3b68a5904a616b438284d30c8608fc4dd89d312d2268436582a905aa07745db423f8aae094c3b6870509a6296420881e50fda1b2c37e885d10c2213433585ed110a255c11f8990910b079409f821712b60aa416a93b0842f085c3128849938e10b44e247ed927a1f6613b80b48e0b29644de8a3313aa25ac10b89a28c87190c4dd89d312d226840fd86cb02964352321c4d30bde1c043ec8c688aaf04fc3b68a5904a6104451089cd12ca07941558557133a085c4d985ad84d609b451742178556079409f81fb0b5a1fb40cf82168aaf1db4511825304d209c44d9894905aa17bc93b41e380e21db42ee85d31a8e1aea038c5b300b6328431882fb02921c6412881e30cda210c361868d0fc602d41fe808304761d5c42485eb0822008421680c50aae38ac08980290c860d4c0388a21140627943db92711021190e45188a70c46222a2abc7050c86228c44188a7113222543d0813b0aae15242bc84d128b9190e1a988fb146a280c4f285570a921e743214875805e24a2424c397087120e64b4896712be258c3d0854710711b0e2e087130d85210e2ec842b00aa1962407ca3513f218944b647f185aa0a52132c43708660ac400b423f85aa08fa0f1c5c10e2a052402d82fb04a216cc650863119d60ff4041818904760a9c3c181b518ce01543f181e314462524510880f113d078e52c87f104ca26f45038a33114a15e41a9813f03c6095c50384110be2279c21689f7106a1ed416a8192906b1ebc40d807307920fca1d8c28d0325099620882650762203c501426584ca052444888a30d9617bc0f18f0b22be4c448cd43b188220ec42168835101e279241ac1e106b20c021d8c0010bb20ed41d8880f13e90ec609f857909a616cc2088021100620d4396853908760ec436589bb0c4226fa1d8c4d3076212ac2a98825146a215448b48359452203e2f783528fe32964208893d129e25144a6888909a61b2c2bc813f0fe210b44a1862112a2200c396894a9007026c2a393b68fe3250406b835923b91f8e093805a8f070ff400085d900ce10dc32c408387fa00040e2808300cd1c16510889f144a31a447a884910ca1522361c66d0ba60e5c30741078a92155c08346a780022ca233bc1e9039d19be3b681490cdd19ce21b876d029218e468982b08cdf18241584639886e10cc00b462786b2203a30dc60500d5040e000806a819f033c0814605829200040e781eb00c9021e0a48c9680b7016c0108149017202cc17a826d04a21e0c043824d849a0a8a2cfc5d30c2a10cc19e408780b6) (ReplayFast.packedGroup 6 0xac01082a305da0d1c37380a9029211542cf84f7012205844b8839903120c740f78f6b12ae062c4c84091805a016c065802b00420a8c1768363068e167c2ee86e7015213dc2e986bf0726004c27f8090868f13d41a345ad8e0e021a1c4c3890545167e2ee85d3031a08843ab86b889b304fc09e887e87970b3c18441f1800207c40f38066837f00042ec81c5037d0eb6015867486eb151454c43638056008406582a3005a0d8c95584f50e0e13c4043408b843a022c45e436380b600ac01080cb054600b4176cd5d03c705246ad40cb80b617742ec858d0b32078c39c82ed058604a414d402d86c600b4015805b0042032c09482a286c700b418d802b00b600847b581e301960a8a187c1490fee272c4b1818b12f90b56814919f041a444a132c1490fee0654459894f1272023c34981bd205106560a487f7079605bc1cc8822812313ac0a4893b12e226641e587f702de06f41cc8090805b0654016805b00ae004a0d4c8d3116a188c46b4195816a09a4016831b0eda00ac02d80210bba174c3f18f6b03521afc0f181950545078e2ee85d90b1a16643a141a980b60c6c3f18f6b016a00b4191876d005600842ee85d30bb21d9452782a303c645840d485d9061e196210ec21d101a232a0d4d2c1073218520cac4eb003100b613580b4805700ac21b8433002a00ac0d48437085200840a48001032a0eb4016876506220994336892284cb0524132402d875a065401581a9086610dc2178429005a33ac02d85dd0002176439d873906020bb414c892d0ada0d8c4db8047006202a41ba87d10dd60b546a18f811eba083c7d943ad832a00ac2148437005a016c0a483ad060226dc13243ad832a00ac0d4805b0eae10dc000842904760bdc0334195805610cc21b842f085200b4675805b004217740a4800106460c6c3b6826d04ee06ac37182d50b3e01240ca80e90eca035c0188f5d1ee205bc7d740e986360c4c2ee85d90e761ce4074829a860317742ec873b05da0c02015c08100550cf679885ad03310c062ee81490002176439d873901d23dac033807d863a073a022c31116f900ae015842d00b600b4022807d01b2005a03ec02b084a0c02015c05b005a00ac022876d0b82177438c807d0dd61c54389833d035a035c01883ad09b216b60cf8f5889b333ac0d68031075a298420884390892109c26c8a371442228c4f289f51376294447d879b0af604fc2688a670aaa4fa226cc62513f618d44bc44398002176403083b50d3e0fb4501862513d90eb62ee86eb12de25944b489590d9a3ec4310863300c22582018c4d90062257a06bc0210bba176406b81170eae0b0439d433d8ba600040248047059606ac0f781e70c26109c03340d78bba176407180e10e8501f6015805b05e600b402285b30042177c2ee81490002176403e83b500ce049c0e7831d250e1cec3a187650d524b1203ec05b01522ab2022c5d9008900ae01685d9005601161fe8654805700b402d85dd0dc60eb41bd82d50002176438c80810be618e422482f7012e036419e802b085a0ed4024838f008a44447d787cd23e1011600080490cc2228c4fa887512d100ae02d802d0bba1b8c1d6837b05aa02042f987190c72112406c833d05ee05240e7831d012e33ac2ec843918ea0a6c3a185ad0056011406b807d147a18cc519404582924774003915e8057000402288f11132277c5038a0312c200ac2f68fae8c731774371837b05aa02042f98ceb084a109c03085d30c1e0d4416a85dd0dc6052431c915f227a452c1b889eb13ca18d44bb46398ba60d4416a85dd0dc6190c31c90e521e60dc40de89768c87174c30782d50bba1b8c8cd81bd131a26044c4898712e625dc2bd825b046a1f241d546398ba6183c000816f01ae09dc30f81ef009218840038a608c4325bc4b4863512a917ce675814923c2001c8b1437b82920bcc8ef42d585aa0dec51144ff82920bdca4543ad8bba00b4371805b145e048405a42d5875a289c36489b282430bcc3ad40d982920bdc33b407d8bde17cc4f2402d80b600b43c0812100fa1b6c05481e301b228ba089c2670fe503662e9814902c2036421a81f5265503660008aad00cd0266000872d0e5e03c2018c4d90062238203ec08100b60bec000807d0e5a1cbc04c85dd08a600b4373806f0eda04843c087190226036404b82cd00ce08ec21384fe81b317640008ce5052a128421288f11132280c4e489ad1402265c09d81dd0f4203643f8429592d22564470895b1116255c4b387a103ca0b5409d80d905291286000804501e216bc26c869f047e14440cf8f54847f27cc3128a288227016c17d800100fa1cb404c85d919ca177401686e700de1db4090878119d61704208814907ca019c0e7809703d20c7463f8113002e0e5c21687170d1a08fc2508a6089b31364015862089b3220c01788ee894305240d1869f07da001c7b64245833e128211fc96511c2066409d88388133016c03e81270131044e01086a90ec9026605a80c5110d01f62ee802d0dce1db43c0805b05f6176411f8309016a091403e8a750e8101f62d980210bbe00042ec8099086210ac03e83b509b2044a04cc5b30042177c0a480010b5a012408b8113063a02640e792c507ee019a2d6c5b30042177c0a48001084a019c0e7831d022e04541e884d981324b12122c05b061200b43c082fb0b66)))) (q (q (ReplayFast.packedGroup 6 0x22040458fe9000e40320f8c07b00fe06c402b85d900aa19742e086788187030c1568962836301ec00785930042045604082a280f7003c055807b0029035e2ee85d301421ae40c640cb885210bc1da40c39e5206747e6409d84722d8a048c1a324d101ee09381b100f6032c00785930042139415184330186296404880ab0bb2000418c842d076a10441b6802d0bba174c38c809d1ed61d043a182fb00ce339c3b28031052a1a3435f869f094208fc261847b01ae328431881bf022a08ec49482531356085c4ca409d8b2600840a4831d063602720d8c07b0196024400780ab004217742ec81a9024e045c96d90748353008496e80a50796046203dc0cb0186024400780ab0bb2000401083190b261394151842d076a17742e9807b0e5a1aec0d480e303624b720d4c1ad0bb200040108319076a174c018809f03520d5404582451e5e3cac1e1895e8353111c6db407b8196030c048800f0156164c01084e5054610cc18c802d0bba174c2ec86e50caa0c04398807b062a0c745e68d090d7e027c2238ba106fa223a08ac4d9114a21fc44c889709c215cc40140d794060e7c4fa40cb8002003c2c9802109ca0a8c2168049008e0b2c18c80ca81870004010800f0632164c27282a3085a030c02380490596032e0f881aa8187024400780ab0bb2000401083190b261394151842d076a10cc2ee81ad01860c74065865506021d9406b86a90062027c08a8449024e3dac3a1853925ce065421c8a60832b25844b4863312dd04560d6833c81971db400780210b26139415186d9072e1c52061c76d001e02ac01085930292027203dc00f0b26008427282a308660c6400085d90caa01ec0334091801e02ac01085930292032c3b68091060e027627282a307be0e5c0c440918002003c2c9802109ca0a8c2168319019610cc2ec8115009202ac1da8091018602743c38654812301bc3b6800f17d2024453140cb801e164c01084e5054610b418c80010196012408ac1f114dd032e093800f0156176400080210632164c27282a3085a0ed421985dd0ba6030c32a82fb013a063406586b90362396c71a40cb801e164c01084e5054610b409385d900020c641da80ab0866030c32a82fb013a063429f85dd0d6a1cb42288385111d027600780210bba17645a3809d036238d476c87408187003c05585d90002008418c859309ca0a8c21683b50bba019c098807b07ea2d445a3809d03623892048c6af00de0c24050408b843a022c472407b8292016e17b81ce805b02bc007402b87f60d9a007c0210292016c015802d01960a8c00784f509e202d417985ad04a1003e02d802d001e14140f1802b0042032c6ae82a2801f00ac01080cb05461334016805b0bba1c6417686c5001e10ec3d2821b089e16ac1eb8471091211bc2768c0f031a1b8c5fd840f0e6a01ec0488a231346030c089c519022645f2048c18d00420244512899d139a170c157869110ae21943a9855307ba27c2048c267031a024408a8d4301821a6425641158d2227a450483590a32044e3dd90c88123143442a8857104a219425684ab1a86166c2bc82b50ea6282203dc18d119a235445e88c511ae232434883590a3245f2007c05b005a032c015802105460bb436287e3099a17741b182fb068e1b9c054800f0112024408a84eb090a0654089807b13cd06563f1805b06c60bec2ee802d019600ac01082a305da0d1c37380a9001e02740488115090a13ac04486c5099a17643a08539073a0654089c3ad022506560448a2313ce065497e87c10f8e49c43d781a900c2015c4c488a504bf108454d41a993ce281c06184150af20fc20cac5d30292097c13189a3129e2d44309409d85360b0415e809e80f701ec6a0809e80f7022401082cf013a08ec08b89a303a201ec0148a5d11490456044805b0bba00b4065802b00420a8c17683470dce02a436284cd0ba629b434686b90e5a169c5158a170a8a288c2b8843d02290246044805b0bba00b4065802b00420a8c17683470dce02a436284cd0ba6233404884eb14da232c34686b90e5a233c2b8843d0a8a0456255846b1042209a048c2fb0152174c00c8087030a183c551823a801f016c1b185dd005a032c015802105460bb41a386e701521b142668091001e233446a8261022a231400a808700ae17ac46484150c4d045646a82050bba174c27588cb0d7e141c349885d05aa1ebc08a8161157622e446986371192015c46e887e822b13ac46582050ba6177435f88b307260652007c20500b61f8c2ee802d019600ac01082a305da0d1c37380a90d8a13342e9825f035213dc35f800f07320e4c00980c100fe13fc9a58bf504ca217c50a8a17122e251a007cabb04be13340108149001e0e6406081890f861f1c9a5831d03de49e43d7885f022a08742ef8507142a237444d45df942e23f4452896b0aa229020d4c5dd00420a8c17683470dce02a42e984eb0032021c0c285f28123016c1b185dd005a032c015802105460bb41a386e701521b1426680910bbe13ac0d489a3117a099c060934b10be1bfc1d6c5eb010d06a6015802101960a8c275805b0bba00b417683470dce02a436284cd0ba633a4110818d060e0b2434686210c2a0eb40d4863912d628cc3118a3a8c732d7428646218ba60524309c1890be719e430745df8b3e2662048c05b06c61f8c2ee802d0196) (q (ReplayFast.packedGroup 6 0x164404dc56b0545025e4ab88b5011e258a041c139027a22ba03ec083012e035c03e802d0042026c15c87650131035e18880d6813700843b2800f09d2138c04b8083013600842ee85d90e721cec42982d90149025e04d807d005a1e041ed87ad001e01f43c0809b07b616440418045005a06c404b40c3842e05e434789a2812f008400085d905461b0c0618671063a07a40fa86590632109404380490559020e04d807d005a0994041878107b602c2041c02d0136099404b807d001e00b40418265048a0ae427380b1158607ca15cc0210002176415bc2a3052b0ff415b81a884cb026c03e802d001e008400084e9001606a2122c00f0bb2163c145829502c507c62718b448107003c04181f109d217642ee873b005a026c12280b100421d6c1888764848b003c2738ac300f907c62ec85dd0e86086c04d807d005a00840a482a304ca0c4418e831b048a0ae40c44083805a086c04d807d001e00843c387810eb607c404182458eb61eb4061c1490d860622042c085123227ec52185a28137008412280c2810b021416881230fba1f7c40d887b0efa282c04d8a30810b2474493854701360e7c042881685a304e418182e705be282c51e8a311382104c401826d09c22362061c00f01861394010802d00020b3666a82a284ef0f3c0d042178d2a05e2061c02d001e008413b80c3063a437c3b28216855f163c2c886548187003c01080c309d20abc14590df05450abe00780c309d201f401085d9059a08ec3c382d10546163c15742d180fa1e1c2ec826505d6195c214865c859b031c0614265804209920b1c02d001e00042c38162855f086c14ac2eb0cb9030e13b80c285170264161821a81af0b3c06b42779096003a081cfeb000e403a03ec00f004201f4081826b04da09dc04c83de84ef040c18d832082c7159410d4103801e01f45ff8103093600842ee81490bb2058c18a831d04a202b425c84c3099209dc14d876501ae1ce404f84f90a6a124c04584450f9d09de03e800f17fe058c010831d04cb17742ec851682c701f401085dd0bb2058c11d82e90a2d098e2c1812482c701f4007802d004217740a480010bb20c4412884c7015a12e426182a304c60b0c167874301d614e4132816284c7052403e831104a2003c263802109720a8c26180ad0bba176439c873b052e14e41318265886210b400a4263829201f4128800f098e008425c82a3015a00042ec8163876a0c646b64103801e17740a485d916a209a45c585b704461b84164873a80fb01f4010800f0206163c022800104ca012421582a309d2030e01680b080fb098c03e8b51051501f6007804502060994061826302c6008418c85d306a200b42ee81490002176404f80a709d2123c2238c1104ee1d043a1876505f201f213bc14905d601f414d416380b200c401083190ba60d442c7818d04ee28e404584e90546058c1fb8995125206620b1c77f02c608547a64277831a00c47948f250efe238a131c021001e040c2c7802d0ad607c2066c62512f1030e14a80210bba05242ec8277030a098c00782950042040c2e980cd0856030a13bc2950042003c08183190ba60334215801504ee05240c4831d055b031408c40cd8b1e0c6415184e309ce13a400a81f500b217cc30f831b04e2033408c4295801e040c2c780210632005c1ef842b14bd0a2e01085dd02921764131c263039d0996016800f0206163c010842503e1040e01680210bba1764081860504c70c443b28a52820700b408142618316255a122c0991f16086a11fc00b0161087627284350545086e00785dd0bb2161c6a54217813207c615181b189d202c2022c1ad00f2003c02284e909ca005204bc26b0161011602281b1012d030e01680c2812f000404b802d00c506c60168021000206a6032840d150503a62d18779125e1b2448740d78bba176439c856d0e75030e00080628133003c2ee85d90b0e22aa03dc187258100b600781b109d213945f381ad001e06c427185dd09ce174c04c86b90b2603a427285c10c0613a403d8057004200042ec802d063629b40c681a901160b4439a83b90516091466b895d12c625ac47086bd12ad00b600781b109c6177427385d301321ae42c984b509ca170430184e9099a00b40a4871903e2028406b80c3042e22d44ac896d12c625ac470895704b21a443fb82391801085e00781b109c6139c04c84e903e2028406b808b048907c60108309022d030e2ee85d30d72028406b80c28133003c2c981b101d20bec25a807b09ca174c2e0860309d2138c0f88099042e086c03f823a84370b3c16487570142030e04580c2842f0b346b7409983e2003c0d8802109d2139c27180990b3e049c5a3409983e201ec02b85d9000203a439683b90e5e003c2c981b105f612d427285d30b82180c27484e709c6015401685dd014a1afc0d488f70116026425c87970cb21eac043830f0bd6085c11c89bd117e263c4d78693017d07c603d800f036213942c985d30b82180c01080570bb20004074872d07721cbc25a84e909ce138c2668055005a177418d8d6f07be09c405286bf03520c3c0458099018623dc25c8831017a1f0c93c81f10472085e7e390190a2240820f8c8e7157226a2074c07b00ae003c0d884e506ce164c2e984e909ce138c02a80210292176432e83df00f207c43078449010e0c6c13880e9019a) (ReplayFast.packedGroup 6 0x26420a2c199031a003c1138d79052608a48338215028a269a200c00f044e00841bc840113920fbc29e858704e627341af90c8880306640078227206621a48654199801e06648ca8149001e44bc01085dd0bb2001c8c08273290a127c29e4199801e06648b9906b029244bc2ec843b000e460424f85a7231a0aec1f78d5e8333003c0a4912f0ba610040cc85f28803003c83584011f06170c010868b07760f542ef45c3801e052489780070f0a4602200c00f080245cc0a4912f0b8617ce00391808bbf003c8c682bb0749170e0078149225e435c4048b2d233910060078149225e100400391810b4f008464a853108d510062008149001e44bc2ec800723022fe4a21918c8803003c0a4912f000217641e2918d076a001c20091808b471b8c5b986ea8b3f079c0e783110355149e3438b9d0a4e114216cc3f705b1166e260856d88fa32e41aa4437886e019a2b2c00f18f9155e3a3918c8a9b11f465d4545889a11f42ad85892589150615184e709da219a29fc53f051a0a4c8c0453fa0ba0a3c844444d88fa113229ac057002914ae216839a86fb179c3418b9b0aba33e21a6c37d069a1094a3c451b871e0a8a28cc3811781145e0128cc28a1b06d49f245078a1e110c22a83550776028a159c747056513fe261944d0ea913de34388c2870f33ac1c38368895b0e0c2a042638a4e098a254c1a326d51286564849985260a3c82d4493870a0a8a247c56927d511ae1b392d5098a29c21c3c3870545118e03c8a6a810b4ae404244398d621b8a201c71314d2247a1fdc6810eae1aea1fac1e9241907be0f78aca87e300940a380db080a156c9bb8ad687c71a8c27582a287b7163c03243cb88c6342a1dcc4671a150eb6027870c86ff128c6944375a57202921b1c00f0b390d8622f8b0a867b10c4416432189a234ba185c27114ad0c262bc835909a212a2183c02300d50c0e00f8d2c8603491402342ed8b9e17348ac42d988060a8a16ac007206d0b460a6903885770ae48ca851523050ae6288851323190adea2b9408855f00b400b42ab89925152145c1a30ebd09965c7823a84c7146c15141b387864ee419f845506da06ca0f5c1e703d62a72122c24f0171090623e924a84570b943f5421b827a0c2a10bc4cf06e9077e12c824083bb0b9c43840c388aa030a083c2bb020d06c60f7818883330e0c5c1418786361cf20b1c2e704c5011633d8044822b10bc61040e98cfe2e8a06bc4ed153d032e2768aa4813716246c740858bc62e92041c2c30d5501f63438c3a808b156c5f0403f89d629fa018c599194100b60d681ef1b5900a627382a2801f00a4042800f006213942748cb08053021403e85dd001e00c427385d309c61ae43ab86bf008a16c427285c10c0613a42668021000217640168955131222e44bb8267007e25e41ee83e3075200a4041822101121ab4446842103ba4d4a041c02116ad00fe007803109d2138c27385d30bba01f435f85b1004200fc5ab859e807f003c01884e3005a25f42a684e512ee0cec27488b909ce2624133807d0d1a0224115402d810a01f42ee800f0062139c2e984e30d721d5c01684e901061afc02285b109ca170430184cd0d1a008438c809b04e2088404481f1002a021c0fa85eb0c1e443c11d86310c920b4c01f80cd01960ba406b895f123227dc4fd89c703a6168c3cf811481af035c4f58a3d01d2286a06bc79b01ae24544ae89e7138a168c0e9811584ce0aac95040d781ae24bc49080e984ce0dfa06bc79b0b06168c1b08877142e4a9c1338700819b020c45788c511962adc46c8833118d00fe01f83e28197032c97e87c126964a7c42f80e90e0228f2065c25904ce26f204dc0310b62003c274802107bd02660039030810b003c016803100fa16c427385d30bba138c35f86b90eae13942e084e90bb2021430786151a8a07dc678823b0f0e197430081b0810b00841ef8271010d00c6018800f0042021418c858f09320a8a042c02d0002021404c821b00d60bac3024099805a008435382a2810b00b40078021000217640428099085e0a8c4168591043609142e28db5035102660428031001e00842ec82af0aae0a8a042c02d001e008400085d9035202141578114810b0004016806b039a00840d481bf0c62003c38c84370c960a8c2b7858704360a2c14d823b01a61db40424031805a003c0008031036a026c2c7806a80e70dc41a94031808a00b400780210002176401880730b8a14ac15180990196261a04cc021000217642e28955013225ec5f080cc813300841518909000217641f283b5085a10c4446801511ba02b43db8973267e2b62039c02d00622424022895501ae003c38c809b0b6615bc2c7859112f626341738cf1130e11240ef84170efa21e43d7884d0cd617ac0668149051602642d9807d0e2200a4039888d03ea00fc0c4831302c5026e018802d0042026a018c0d700fa011401680210bba174c0a480010bb207a40e7831106260be41758a530312086c3a182a319aa00ac040801500ca443c1fb8bad17c2183c0248a9f00de031408c80310332001c7b8814d1ecd035e016800f004200042ec80d7030e163c15b419994c20664796418781ae00b401085d90cba07a410b82a304360a2c175823b030e2c5210bc5d90042000414a40d7805a003c01085910f020a8c06b87bf0d4d035e0168021001e))) (q (ReplayFast.packedGroup 6 0x33fa026c01b036a032c015800f004200042c3853b009a0ea403384b5067901be04b81b5031620c44e5808f1321013601580cb0042003c2c3853b05b6176428b401b819600ac007822700021764026806f0b0e006c1da809b09ce14bc0a2409b809a003c11380cb00de000401585d900360ed419489c50b0e275404d882d0a5e10bc07e81ad13a6256c2f6819f219d026e065806f0042003c2c384b50a75006e0078227009a032c03780210b0e14ec22389cb0bba174c00d802b0292026c18c83f7138e2714151833b0962397c88f406f801e032c01580210bba01bc053858907ee14ec3f282a2814f003c113804d139a27241af80a6828b06b44ad819f277d029e065806f0506066499e905c80df003c113804d139a25d4065802b004217742e980010bb22754037858b17261d24325853b076a4b544e489d3089e00fc4e2860f06b217b48bc406f801e089c02689cd12ea032c01580210bba1b8c296806f0b120fdc29d82a307ae0bba037c9cd25aa27241af917e809b032c01585dd000217640a2819507120ed4184858d0736013437183d2809b000401585d9076a0c242d980cb0332003c01081490eda029c0f683a1045201343958763080e1c0c188825100dd08a696a800f044e08a424543a18c0e19f2114c00f0a7e08a438e8621144908a6513835913d5029e0658001005617641da83090b1a195430282f1017101be3b680cb0332008403780d7014e201404582288737003c0ca838925aa14fc4bd835f13010e260ca81450196066400780210bba162429d844f0712263438e898b07361aa4395439b832a26040a281990bba1b8c2a1829320d10e2600780cb005616242ee80210a76113c1c283f705460bbe2d58cb0832b032c015800f0042161c29d819507ee0b6a0cac00f0196000401585d9076a0ca41bc81990bba00842c3853b0ba6111c00d8499028a065416dc4b50545065600783670a7e00042ec83b50b820f44217843105de27740d68371034e25a4445819506a505161bc80cb0056066400780210bba174c00085d90b1614ec16d8447003612641c483b506520d9c29f839b15aa149c25986d905de03f41b88144873706642ee80cb0042003c2c5853b0ba60b6c223801b09320e2401580f719b90e26010800f0b1614ec223809b17260c644bc897d067625da16dc0cb0042003c2c5853b033217740a4844f0ab214fc14982da870b00042ec842707c50c2600780cb004214ec2ee844f0ab214fc1bc802b075200fc184852f05de27740d681a710d90c2600780cb0bba113c2ac853f091211c40c685c31a850bbe007852f13ba06b469f426f89ea02c2065c02b0bb2032c24f826e819700ac0658199001e089c0a482db0a42052428984d684df00ac0658199001e089c82e853f22ee144c4e740cb8bba00042ec85c908a500ae0cc800f044e177406582ef04de09cc0158737061221a482e43098bba114427180210a6100ae065827304de0bbc0cc800f044e008420089cf0a7e0e1418c802b033209bc20080cb04e600841c2831913c6003c11389cf06120f942e98603054612642718a1106760e821c2c2ef001e089c0658273139e14fc184802119d60e22184c0cb04e609bc1778199001e089c2ee858f08a610044e784090a7d09ce00780210b1214f2137c2ef001e00848ba826f04e614f41e042ef82920c2406580210bba003c1c287370b1e14f41774385801e0fbc13782ef800e129a065c00f01960fbc13784a7000e0bba137c00f07de089c82f826f0576273a177c199001e089c0108401139e14fc1b392d509ca0e1447940cb8736066400782270bba032c22882ef07820f9c4e489cf0a2a0e7c82e89c704e600fc1b344a78332003c113814910d2411a1f3c5dd08a21154007876b0a7d0f062ee948522e90bbe0658199001e089c0a482ef10d20c26003912285df052416dc007208d09be0cc829320bd032e21d839b0332003c113802109f214f42c5858d0b0e09cc17784550196417c8ba8293139217cc4e640cb88aa15bc1cd8199001e089c0658a27139a27fc492879b05b614fc38e813907ce289418486a914460d0c1a083c109ba333a0a2c1990526418a065c19908aa15bc2d9839b028a003c11385dd000209bc36286e30eda184c0658813091618843ce861f060a271409c835909a2129c4148c3907491886007822713ae27a41ac853e8c2706641cd800f044e03a4184848b0c42184c4eb4621801e089c0cc848b073617cc3a3917c8c3f003c309c5f30a7d122e4e48a0b0e3a2822184c00f00421d72137c4550332003c113848b06122724505871d0d9a1b1c50489ad140e09bc06b4309873617cc74b8e99074a0d041de83c1061117ce1ac834089170524245912c873705140cc800f044e00842ee81490bb2126482d9169223e272443483ef0a7a162c2c385b30b6209cc4e6916707da0d648b689c50caa0e6c303852d0dc6122a2efc0210ba64adc1aa84e514e1170e1bc81990526177c1144379801e0de2200c50f0a2a41820a2c401028a170c0cc800f044e21a42f94601800e14fa2f9c149208e001ca1f905c8bbf085483345c38332003c11385dd0ba6417c14989cf0576230c67c8ff1031a170c8c441458802003c01085dd0ba60fbc29e858b0b0e230c00d827308b611540a285a68b8708544c845a7831a003c113853f0226) (q (ReplayFast.packedGroup 6 0x3c113802f00c2272424e89d9005618c401089a900e2026c15185b5138a03044e6823d273a2042060c00f044e00bc24e89d905c2000405582290431026e0078227005e12744ec82e100c2272402a8893083204fc2bf802b0bb219543cd8631000210cc21789c5076a271c04b89cf0a8e200c19084df139a02ac4604071826600be0078227005e27640388ad50b220f4a038c00f044e00bc4ec8001060a00ac010897500d6018c2b58405081a19241928273163e274c26689cf03b215dc0078227135225d4171802b0c62006c00081250fb61f743e287e9038208bc0ab893f0016030410c402f8002003c1138305005618c401085d90ece160c173802f02c61f743ef87e910f61df4038897500d615ac32b8405081a09cc15189cf0e36275c3d5895b03a6070404d89cd016613d4296409b804200ac20682a3001e089c2028273139e102c25a850280e300040078227060a052401780711352058c3ed87c505e20f4c12880ad0eda08644ea84e1121501c6000800f044e0c1417385830ece00ac31880210bb21b343648163139a27543ef84e70eda21ec0cc81a9052a016415185871996026a017c001001e089c18282e70b0600ac3188ba8805700ac0178071017602e2038c00f044e033c0f7878f13b200ac4e680710a5a1b343b681e3135101c6067800f03de1e3c015802f25aa089c4e489cd026201c41af91e080e32764085863300e2274a0f7c133005600bc0f780b8819f00bc01585dd0002033c0f786eb0b321e3430d41ef826602ea067c6c5005e00ac2ee80a70dd61b8c05d80a9019e01540b08012819f003c113802f014e276401589cd139215e4010800112ea019c08582e524fa21e440d8811138a10d427882a2814f003c00087950e92267a017c02b001e00842ee80a7005e2ddc3758b930b2a1fd417d856b04de0a8a017c0a70056356400782270056273405389a9056a2764366857b0f3607bc06780211492271426882db05b20a8c1398283082210ac2148425139e25d444989d3138e00bc09f81e50a8e4d0a16dc02b09ea02d215ac5950f1d07be00782d305c21fd44ec40cf801e089c05389d503de230401589cd13521b2c12d84d30036008405c806100ae25d4449813f056a0a0c0eb821b05b2033c4c842838056003c11385dd04e61cdc01f8283139d033e27780ce856b052486181bd2229086e3cf820f040e2eda0f7c02b1af5029e053805705e602a40f7875b002507be00782270056273400080a70152086426a806112ea0bcc3fa89d905ca15ec02b889303ae165c01085dd0d8a2ddc52489c5084201d43db821b253e20943bd84ab087613f429d89ce814f003c113802b0042177405380d916ee02cc27a82d90a6209cc39b81ed807e140c4e740d98292517a053c00f044e00ac4e68001060a15f42ee82d306220c4c18a82f505e204944ec89750ad64cfc3ef887b01b202cc0538453139e0324007802105b214c401f8177050606f42518a55213214548f440d993b21e6c4e6857d0272003c01085dd0d8a2ddc93e863513a6336c33780e9127e088c3b081d513220ad46c240bb800201ac17886048057003c11380bb0b2227642c9858f005625d430283150b66272406c86330cf2274a06cc00f044e00ac4ba80bb0b1e164c30282f113520c4c2c889d900020c1417385870b62176401085c50ade026c43d87df02c502ee01080bb05460204007822703da00ac4ba80210002019406c80ab07bd07b601080bb0546003c113802b12ea1d244ec8001085610a421280611126274c182802f25a21edc99f8162805f271c0a4802f0b3e256a05dc00f044e00ac4ba874913b200042748219017626a417082288177003c113802b12ea0bc405781ed0c0900ae0078227004200042ec81b5017616f405789d900d615ac031830503320c642c784cd09d2138c27382191396275413381ed062211e425a8163081e14ec3ed83b70f8a361c01592fc83db13a42c7802109721d6c1ef41b784421afa05dc1b5001e089c05d88c109d202ac0ccc021000201ac2b5858f054502ee007822713520b740da801b0042177405d813d04b202c43ea8131176a27643cd8229054606640f6853d0472055c4e7893f0aea0a0c26186e51b2606f40db927d10fa4ec4153819b03de256a141c00f050606f4903851521510a0e0de91f28453006c00782270042133425b84b9096a138c27384e50a76177c4ea89c5139e1b240ef8283045241e48e7851323810a0e84391e50a26475a114c25906e202720f6c00f044e27640da80210292066429e89cf1b22042c31a89c90852274a0ccc0010bb2145c1fb843100cd065600d800f051a1ada0a2c41f0bda2ad207ec01b001e05245cf40a78b12029a06bc5dd0f51032e251874c814f003c01085dd0a7616ac151409b801e089c4e7801b0bba05243be927d0e361b1411c86c913ae2fc44ea80d708a1025e00780210b1a14f2046c01b001e0a3414790aa809b003c0108c84807f003c1f7801b044e05245f889cf051a2e7a015c08d11d1006e00d81b5019600ac00780210bba025c29d803f05b216ac02680cb0042003c00d81b5012e14ec015803f0bba113c1c28535009a02ca01fc04d0bba032c010800f003606d404b853b089e00ac2ec849f044e00041da8067061200fc21889c5139227341518359091211c42d340978002) (ReplayFast.packedGroup 6 0x6c1888313062a0734178813505f2023449e8903007e07ec11c822f15b2207c49d87db0bd6181c11192a7129e1a3437d404d928600042ec83b5128a026c2b7802f0056006c0078285051a0a3c84a839f1296013404b858b0c0a240c4a9863115421ecc52a409b80e200ac0078021000e14fc1b38c95092501661bc802a80af00ac00d800f051a0a3c853403f929a254c3198944805f00ac00085d9005e00fc0358659026602340538448807f00fc0158057032a006c00780590266163c2ca8409121226044c680cb0a7d0166015800f00e200fc02b80210a76260c300802b007e015c0ca80210a62303c4be843d096e260202bc0710056003c300800f004217742ec849f0a6212c439b403f80e200ac007803f0a7e102c0de808c80ab00fc29f402f805600bc04d800f00e24b54300403f800e01c2017c02100b20154151802f007e12d402b402f805601c4007802f08161802017c05900aa00bc04d802105460324010800f0bba2ddc0158071016a078c1918cdb070e180204dc0710056008402c80550546003c25b860080e300ac00d828d01f900fe02c8055000201ac03180570056003c01082a309ca07e423c853f007e101433c403f800e00fa02bc02104990156015800f004200042d8813300d60b6420480d700ad00be02a81330cde0164010802e80b30004214843680ab00ac00780210bba0004035805503320b64298873700af180401f405589ce09d2017c41d054500ae00780210bba00ac017805700b21e243c580550f060a8c25c834706950156017802b00b21e2c3c4800f044e015c4d48631003600842ee80010bb2194c32581c513a61e84038834b0eda08ec153809b068e030402a82a3112604fc06780f7127e095c3da8235021617c44e2842d076a025c229803e8217003c113802b00b2192c4e9809b00aa224c318835281ef05240c485eb06a5033e0078227013601544498021005e00ac02c87890bba015c3c5807106960d1c15180c10ca627244e685790c96274c20b8631103620d440888488137003c113802b00b2194c4e48071139a15e401787890bba015c3c5834b135218c40108001060a0b7c09287dd103620444e284f1059901c600782270056016432989c90c96274c20b87a1005e1e2402b89a90d8a18c401080010db2275412d8071060a019409c858105be08744e283ab09ba215442f9271267e1ec41f98123073a140429e89ce80e3003c113802f00b200ac3298789004200042ec80f7172a14ec53981ec80b3003c1138057135200bc362802b0c62177400085d913b21bac372879b00e20b843b68975038a073411d82a700b201540558061112608644e4865524fe19bc49f84d904b221f40f093b080b3003c11389d900e225d402b85dd005e1b9437584e713520b84362802b0c62008400083050352160c02c927d139221ec3ef8ad880af00bc362802b0c62003c113800100ae0bfc04d89d5019e16f405789d9060a160c5d4409b805e003c11386db01362762067c057005e00ac00782270bba1bb437180cf172619244ba81d913a5033e0078227139200bc01585dd0dda1b8c3c489cd09a6015c36286310042000412380db138a033c06080b319aa13cc15140cf83a205242ec89750cb2075449f860b03110306015800f044e192c02a89d303ca224a02bc02f0d8a00ac318800f044e000406089d90b7a1b6c4e689d5019e02a410c824700ae194c32589c913a6105c55a85eb0bde0fd449f405784ce04f43cf84d3005e00ac3c587890d8a18c40078227004225d43c182a300ae27240df857904760a9c06d89c507ae13ac29d83f11396273c01f843d095606ec9d8882e81b715e41ac8811105612ba02bc13d0f3e00bc362802b0c62003c11384050c92015c13989d31126273c2118145042e271427589ca819f003c113802f0182276436d89d50b7a2734269802b0f12008405980cf0f060d12067c02f0d8a00ac318800f044e0004329864b139201944e9800b082e24fc48b85ef13f9030601786c5005618c400782270bba00043b3809b0dc602bc18285830181026e015800f044e00bc362863100021b744e6857b013604cc18280c185ce2ea204dc7670056003c01085dd0002176404d8453089e14f427682d9076a098c2178654813700ac1b5800f044e00840a4853b139e036c2fe40718ece00bc362802b0c62003c11380210bb206d417287830cba195c202840d04e60a8c4e7857524fa21dc9538071149219bc2a54071801e089c015840504e6273c010840d0546102c01786c50bba174c00089d50dc60c6427486030966271410c8d9502ee0dc417e402f8056006c0078227004217742ec802f093a276403889750ee21e0c32e82e50546101402b84cd04e6224c4e7813f03ae026c4d480af03c6273439b82530eda09a46c989d50a5a086c4c8409b801e089c017849d13b200ac2ec80710cba101413989cf0aea25d402b889303ae04fc01087710f060a8c26682e50cae1e6c318801b0292026c11c822f02ae49f449f887710fa19bc0fb92a72762275437f86fd0bd6082c0c482711321026e0078227005e12744ec802b0bb201c432e840504e6273c2ba897500ae224c0eb87830ee218c4010822b007e1b242a089d480e3003c113802f00c2272402a889308320004038837b03c6048410c876d127e27540f08c6280e3))))) (q (q (q (ReplayFast.packedGroup 6 0x30b2026ca7b2115011641f86408087001c83e40418992509c02e88ac807b0004959402f849e1d3a015c03d264e4fb42209045206a1154017836d00564ada01ec39d0876126c01e93311f6a31546c9835d005d00fe679903e807b093c04c403b89462f7a017c0010d1a2be481a8331000e40c4015802f207e1674a08904302d638da017c3ed289e1bc40b8849b0776410c1a88abd049e10fc01d402b800240d496f802b1e6e16bc3af903e805700a4820802b000217ac01492df0bd100ae79b85af0792321c82283a50c5e053427c87450fae410a014c68d16ce00a481b8b351602213c79b4029966a173424f944520710086000837280370e4c28d40198f02141427685a2802f487c79e400f884a2f62006c5690072045a000c00d001e10c400b800100de0192007c06f001e00040068cd5002e171c006400f8002005c26d800d8032005c00d800f0042000400684e90546164c2c383070a4603ca006c019004200a427982a3001a0132014c0190082005c00d8021000200ac014876d09ea0a8c2b78071025a013407983070016162c1e9801700360c1c3f785dd0d8a1bac05d85a50c620a9c16380430f3a015c02c803d122a27ac4e2871d03b900a60158019003600842ee80290dc600bc9174029802e006c000803f005204ac0354029807e0bc4014403f803200a413681e301b100ae01580170032006c00780210bba049c9bb83d30a461b8c017c58b068900ae017802b0032010400b801b01a6003c01084f5054615bc01f812d0cde0c1c17586050c96295c14e8631054e0afc01481f30d8a010c3ce805700b200f44c9891513d62504022895c80b3005c00d80d3141624744cb8945008a258202bc01b01a62494513899d12ca2524022c139023e0b9c12e81db2759010e00b8a0913d2289401ec4d101b500a663a801a8033006c010803d00520064337803f0546139c45b402f801e023200cc02f003100fe00b801b001e00042ec812d00ca0c1c17585230c0a162c331402f802600f401084f1054600bc01f8029002e006c00781490bb20c1c03f82eb0a46073c2c58b14805f008401e84f1054600a400b801b001e05242ec8607025a0c1c03f82eb0a4619a40e740298036000401480f3007a1db40108129054613c4273802e805300f43b680210052010c2c682a309e200ba021c021007a02cc014c587005100fe094801a807b01bc00d800f000200f407680f30582015a01ec0450082005c00d800f004217742e980010bb202cc2c385bf01060a8c35c818d007a02c402c808b01ce12e425a8537076a010c01f82f10eb6006201fc18d007d016600b83670292040a022c041003617742e9804500b2038c03d86b9014a2d3c53640838b0e2b3a03dc01b008a016407185bf0165016600d922f00360114080800f01c2015e14e82e90161011600d800f0042027c02b82a300e201643fd812f008901c600d80011a79015e050809f029207c424280571716357202bcb51003617740008bd10b6e16a2020c057008201be093801a8083010400d800f0002101c0754041801e010202bc021001e0c443b1405587da51c2026c01700360004023c12d00c901162c380b2805f02d42d681e2802f011400b802f0042011c2c784e71ada0a8a023c045002e22dc00d4045805e008418c80451491005e00080170156006c02680ed01d600bc27a8083000200842c782a3084a10ac023842900ad0136010802f09ea005c2c782a3084a10a400d804d020a0b2c167830c809b008401784f5002e163c151842b084a000402682af0091013601082ac802f00bc27a8021002e0a8c022c04d008a0b0402a40178036003c0008429084a10ac00b806f080e00b4967830c80df0004212842b008e10a400d800f0042015c3b182c30b51015e0d6830c80ab006c00081290b1203b2022c01b001e04a46ab804c805f023c038809703f201542e0806f003201ec00d8127005d00f60618057133100be0a48071012e07e40378019031217ac6588055192a133400d800f004217742e98001016602c43d184e3097212d42de875b03e60b4c18880eb01e6011404486bf014a046401e830f005e026a044c01b01a605245c582210d1a022406680bd017e1f0451e892f267e160c091409b932209844b8409780de0054047c0c900a9021e45880f280e301bc0388baf00a901c62e9806f0c1e015400d80c9010e09ac09380b080ab006c093806f004201c4015804d054610ac02a801680e301bc00d80210ba60004038804d01d60a8c214842b0c1e005c037802102920624043831d044a0ab2038c06f001e00842e9814900e2163c15184290856183c00b8189011b0c5418e829c80e3003c01085dd000202e417481f3053a1b8c16082bf05860c94488842508560b12037c01b0042177418c842700de0c9415186e302520354026406f80420c6400d84f3116d016600782bd0539015e06181790d22285a02ac42b0fb1013600d80010b12165c079403f80de20c44be808f12e100be00381128057003c189831b0539006e017801b00c201c4015800f004200fc18c80b309e6001c298853e807f00ac007801b08f2015200dc02b001e006c1b3805480370164038802b001e006c0b78057278e015200dc09b0002006c0998bce8037026c00d804d0b6201c4015800f004211ac300401b928a026c01780710056) (q (ReplayFast.packedGroup 6 0x416408190550dde0acc823409d829a415a049c07120ae005c4048e27209611540498bf7209d024e03880171c4e11541ca903104822f047db9055042a1a6c3768913103101ee038809720ad01c600b803101c601c4858904320d201ec852816f15e23f1c049909d0a1e110c9938455093603140068b652661024e82190a502de41a45788fc7024602f203dd0b120d200c403d85eb014242b410783951c4e090422a8fc70d3650ac12d809309c2027203dc117213901c607180db01fa005c0188119023e01ec061850f00e204940b780a3077602ec62a8e371f7a0db42519447069d04967e190811a2e428a038c12502a201c442c412582de035c840407b823200c400b80e301b6047c03d80d9215e0adc7e440d98706036208fc5e70216141c0614119802e036c07180311012030c08bd3dd10b1036e07e80e3002e036c08f81190f0a04940948239022e05bc7e1942b214504a6831906715823ee2092c125000e08ca092c001066208b411c906320ce05bc71b800525e20db41d641238b360cc4260854525cd04867de94972109047e00b85e7023e001c073907e823f038c00b80fd01b6040a08cd09b0d42418208bc00715e23ef206dc031022e35341dd80db0749045e40480c281fb038c018904501fa307c16a410b8bce039a082c3ed273d03f60719045002e0cc481d80fd207a40cc11c810520821bbc5ef942b2882126c7da87671b1a15b42a6854508fa0db422785f50baa4f62082d03b00ae0b52081c47b08b633e41be8c8481fb40ec00b9033047203f4820942b1f6a11f43a582d481fb028481d40e3802e0cc403780e3012e42940b7934f00b23d1a07bc3eb1e89039ea2a83830f460d9a071c017012e202405e40cb90122102050c47b1c4d01be018814d2085015e037845a802f00c405080cb20f241ec02b80e30a1e0ccc00b40e381ae41b202bc0cb20f2412481a907100ae2112070c4992725036e0cf8a4b0c5d005e00083a50792005a02bca7b20e605bc02b84c106d21a0c1b68e3720ed032e05080310196036c82b80bd000242c42878c491a3e3d1a06dc0a1019600c406d905901ae307c82540db8142032c04480310186143c66680d71f7a417422180711c4503661b4849b264d035e251932681ab0f1498740cb8062028406580d5288a210206ac33727564114067d23f149a033602c8f36819740c482c8629208d030e0039088809b130402640a1814202fe05f8030814302840188097214a0f0c9879443210d03061e28bc4814f37bc82540a18062029c05080bf829a41e2050c031012e410c05092672159028682b80a1066602f600390868177001c84240a78062025c83c827f213902860009057180e2ecc8544077800e01dc8364097829a00c204ac0072102421492e905c811f1a2402b408d8316057a045d26720a90226a22803080e3115404d40598002487a018d039283600c2020c16502ce06d4116864127ae0252006c0010bce0cc40628005091a0d549f580a5058e0032018c031209a010400382ab20f9010e1c09422806341340218041207201c48469093006201ec7df80590796424202cc041070600c42f3936308aa121c24084410936016203dc38300f501c682680411012010a020d04d20de01c40208fbf008605f401840418086000402092b280e3424c8378031011201c4848845f0dbe0232038d06f2072424c826905f006201c4846816f15e205447df8205018a029422a808f0cbe1c340459462811f4cd499840718472178c038868126764252046c03120de40e48468d7106da117c6858fbf00f71c34a31807b011707d4135818880f7000495983ad25e101c60009477278e0e2c9ba849b0da61bb430a860f030a191427d808c808b000434383370bee093c18f87550dd601142f0406b887201162c58733257d00c6000908b00621a1c035804520fa0cdc3aa844f08aa01c484687a720de116c237807b209a168c2c592bf0e660c7c2f04071808a41f4038906f00a22d02018d0392126417c047906f012e42440458051211a1bbc107806b211602647df818d285608b466080b90e1e32bc3668cb7285a00c204cc09f089a153445685cf2546163400d408fa126022c022907d21160ce4038908d06e2023c8488e3702d6059c12180990ede3efa04ccb61018a11cc536408f80d6422c3419459089d01c681c905f01161d3c116807121221acc7df93bd03060314a318a8114d901c6035908b157e502c7df404f800222b40628005009e004a035d08b0986023c84680712122126c0358bdf212501c604c808f00e1026e10283d8811f023c81c808b00d6126c845909320be060c9f2809b27f6424204dc001066e1a0c2f185e10da61bb430886150c8e0e5c947408da11e025484a406b811a41bc116809b2116022c3e5816702d601ac23e8b5480d740e4035905e813f11f425e409b811a026683780978dea422a046c08d00e1023e261908a80e30004022907d211a422c1b88337169a01c2046c22d0e9e022e0228089968241f203dc045008501c690f8f4080df12fc25d84b10bce11ec1be834d0545013634187f91c41011682f804d2116423481c84c100e24244107806f25aa0f9403e8c2d21261a2484a80451556423a038c06f157e2db47df406fa09a13040b7806f065a4242037c16f157e01ae5788fbe80b314c41b240578982) (ReplayFast.packedGroup 6 0x5c014804500ae089c81d9033208a410426084a5024616848a48d7f031a3ed481e8ad30f79015e02b909f17ae418202bc51900ad01160148017006201140a69043210e41a405390a902560222053c3ed07460f2405e8f468137218c1ff4097971e03145fb845514d9011600b8097208641a40cf8045208641a400b8029095a022204ac38306ce5154062801516a61314215848281170ffc82140898df242b2037c47d16a501165b58fc6805300a481a80450f32005a014c08900de0114014801719e600c455e824f02d61d3c03d85f921410226014843b006202241f78d93208a089c2d089d1019d02260378045002e00c4403903f0c321e040178b0880df00a4018806f01160222037c06f0052011400b8031016e41741e1819f1bfa37fc38c9405045a4ee419f93f9074a4fec0ff845708ba15cc20a8207138618ba045c017016e0112037c045002e02dc81b4045805210ec0378045011641e425180951b2a111204ac02900de011405f808b8062005c0458095216200c428783a706be4c9a04ac4a301ae41ac5fb83ff27fa115410283d91f91022e00b8031029a37bc85288070115024e0e192828117507c854407b87da33f4585843d074d01be014803100de41b403d8089826e48fa03dc097210d01be0148031011241e40a68c1f20f50116014843b006240d4821923f05a2364a014c029008a41c400b802f212e00c4a22907f0d8a093c1b88e0b1c0e1e9c98783bd285a42641f6944f042e0e9a022c029002e00ae2618044805300c40158029027241c2014c06f005240d4070907a805300c4037802b00f600a40458def0135022e19b9063210204d434190a300b2083c07b407b866e40f4725903716020332037c02b0062025c83c90a50786023c987908680d714741a4402b8056506c00b40438dee5042015c0170062410c81d806f208a00ac81b8043283e40fa021c3ed0a1a1902015d0350053392c0184017806200a40159059002e40c4051939f07ca0f24405863f1e71005e0218029005640c400b904f00d601ec00b80bb008501ae343809501fa33d482a806b1f6d010e01880290086412405394452091010e0149051206200ac82c804320aa11a482340438052005c8189049010a00c2015c0310052022c818802b033e024c02190548127067c09590530ebe02f479c408b805200ac8248031014e02248244043a452411a015c02920a2005c81880310056412419885e506c6414c0cf9481101500ae018802b028a022a015c6851852413a014c0cb0086005c01880290186024c090802b01d2048681e90a3214e418c107850f03fe31541168fc3191e1112061c0cb0052005c0188093018600ac074c16f000e417419690848187005c34280cb005210ec021903d2146418c10781ff249a08b413e80e90c321e04284885b0e76131c5bf4029819600c400b8029008619fc09781210bce04f409f81490186143c42c84550c022e620a4c16f20d6143c9a7880b074e2dc479d413f887600c481990451b262d2c1d2413da07a429c3149062825f042c014402ba06e00ac820412182564eac81b903f037a045e1f6839081d340f45d990a08197024c065884080f71a1c2fb84c308ea11bc229807b0a79032e06580170126010c01482d528a6001c0b78687013e0482065c017005202ee23d85f6812700a4155801680f7162c2d14043812600a400b803100f6045c02180c281374224314905c80f7179419883630136010c03d409ba07e06f41c8800707ca51cc81b40938052005c06580930bca2e4434384f701fa025405d809b00d70854035409b9f72083c035c6870bee130c03540958d0e11ec5e08cd1071a116c228855d0105024e81d8b9105a900a600b80310052024c074809b012a40d483d907320b641dc0b78af1041e052204ac031025e025409e864f215d026e01480e9002e19fc04d903520e605bc4228b95284604fc1b685fa8137005c049802901d200c40ab815f027a026a0afc031288a030a0abc43b0062364c91f412f8876364c930904081d300a4049843b002e00c409790351b2a41ec82d80e920ee083c62a814983fe3eec1168c8f264d03a6074907a827b19449cf40e990b24c9c22a849b19a203a43a287670e4504be0498029002e00c40a28497025e300c09e4145836600c209fd42709922dda09ec63d210904be93390ae8127005c049884500fa41c2049c031025e024c09cd0971bde511483f4135866e03046f780591e8904be0188029002e024c81d909f0786067c0388c87213501de02c8f4880d7115403584528053005c03b93ab0051026ea298def27724c847de84550136496a000c00127dd04b600086d0825700049e4412980021dda092c0011a3d047e0008d048233000471c40fd80025192071c00125c9036e00092c2817b000496f400580020012050c0010bc102160cf8070805300c481a8085207a0f0c933904100524c3c81b4029800200a4199859d207e06f40c78d1f0b5d02160428030813b1bb434b4085a4ce06cc820407780ee021481d8841212e00040b7934f1a3e3d0a042c085108a024e0188017078613fa042c0170d0a30ea03bc07720e202244204077802e00c403b8685185101ee0cf9269077d01c60b68084802f00c40388017209e01ec82c8bf120ae2acc06b904a802f01c482b809320a240c400b8031013a))) (q (ReplayFast.packedGroup 6 0x1740b7824f190231d20bfc05d078e2af40f4817f02de0fb4037939f21ce4e6481a8299198e48ba02ec06f02de0fb403d90e5273e01720b7c16f023e432c029c00d000e014a0b7c195000e04a485c812702de06645878fd28333049c06292f10492090c3ba86a5020208ea0cac06f0252436a0b7c49b0946091487f40cb824e0fa463a406f8196047c037816e831700ac0ca416fa1a20464198816f1fae01640d9416f801a1bd458940cb80de441408f90fb019e40fc28880bd24a63d62037c11f02de032c0378cfb21960034015818b21aa04fc86b418ba19600ac09c416f8232032e065806f023e062c86640cb80de047c865406f82de032c08f806f0332003405e81b30362001c7e541b1800e06c20d9c6f508fa031404f93eb168e173c2b4835483631bd440a90c083330464065406f87da046437a800d005635cc0ca806f1fba05347ed41958dea065440a814d2231065640a911a82df047c0658b43023220f401840cb819605bc59940cb8196047c0c5c3310315032e065816f823e05ba0c5c3ed2732023a0b7c331107a023a0b4c5e70d06230a0b2c331020d05663a3862a829f0f5493584870d1504f6065811f21d1041e01280048197047c5a140c38776321a05dc1bd00b2369c7a840b7800e43a2059c83d001902b61ce8040814f4d3c7d340a3820e00da047c0e3001901060908041001901f61e280a280bb053487340418082017403e912300ba01041ab90cb01764ea203ec05d0082506c865405f845a4bc202ecb8d008221cc029c83d21710106109804100a600441c1835706ce0f9496980ca80a701040298011025a42ec008828d103a456c2568c911fcd014e1c1836906ce000402f805302d202b497d404184260174a06836d008200448b58a050022030a02ec213008200448c890cd008200441ab805d033a032a02ec011029e49a40c7816b27e64492027c01d0ab6157c5bc404184260102026d49f02ba4cea020c011107a511489a93ab21b90046020833301c6029c018807d011e01340088041098251dc0538785009e017405980b72316432c8c4918507723fc205bc13d21fe02dc8fb413d8472056492840b3a2aa448c148816f0401029e2608d1c80bb44cc8dc916921b62dbc80040419c961e1419980e3011e010482d813d22e5010619980e3098201f40209477011e1e14092839d001a12840c59251238e2cb47c840419c960102008c333000a13041b492d500ba017c059801102c901060ca8785098201f4047812506d645cc88f916d22e2431c7ba80a7008106563c2804d024a06547b190b5002e44ea0cac785011e0ccc07184a1106d062e93190e4830b0c8c0e7417d8a2a494a0bcc193074e06d45b44109821203c20b7c15f21710566148816e81130224106815882e313e4147938482df47e4a15901a81431a1c050416d833a50140b1c22d2675057e1068fe482b74f0c7bc415984224302044cfcb041e3faa027c4c1066602249988da1009d00663438019089d026655f809880331a1400c4157863a07aa0a4c271036105160f4830a827f14545d8413da5ce0f946b94139829a435209ac14d21e504b69d58135221204b49d590cd023e498c09bc121001904d609693ab0992509c1f2945521ba0e8c1e281251ea904be0a69108825b4eac620412382de49449d4818b1bd5048619980e280ff01fc031411180b23dda014c0290885042e26783cc81ef48ec00640e9a69e3dda05dc19d0175039e0a68f8081c305348da40d98226054a067c0230001033601180ff16f1032e8bb80c3824a3dea05fc14d202102ee7bc812522e902de1078096813b128c94a409ba2d202f47bc4097812e07fa01fc19d007d025e0ad8150812b0d0c1a08441088615c42a384d108360442045c14d22fd022626088ac80d71a2403540778c3203f202bc09d0a0901165888f50807f053c0ac8da680772984934402988aa116200bc20f07d5003600680290662005c01883c7005606d401d803f008a527c55e816b269e01da022c03b016e4184835905d020a33cc832403f816e411481d9037273e0fb401f403b816e0f1c0da803b101640dc08b903e80770cc4095812c801b00c4022800d20d242c4147803b0a1e033201dc00d20d2410c00b909d0112011401480950205003602b801700620114014800d0116030c02880bf0076025c04d80cb0175025e02880bf0076025c287828f019b196c0514097812e422201dd06b20ce4174082803b285e4192061c43b2066411482085a11b261c9a045c00d008a005c014808b019a02ec06180cb0135030e0619066819b022c066806f213e032c84d40cd80de4182061c0bb0186032e107828f293e476c0fe40c39f724b8c05e8f3a814f05ac9a7408ba0664114820903b0b42014481e8193036a05940b4816b045a38dca158bdf06da3ed424d854c801b011402b8017006200a404580a7001a02ec99384a3170e417205fd08101ae429a053c08b008a00a404a800d0206418435b8c911f81025600b80510051022e02b8045006240dc82280d70052005c81d80510205015e0148057208641a408590ad041e022c00b4057802e00c4022802900ae029c05f809501b202ea05fc43b008a41146c990410b423402053c0290bce029a05dcfc916da41aa053c0e70051015e0228029002e015c05387850d6e4184926909a814f) (q (ReplayFast.packedGroup 6 0x37204ed101252a33cc66c407b807a341c1f7807f044e027403d8177001a14fc4e880df00b203a441e8f7681d305b4624917481bf475462480591f3d01ee04e8d07007a089c1f7807b001a144c14989d100b2037c14f89331f45037e0828bd702b501ee03f8d07007a003406f807b107a463206fc93323e9027601e802f219220f481b407f83a2027401e807f1a0e053c06f8d07001a50440b5942d045a4ce4074829f19e60dfc7c040df807a01fc683814f013a003428980df0216046c9298f7682370a7c18b8f7c82170a4c6928f7881bf34a4149851301be126c08d81630171027601e8d07021650b4006822d19e648ec8c0918d013a46a20a7c22707de007405e8005094236544e8410b801a02cc8c0918d198a468a03fc1d100fd035e109910080ff00f4113807f003a02f481a84a11a0e00146cb83ef13a101fe06b8cf3007a01fc01790371ea2144c683925321d1035e01e807f0b42341c6c980d7285a003411680dd019603b604e933b21a903760b390e881af00bc877938521e501fe87a9045005e50b46839101252a128c127911c80a705b47d04045805e43aa01ec023007a01140298127049e4bc2029c023000a0cd409380ed00a622b2022d41b008a2aac015911717ae4342022c07f02f2341c03f814f01ae1b14022800d02ee14fc0e1817b2026375c6e9929501ba037c6b98de310b215542c08413021505ee0ea829f0c523ddc05e817a83ab2cc48c041c3a3aa18a48ba40459a0e01140a7417b8c76459a0a7c07f029e05e687591d92012311c8bb414f80fe341c0a7800d02f250b4116817b24763fba0a7c14f02f3341c03f817902f640348088fef200e1da4147825482f705e4683807f01ae05ec0068177053e110c23085cb02ff459c05e8f7682f705e4683807f01ae311c8ba863b019e459a0bcc07f01ae404c5b6918081af43d4004942d045a032e99d90c880ff341c0bc807f01ae00340bd8cf30386032c80a83172039032e14983ef0196145414f85cb02fe3dea0e1d02316da46520c5cb591ae505e6683807f01ae089c0bc800d07de062c289829313a224cc0e18bd71fe1070e14f805916da3de20c5c933231a2db480d417999e600ba06bcd0700fe05e400683ef02f6035c0e1942d03160a4c28a817f045a0a7c99d8f7a831708b40c591948387070c149851502fe0c5c14f8faa82ff016400e807913a20c043ff817e8387408c598919482f700bca16822d22164cec86641799a0e01fc0bc817b285a003411689332476462c1bf918c82f705bc018817b0572462c8c38bb1231905ee0bd91fb0b9640620bdc4a31a52406c0f1820d017a0fac7d4417980fe341c006893302cf44041bf90fe808b33cc022407f80fe33cc03f814f9a0e076a065d01516da460a03fc0cb1a0e077401181270002035c03f80ed09f248b40bc81d5051e059a076c127004603b4917407f8046035c093807f277a4f943a781b5029e13e40b3949f245a46420b3d22d2401035e8f79015188e460a065cd07019601161258023024e093c55e824502f608fc2638065081e2a9c21285370ee60112065c1271a0e077401180cb00ff070c03f40cb80460004093880101ae032c63a8167047e0f6a0f1d1fb237a340c80d41e180f2004a06bc22d029e13e40f081e3267607ac08280d7161e40aa0f5d18b1a063fc20f1c1e316da11845fb91a883c7406c03d902c83c3078499d9169020a45b20f0d1bd245a472a0eec02f1a0e33cc0edc1cb158e5044a1687750046049c0a7806300a6002c45b41d98a1a4cf2004c00921dd07568c88ff722da2abc8cb4195888611540a986c10225062e5b6933b204503b60ca80ec829f03cc15280ec808b049c011922f196a03b2015c63100130114008802f001242dc86481190cce40da004c045002200bc0a78fd12192062c86c81551c7e38ec28581d5206e002401590f280130a341018193046208dc0dc8009040208249ad41d58022142c874925f1a6211545c08f50831700bc008850b21d2046481b871903150116022814f03a718740204045805e43ac0e990d9008a00bc9908fd0808b3f4487590d908c243a4010804483a70cc4071802f206e432405e828d217a3d420a7c02f029e004486481d3206e004441e8667216d074e0a7802f002243d48648011051e2f5c85b8203045a08e463a84c321e5053e0a781d180820706012803c837f02b487b41bd83463d4a0a7c1bd005e432487a903721d63f440a78c1d21b1053e81b8fd121d62f7487885130bce053c01490e8829f179c81b814f14c24daa0dec02f037a0e740208fd121ea43ac42c8461019e43620dec02f0252010487441bb866e01620d8c0c9097222da029c5870a6e16e4265402f8362014c01781bb15e6142c0ccc337033106ee88a850b029a43ea0d8c053222e43440038bd7217d0666071802a80df0cdc083405380de201c029406f80a60e74017806f0332046400390b500560534872419987da0e7487381191ae600320cac2c10ffe0a72029c11f2196047c0298119005d05fe16082a080bb115427c8d82805f0174579805d220a05fc03790e1032a00bc6f7910c832b445406b814d222d05fe02e811f21f5017602e90cd02fe2ccc41e903a82ff017409490f700de201c86e416f9266003202ec06f02de01744038ad080bb05bc1f6839d00ba4e64006405d82fe) (ReplayFast.packedGroup 6 0x144a08917a80a3004409f811920b900f6015839d00a6002c19b807f00a2504401e816b001a0164566934f1f05014603f805100560e74029800b066e00f40068059012a024c18b919d22e603547c14095873a040c1ce800d012a468c14f8f7c812b0e7400683171f06469c1f581b325c611b2049d1971efa03548b6407f80a6002c19b90d7007a168402c90bd1e990146029800b002201448648011066e01fa028d41f00560e74028803d03b20032028c00b00a600ac19b91a300b201447c1805522e5014e015839d016600f608c800a8057341c015941102d6024c01e800b005650b41168d07107a080c006827d0a6648ba015c00b0056341c008807b0c2e026a01ec02b1a0e014ca169411045a05ac01e8093a746432a01ed3fb0079014e0158d070016004403d80932316461c8c687690aae1c9413e8cbd09f20cdc0cf82930062008c02980f100b2101c0d68c6e8127002c10783370c520fac02c8fa8805700ac6839189001643f44398119001901ee01790e88057024c04a802b00f6026e005833700b2056a04ac02b00f6002c19b8095001a0a345628d2500b21a7a04ac33716922db49e180591e5d024e015807b0016004486590e9005e15940958b3921b620f4987800d014e06ba03dc50b001500aea0d802b1a0e50b411690cb007b4cec880402ba836002c008802f21de43d486490f3005605c41d7400b8016074c01e40438a4a0a64084400b8016010c03d400b80f6002c6838cf321ee04bc01e407b801601143cc800b008a341c01e809b00f6025404280930c2e47aa04dd19122ee460c1f692d31ef602f49fc916a80f7002c0228d07007a01ec04ad1d1029a475a03dc08500f6024e01e814d23fe201c8e0407b8d1a00f438c91e923da46dc0cf88731562054c0069015040e01ec8f3866106e21e9c31585f50de6153a03dd3c300f63e82042c19f019e2b14006407187da4b4a034c00100460ddc006400b8016341c01e8069282205ac03893a3219101c603881cb01260534042941102d6072c05e8095269e3e0204ac6190d0a1e0407e86e88127186409c86850f021ba432e807707ca4fe4863408599e605348b887fd06b64fe2038c043219501a60058d07007a01a4038808522fa024c00687e708ee05fa049c0cf24ce459a042c03d02de033c04a916d24ce467a038c00b007a341c0348071001a24cc23b8f77017a50d48b340718016024c01e8d0700d201c48bd814d22fe067c06791670786021493a917880e3002c049803d1a0e01a4067809522da05346f7819f234201c48cb4095812a2bb408b4095829a201c8b84093805e4322034d0cb22ea461c0cf80692312063c0da93e5230a1984315809306c2026a049c3eb0d2a1a44220835d0be901a6865918722ea1c643468069001a067c7508e9d27260a1c140818f036a06e49f291850cc249d431585530ea621bc9d881730e424d3c04d4069a196034c0cf8ea11d3a1c640679169012a054c9e1845508c208147bc8d151fe1002e68380b30016341c01e806919e650440b581cb158e1864011812700c607d414c80eb0126027409a8af1017d02768748af1200d024ea0881cb0046049c03181f5158e040411d8183039101a60058d07007a01a406580dd013a033c074809d033e036404984f9247e48a48d940d9833e036204ec02321de00ac00090d907860e9427c80e10127092c0118093030208ec14c809c81bb43a430b91d28197032c06f80cf01ba03a6074819f15620f0c9e19405045a0e9410184f904fa03b493a900d26063e6a076cf992606402a074c023236246bc145819f15623e1493a8fff01fe03ea06ec24b0126060411d875701b9037e01190ef0056000486c83c301be03868768bab24e9037e125809303021c0c2f1823b043e0fea065c0d30e3243a47678ecd033e033c8d593c31f2a054c5b68095040a349c80340699a0e002c0118069019600f406780e1029a499c8f140cba1d2474c3268001235501a6005803d0e32341c01180e9026a1dd43408023024e032c0e380df00d2298414b875709f2322ca0280eb02020b1c0c3819481d3034c8748ecf1d9a067c5589007000246ac04a815308aa081468a93c31f29037e3ba81c704c90376646820507fd032e3ba8023024e2e3c0e38c7280f7024c09393bd05320c0a034c12700f648ba005d41b005e341c06580b30eea00f40e58ac70006504414c8127245e018c27c800b00d1032ea16822d01c603da053c1cb158e366c635409d820203c203fd3c3022101ee400829880a70ad489b8790807b01ec01e81251a0e01fc04e80ad00a6460a04ec0ad23dd01fe03d8d07037e00f603f803d00f6341c00683ef044e027406e80590196029a06ed41102d650b4116934f24763dea04ec227013a016405383ef01970a4c4e88bd70575029e41e9194813b027405391d11f2e05dc92940a7853e3e8418b8faa813b3eb40a1919480ff00f403d8d07001a0114a16822d22160a4c10190cc80f701ec683804080f700f468383ef00fe01eca168227001a08b404e80a702ee14fc4e8805901be03a499c8f76814f0274683803d00f60034a08816b044e0fbc0658cf30a26029c02c829313a1029e0c5837f014d032e683803d00f60034a16822d126648ec8c6409d80f650b4116809d019643d204ecd07007a01eca16822d001a0274679800d01da)))) (q (q (ReplayFast.packedGroup 6 0x15c40eb86cd0455011e6898714808b010c007802d003a0cdc00585db0006175c03c840d07fa018c0238657008a12e405580af054607845f386e50c123182023c335001a0cdc198878107de089c5f889d109420a3491f9122808b000c03c80630662176c19985d70cae1bac37180a91a26204c5f340218626010c18d829b001e00b400e833700160cd406380dd0d8a091c069802107de2fc4516898513a226e446884e105ae077a021c079001e000ca1c400f87ca00b4198833500c2003c20683fd0086033402283dc8087007419a800d00860cdc005833522460a3402f820280870cd4198833700164fe489a93992265003e03c802d081a003c016833700060cd41fe81c5039a01140d4804700fe010c11d80d1014202c2023c00301e6021c04c829901a202c2022c5b9013d003e01686530006055c20680471cde013c2dc801d066e002c2ed85d10bae0cd42b4800f0ace01ac53786c10e720112023c02d066a000c1988b75035101165f8805a805b0ccc19a8045005a011c198833700160252023c333066a01e4553800300c6165c207842528721a2a022c02d066e002c0018079008e48e2016c0c500f2024c022833700160cc41998003002a004c01681890a5651b2016c013000600b400a8397008a024c0248331066a0152024c013002a0cdc00583310bb60ccc2e8800314da029402483970c1a1ae461b8003005901260a480488127011419b800b06660cd42e085b1081e01e400a8013073231b40c44045866e002c0228333066a48e40508be7154e0c6405a408982be448a02dc33706621fdc24a8a12803f007c4cd40218bb6091c06986d6803b020419b800b06620ccc00e8020808b0c4c0c2401d808a022419b8333066a01fc00e800d044e0a3405d401d83620072022c0452756022403c8333000650e409381b1003a002406292f102c20782022c045045a0cd407b4045866a00349d5808900f20ccc0018093008a12e406f84c7018e0314055806300b607340ab804f04761d643eb40df83c2037c5f34045a75600bc022807a81bf0cc42ed83330f021a7466486e481274cc42848008811301e419b800b06660cd406e80c70192024c06f888f01c24eac04490e921fe128c11c89b481c3049c19a800d066e0ccc9d58c41066624cc91d823921e5037e19b83330006019405c858f0995037603c8337001607845f380dd18ba02d415480938126094206ec0030266037206bc079066e002c1998003018a07845f380d709ca223c26580dd8f72019206cc5db0ba203540db404b866e0cc42ed85d1000612542ff84910ac2158c0258ce90d75035e9988da1115903562ed85d10d7e0b2435c40498a560122069c331066609e413d870b0e122d7a065c27904f60782021c33100060cd418e846300860f7205dc50313a102de03c800302e9026604c80a184da09ac0f0409985d20a9411d82bf00d5024e00182f105e6018a02bc6190126015a044d14f275643da00fc1130112026200ec079003a049c332801f03520ff404fc04f0655019e0118066808b4eac004801b013e50d40228689286a30a4022409fa756436204dd3ab21d9013602680808133447c8928fdf1a0644b2016c02d0091008600e80790042027c04a943900c648e40998aa7081e1094345409580f2007404a809b0132049c33293cf2892335455383dc813f01e400e80c503c22f9c04c80632472109c099840e813307a404c409b83ce026603c801d039e0c4417b81ab00ca4f3c5538a76812b055c0e783111551022e0d3875e81030204199810700820202041c213026d02069d58a1e80ff0fbc027801f0a6d016e15180810351011e332806502ae016a00fc01f00f21034023405d868601741d2406b803a315a034c2930a2a196c6f14057866e028201cc68709861baa014c4b3064e0ff434e8b89069d006e01493ab00721a24939852909f211f4035801102aa04f41d283bb00360d3a01cc11f066200e4071800d024a015c109812c80af047c9d581bd24d20fe487d403980fe4eac00390eb27564324014811f275643a419880690bce43c40a690f30176029c01c809b187e015c00684f91ea2115404a808a80ff4eac003880921d620242f28069823e4eac03490e880730cc41b186850c3203f4288809a805300a40b4847d00720e3c95b85cf013d00e6014809902d200e403f844b013d00e6014811f010611f4198800500724faa041c47d016e06cc065807f069e147c04140cb891e0f8205bc56d19be1132043c023010d00a69d58331020e032c0698c41016e143c014850f034a035400640d3800e43d2065c1650662038c0068d93017a034c06a82930195035657a83a481a7035c88540cb837a0642021c31b008502fe19c873e816700440df4009805e0022053c02f21dd027600590ba81370e9c1d2844307ca0eec22a8a95069d015e2208cd30936015a049c7810d12024c2284095852e216a049c7d70ac60bb2045ca7d1a56345203fc47d24e6173c1aa40558ac20f72029c00b00a300ac01ecd07033100ae015800b00a6014401e801101150146005833700b2014c01e802b00a250440b58139269e039a028c02b00160cdc02c8053007a00bc028814d234245c402a8f8080a31a2437a814d23423e048d2922d25c613e49398ffa807b00ac029800b00220cdc01e90c9230245fc088934f02d6) (q (ReplayFast.packedGroup 6 0x28c01340218042006c558801080430014005801e8037006c01090f50012003c00c8c3f0122029a010c0050012006c875800f0032008403e90d8804300241ce8081019e003499d815d0761006e007803f003300140058f6527563d42008c0050061002608f8009023e014c0094009a75643a2002c00927560012004c005001e004408680050102047c08c8b17001900160288019001e001400d80210056010c344814d00ee0024861402b80a23d2c37a890700390086007805100363d2c0d180190dea00740028013005a030c0a3401b80a2006437a801d000a006c009802d028e1d1c1dd80268037014400780190dea00741ce801b001a20740028f6102fa010c344814d00ee0024896401b819e00660078019001e014419b8021023e038c009801b0e7e01a40c883a50086068c27c814d01de3dc2010c00f051a046400dc05100223ce4824803720950066028911f00a23d8401b804e80131bd4002805700420062002c0050012011c040801b0012014c0028047223e00ac0b2801280570014004804700a600ac7b08071225100ae004801b00a6001402380bd223d006e02e8009801200f40158009802200248a393ab014d0026007806f001200440098f6503460f2491b818e8013004401d4005800a00bc37a8051009e002430b93ab003900260178339000a004400d8008805f06ec01780050022459c7bb917b16f645e2017c051000a00440179145228e44c433081bb1eca01140d1862c805f001400880330a164eac04d802f014e06ec1458f508067004400280390066016a01cc0110986046429f8203045a02e409881330f2a00e2017c013275601ea002c053000a0134003805f002600bc893808b0091017e026805f000e00bc1ce802d033e449c330815880bf0174003801d0dea001488f404d80a60014026405d801e00dc029800501023d82026c081225100de0d183cf00ba0134588833f0c5e11942338751034200dc07c87d30f5e017a02ec3cf034600dc588804d17720f3c02e833f0a9221ac3d7827700bf097c6d3405d83460f3c0d0862d217a1c7438f8289079e0cfc1b7842303ca1e742a8813b1b4e01d403987b70f5e18dc99f883b023a0d742c2404d879e0d0c026805d095210ec1e781a3032218bc19f828106de48942a7405d879e068c588930f0c5e0cfc34781a11b4e18b41ae83530c6a1b3a026c053000e12a401683c509fe2c5c8964033809a4794019809a80b742dc87a93df21e5012e00990b50e520162024c00f1ec10016017800700a600141ce8014800b001c029801300b6185c00e80490e520fac106819d1fc22b14002800c8093016c02980070096014c0038617003a004c024805c80b7014c0038060808f001c017805300be016c00780471ed9016e2f5800f002a0fb439483a71b5e36ac27c8063041a083c02d8f2680c7054c0a881ff0402066c0cb82570da9017e003802f00a6017c030c6f50232047c00e881d0019017e0299139001e3d8c08f8071002500b6009850b0085006e008843b005a006c86c405b875e0072002c337000a11fc1d780e527d501660078f4a80ab0204859404f8022007a025c00f1ec5012600780be808b0f3c7b240438092011201ac035225e010c341801d041e054c00781a71ee5010e01a8049227e047c00980c10085012601a86f5003a046482c90c5103a44ba01ac04522ba047c0098035229a033c4999058806b047c01a915c808b44fc0218045008f047c3948012808b047c020914c8087003c7b940358026048410990588067048c0404031801642da016c09d002242da014c3e5006a063c03681b500cd00862238028803f0204890401d803a007c860819d158a44aa00fd055003e000c7b7401f8046007c0da943900da43040ce819104fa00cc07a85a8803f0504860401d801e3dba00ac11f0027004c00a91328027004c85c4015a172448c06788730061004e009914f008245040078f67033a2c3c7f280c5161611541ba4013801e3d9c009808907d5004e19b8013075e11fc062800527d6029416392988007000c06d40138026454c0a9820f2245004e0d38f67001f0164001c015001e00b400e83370016000c03c923900ca199400f802d001e48e40e2800300f2019419b800b0bae195401080a10152078400981888043175c016800f0caa01e40018065002a0cdc00585db0dd61b9405580cb1a260ac40f0401f866a003419b83310666175c3c0822718f62fc44e884a1051a14fc89191250c7a44ba00ac02d001e48e40e681c5000601e4032801d066e002c19885db0bae0cd433280d701ba04cc06480c70476118c00a8655008e0454217804b01aa0a8c3fb804f14261ce45f84015805a003c91c81cd038a0374063823b08c60324001807900ca035c05481330cca007419b800b0bae127400f8403002a0a8c0878d0f1a3201aa00ac1cd038a08ec3ab8463066e0cc42ed85d1066a16ec21685390922512419781450d81004e00a860b0025003e021804501ba03240628021001e00b400e83370016000c2eb8079081a0ff40318131016e0a8c02780490f26007c20193ff1a321f8414d401f866e0cc4199804b01b21fdc0c6801e8093011406e80c9005a0ff420682a3009e0ccc19b84cb001e01e405b80c5004218c400e800b0662175c32b8047009603643fb805b12fe283c44e8a1d1362) (ReplayFast.packedGroup 3 0x4056800880030d5c00a8009000200148928005073a003c7b48729010a44d2000c39d001200040018933001a003c06781271ec62c3c4758f2709f24bc46aa922e800700240018933208d000e00080031ec100060048001033a0e741e48873074600a400640018e52447c00089330046411a004c0050016003c00c801b0022067400b9131003a00241e29121051a0e8c014904a803b003c00c801b1a4a004200bc0050036002c0088017006a450c004850f001e494c00c4017800a006c0058021003a001400d80110016003c00c8017003d0086002871900360044005800f0032067434680211fc64c7c1dd912110e6))) (q (ReplayFast.packedGroup 2 0x140038053023e004c04e8331001224cc0474007800a002c02a80050016001c0069031051a06440d18058801b0014003800b216a04a4009804b288a0022003c007001a02cc001400d8382000a003c00d000e047c86d400d800600340204007873a001a006c0250765001e0208003800e0022000c11f0026) (q (ReplayFast.packedGroup 1 0x240a5808d040500260018001000a025c0ae81fb0325001e00093a900050016040800180a60004001c00503a2000a002c00500a6047c009809d0106) (ReplayFast.packedGroup 0 0x600140008007012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42358 : (runProg 6 (evenMask 217) (s42358,get4 s42358 0) p42358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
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
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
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
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h71 h73 h75 h82 h85 h89 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u175 := (R Z3752 u196 196)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s42358 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z3616,Z7249,(R u65 Z29 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z4630,Z7829,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u71 Z2016 71),Z5414,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2668,Z6317,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u68 Z386 68) 71),Z3976,Z7455,(R u71 (R u68 Z386 68) 71)⟩,⟨(R u21 Z1474 21),Z4811,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2176,Z5557,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z6422,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z703,Z4186,(R Z7545 u82 82),Z703⟩,⟨(R u32 Z1630 32),Z5127,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2304,Z5742,Z2304,Z2304⟩,⟨Z3078,Z6646,Z3078,Z3078⟩⟩,⟨⟨Z1024,Z4398,(R Z7704 u89 89),Z1024⟩,⟨Z1847,Z5256,Z1847,Z1847⟩,⟨(R u48 Z2410 48),Z5866,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3248,(R Z6990 u89 89),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3708,Z7276,(R u65 Z227 65)⟩,⟨(R (R Z1354 u82 82) u89 89),Z4678,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u48 Z2048 48),Z5441,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u54 Z2748 54),Z6348,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4030,Z7475,(R (R Z507 u66 66) u73 73)⟩,⟨(R Z1516 u85 85),Z4922,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2201,Z5605,Z2201,Z2201⟩,⟨Z2978,(R Z6503 u89 89),Z2978,Z2978⟩⟩,⟨⟨(R Z747 u11 11),Z4226,(R Z7579 u89 89),(R Z747 u11 11)⟩,⟨(R u96 Z1651 96),Z5163,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2329,Z5770,Z2329,Z2329⟩,⟨Z3121,Z6712,Z3121,Z3121⟩⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z4454,(R Z7728 u89 89),(R u54 (R u21 Z1104 21) 54)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z5288,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2460 48),Z6042,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7009,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z289,Z3762,(R Z7408 u82 82),Z289⟩,⟨(R Z1385 u11 11),Z4732,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5472,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z6368 u82 82),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4078,(R Z7498 u82 82),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1548 96),Z5060,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2230 75),Z5668,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2997,Z6548,Z2997,Z2997⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4274,Z7597,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),Z5197,(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2347,Z5807,Z2347,Z2347⟩,⟨Z3156,Z6938,Z3156,Z3156⟩⟩,⟨⟨(R Z1173 u7 7),Z4510,Z7752,(R Z1173 u7 7)⟩,⟨Z1929,Z5321,Z1929,Z1929⟩,⟨(R u112 Z2481 112),Z6092,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3432,Z7195,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u71 Z346 71),Z3864,(R Z7437 u89 89),(R u71 Z346 71)⟩,⟨(R u32 Z1426 32),Z4773,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2145,Z5499,Z2145,Z2145⟩,⟨(R u54 Z2841 54),(R Z6392 u82 82),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z647,Z4130,(R Z7527 u82 82),Z647⟩,⟨(R u32 Z1579 32),Z5083,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2261 48),Z5717,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3044,Z6598,Z3044,Z3044⟩⟩,⟨⟨Z967,Z4338,Z7627,Z967⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5226,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2385 112),Z5836,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3207,(R Z6960 u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u32 Z1218 32),Z4566,Z7792,(R u32 Z1218 32)⟩,⟨(R Z1974 u118 118),Z5381,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R u113 Z2521 113) u115 115),Z6209,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,⟨Z3467,Z7217,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u3 Z113 3) u4 4) u7 7) u11 11),Z3620,Z7258,(R (R (R (R u3 Z113 3) u4 4) u7 7) u11 11)⟩,⟨Z1313,Z4642,Z1313,Z1313⟩,⟨(R u71 Z2021 71),Z5420,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2672,Z6322,Z2672,Z2672⟩⟩,⟨⟨Z459,Z3986,Z7460,Z459⟩,⟨(R u21 Z1481 21),Z4851,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2180,Z5571,Z2180,Z2180⟩,⟨(R u113 Z2936 113),Z6434,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z707,Z4198,(R Z7550 u82 82),Z707⟩,⟨(R u32 Z1637 32),Z5141,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2308,Z5746,Z2308,Z2308⟩,⟨Z3087,Z6664,Z3087,Z3087⟩⟩,⟨⟨(R Z1037 u82 82),Z4410,(R Z7709 u89 89),(R Z1037 u82 82)⟩,⟨(R u68 Z1853 68),Z5261,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u112 Z2429 112),Z5871,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3254,Z6994,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z247,Z3719,Z7287,Z247⟩,⟨(R (R Z1358 u82 82) u89 89),Z4694,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨(R u112 Z2064 112),Z5448,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z6352 u82 82),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u75 Z544 75),Z4046,Z7484,(R u75 Z544 75)⟩,⟨(R u32 Z1520 32),Z4932,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2211 u11 11),Z5624,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2984,(R Z6509 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z763 75),Z4236,(R Z7584 u89 89),(R u75 Z763 75)⟩,⟨(R u96 Z1655 96),Z5173,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,Z5779,Z2333,Z2333⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z6906 u89 89),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4470,(R Z7732 u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1899,Z5298,Z1899,Z1899⟩,⟨(R u48 Z2467 48),(R Z6048 u82 82),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7015,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3827,Z7413,(R Z296 u66 66)⟩,⟨(R u75 Z1403 75),Z4737,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2115,Z5478,Z2115,Z2115⟩,⟨Z2821,(R Z6374 u82 82),Z2821,Z2821⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4090,(R (R Z7513 u82 82) u89 89),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1558 96),Z5064,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u75 Z2235 75),Z5684,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3006,Z6564,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4290,Z7602,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1752,Z5212,Z1752,Z1752⟩,⟨(R u48 Z2351 48),Z5813,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3165,Z6945,Z3165,Z3165⟩⟩,⟨⟨Z1192,Z4522,Z7763,Z1192⟩,⟨(R u54 Z1934 54),Z5339,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u112 Z2485 112),(R Z6177 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3437,Z7201,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),Z3876,(R Z7442 u89 89),(R u71 (R Z351 u67 67) 71)⟩,⟨(R u96 Z1440 96),Z4778,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2158,Z5504,Z2158,Z2158⟩,⟨(R u54 Z2853 54),(R Z6400 u82 82),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z660,Z4146,(R Z7531 u82 82),Z660⟩,⟨(R u96 Z1599 96),Z5095,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2275 112),Z5722,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3050 u115 115),Z6603,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4354,(R Z7689 u89 89),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5231,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2389 112),Z5848,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3222,Z6964,Z3222,Z3222⟩⟩,⟨⟨(R u96 Z1232 96),Z4582,Z7799,(R u96 Z1232 96)⟩,⟨Z1980,Z5388,Z1980,Z1980⟩,⟨(R (R Z2574 u82 82) u118 118),Z6226,(R (R Z2574 u82 82) u118 118),(R (R Z2574 u82 82) u118 118)⟩,⟨Z3540,Z7223,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z3658,Z7263,(R u68 Z187 68)⟩,⟨Z1317,Z4654,Z1317,Z1317⟩,⟨Z2030,Z5429,Z2030,Z2030⟩,⟨(R Z2676 u115 115),Z6328,(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z478,Z4002,Z7465,Z478⟩,⟨Z1485,Z4875,Z1485,Z1485⟩,⟨Z2184,Z5582,Z2184,Z2184⟩,⟨Z2959,Z6448,Z2959,Z2959⟩⟩,⟨⟨Z718,Z4210,(R Z7555 u82 82),Z718⟩,⟨(R u96 Z1643 96),Z5145,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2313,Z5751,Z2313,Z2313⟩,⟨Z3100,Z6672,Z3100,Z3100⟩⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),Z4426,(R Z7714 u89 89),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨Z1858,Z5265,Z1858,Z1858⟩,⟨(R u112 Z2433 112),Z5914,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3259,Z6999,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z267,Z3733,(R Z7398 u82 82),Z267⟩,⟨Z1364,Z4706,Z1364,Z1364⟩,⟨(R u112 Z2071 112),Z5457,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2787,(R (R Z6360 u82 82) u89 89),Z2787,Z2787⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4056,Z7488,(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1530 32),Z5007,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2217,Z5643,Z2217,Z2217⟩,⟨Z2989,(R Z6528 u89 89),Z2989,Z2989⟩⟩,⟨⟨(R u75 (R u71 Z767 71) 75),Z4246,Z7588,(R u75 (R u71 Z767 71) 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5183,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2339,Z5788,Z2339,Z2339⟩,⟨Z3141,Z6913,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z4488,Z7737,(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z1907,Z5306,Z1907,Z1907⟩,⟨(R u112 Z2473 112),(R Z6058 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3337,Z7032,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 Z329 71),Z3831,Z7417,(R u71 Z329 71)⟩,⟨(R Z1408 u89 89),Z4753,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2134 u73 73),Z5482,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2828,(R Z6379 u82 82),Z2828,Z2828⟩⟩,⟨⟨(R u68 Z611 68),Z4104,(R (R Z7518 u82 82) u89 89),(R u68 Z611 68)⟩,⟨Z1570,Z5068,Z1570,Z1570⟩,⟨(R u48 Z2247 48),Z5705,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z6572,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z4306,Z7608,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1761 u66 66),Z5216,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2361 48),Z5819,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u54 Z3176 54),(R Z6950 u82 82),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z1201,Z4536,Z7769,Z1201⟩,⟨Z1954,Z5360,Z1954,Z1954⟩,⟨(R u113 Z2509 113),(R Z6190 u89 89),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R Z7206 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u7 7),Z3880,Z7446,(R (R Z375 u4 4) u7 7)⟩,⟨(R u96 Z1450 96),Z4782,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2165,Z5520,Z2165,Z2165⟩,⟨Z2876,Z6410,Z2876,Z2876⟩⟩,⟨⟨(R Z669 u73 73),Z4158,(R Z7536 u82 82),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z5103,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2285 112),Z5727,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3056,Z6616,Z3056,Z3056⟩⟩,⟨⟨Z1002,Z4370,(R Z7695 u89 89),Z1002⟩,⟨Z1821,Z5240,Z1821,Z1821⟩,⟨(R u48 Z2402 48),Z5853,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3226,Z6969,Z3226,Z3226⟩⟩,⟨⟨(R u96 Z1241 96),Z4598,Z7806,(R u96 Z1241 96)⟩,⟨(R Z1999 u7 7),Z5394,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨Z2647,(R Z6296 u82 82),Z2647,Z2647⟩,⟨Z3572,(R Z7240 u89 89),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3683,Z7270,(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1330,Z4666,Z1330,Z1330⟩,⟨(R u48 Z2039 48),Z5435,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2718 113),Z6340,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z498,Z4018,Z7470,Z498⟩,⟨Z1508,Z4904,Z1508,Z1508⟩,⟨Z2188,Z5597,Z2188,Z2188⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z6499 u89 89),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z723,Z4218,(R Z7564 u82 82),Z723⟩,⟨(R u96 Z1647 96),Z5157,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2319,Z5759,Z2319,Z2319⟩,⟨Z3105,Z6700,Z3105,Z3105⟩⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z4442,(R Z7720 u89 89),(R u54 (R u21 Z1099 21) 54)⟩,⟨(R u68 Z1864 68),Z5280,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u112 Z2437 112),Z5938,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3264,Z7003,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z282,Z3758,(R Z7403 u82 82),Z282⟩,⟨Z1375,Z4720,Z1375,Z1375⟩,⟨Z2079,Z5463,Z2079,Z2079⟩,⟨Z2807,(R Z6364 u82 82),Z2807,Z2807⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4066,(R Z7493 u82 82),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5056,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u75 Z2225 75),Z5652,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2993,Z6534,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4258,Z7593,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨Z2343,Z5800,Z2343,Z2343⟩,⟨Z3152,Z6933,Z3152,Z3152⟩⟩,⟨⟨(R u21 Z1152 21),Z4496,Z7742,(R u21 Z1152 21)⟩,⟨Z1923,Z5312,Z1923,Z1923⟩,⟨(R u112 Z2477 112),Z6068,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3394,(R Z7191 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3860,Z7422,(R u71 Z336 71)⟩,⟨(R u32 Z1419 32),Z4767,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2139,Z5487,Z2139,Z2139⟩,⟨(R Z2836 u115 115),(R Z6388 u82 82),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z628,Z4118,(R Z7522 u82 82),Z628⟩,⟨(R u32 Z1575 32),Z5072,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2254 48),Z5712,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3031,Z6586,Z3031,Z3031⟩⟩,⟨⟨(R u3 Z942 3),Z4322,Z7614,(R u3 Z942 3)⟩,⟨Z1770,Z5220,Z1770,Z1770⟩,⟨(R u112 Z2375 112),Z5828,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3194,(R Z6955 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u32 Z1210 32),Z4550,Z7781,(R u32 Z1210 32)⟩,⟨Z1963,Z5371,Z1963,Z1963⟩,⟨(R u113 Z2517 113),Z6200,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7212 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u71 (R u68 Z380 68) 71),Z3884,Z7451,(R u71 (R u68 Z380 68) 71)⟩,⟨(R u96 Z1457 96),Z4802,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2169,Z5537,Z2169,Z2169⟩,⟨(R Z2890 u118 118),Z6416,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z694,Z4172,(R Z7540 u82 82),Z694⟩,⟨(R u96 Z1607 96),Z5116,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2295,Z5734,Z2295,Z2295⟩,⟨Z3073,Z6632,Z3073,Z3073⟩⟩,⟨⟨(R Z1015 u4 4),Z4386,(R Z7699 u89 89),(R Z1015 u4 4)⟩,⟨(R Z1843 u4 4),Z5245,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u48 Z2406 48),Z5858,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3233,(R Z6984 u89 89),Z3233,Z3233⟩⟩,⟨⟨(R u96 Z1247 96),Z4614,Z7816,(R u96 Z1247 96)⟩,⟨Z2009,Z5408,Z2009,Z2009⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z6310,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z3591,(R Z7245 u89 89),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3617,Z7254,(R u65 Z30 65)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z4634,Z7832,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u71 Z2018 71),Z5415,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2669,Z6318,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z389 71),Z3978,Z7457,(R u71 Z389 71)⟩,⟨Z1476,Z4812,Z1476,Z1476⟩,⟨Z2177,Z5558,Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z6424,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z704,Z4190,(R Z7546 u82 82),Z704⟩,⟨(R u32 Z1631 32),Z5138,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2305,Z5743,Z2305,Z2305⟩,⟨Z3080,Z6648,Z3080,Z3080⟩⟩,⟨⟨(R u68 Z1025 68),Z4402,(R Z7705 u89 89),(R u68 Z1025 68)⟩,⟨(R u68 Z1848 68),Z5258,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u48 Z2411 48),Z5867,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3249,(R Z6991 u89 89),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3710,Z7277,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4682,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2050 48),Z5442,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u54 Z2749 54),(R Z6349 u82 82),(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z508 u73 73),Z4034,Z7476,(R Z508 u73 73)⟩,⟨(R (R Z1517 u85 85) u89 89),Z4923,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2203,Z5607,Z2203,Z2203⟩,⟨Z2979,(R Z6504 u89 89),Z2979,Z2979⟩⟩,⟨⟨(R Z748 u7 7),Z4228,(R Z7580 u89 89),(R Z748 u7 7)⟩,⟨(R u96 Z1652 96),Z5164,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,Z5772,Z2330,Z2330⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z6902,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z4458,(R Z7729 u89 89),(R u54 (R u21 Z1105 21) 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5289,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2461 48),Z6044,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7012,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z293,Z3763,(R Z7409 u82 82),Z293⟩,⟨(R u75 Z1394 75),Z4733,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5473,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2815,(R Z6370 u82 82),Z2815,Z2815⟩⟩,⟨⟨(R Z591 u4 4),Z4080,(R Z7499 u82 82),(R Z591 u4 4)⟩,⟨(R u96 Z1549 96),Z5061,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2231 75),Z5669,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2998,Z6556,Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4278,Z7598,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z5203,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2348,Z5809,Z2348,Z2348⟩,⟨Z3157,Z6939,Z3157,Z3157⟩⟩,⟨⟨(R u71 Z1180 71),Z4512,Z7753,(R u71 Z1180 71)⟩,⟨(R u54 Z1930 54),Z5322,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u112 Z2482 112),Z6096,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3433,Z7196,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R Z347 u67 67) 71),Z3873,(R Z7438 u89 89),(R u71 (R Z347 u67 67) 71)⟩,⟨(R u32 Z1430 32),Z4775,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2146,Z5501,Z2146,Z2146⟩,⟨(R u54 Z2843 54),(R Z6394 u82 82),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z648,Z4134,(R Z7528 u82 82),Z648⟩,⟨(R u32 Z1580 32),Z5089,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2269 112),Z5718,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3046 u115 115),Z6600,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z984 u115 115),Z4342,Z7628,(R Z984 u115 115)⟩,⟨Z1796,Z5227,Z1796,Z1796⟩,⟨(R u112 Z2386 112),Z5837,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R Z3208 u118 118),Z6961,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u32 Z1219 32),Z4570,Z7794,(R u32 Z1219 32)⟩,⟨(R Z1976 u118 118),Z5382,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2550 113),Z6212,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3510,Z7218,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z3652,Z7259,(R u68 Z184 68)⟩,⟨Z1314,Z4646,Z1314,Z1314⟩,⟨(R u71 Z2022 71),Z5422,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2673,Z6323,Z2673,Z2673⟩⟩,⟨⟨Z471,Z3990,Z7461,Z471⟩,⟨Z1482,Z4854,Z1482,Z1482⟩,⟨Z2181,Z5574,Z2181,Z2181⟩,⟨(R Z2942 u89 89),Z6438,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z715,Z4200,(R Z7551 u82 82),Z715⟩,⟨(R u32 Z1638 32),Z5142,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2310,Z5747,Z2310,Z2310⟩,⟨Z3088,Z6665,Z3088,Z3088⟩⟩,⟨⟨(R u21 Z1044 21),Z4414,(R Z7710 u89 89),(R u21 Z1044 21)⟩,⟨(R u68 Z1854 68),Z5262,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u112 Z2430 112),Z5872,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3255,Z6995,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z261,Z3721,Z7288,Z261⟩,⟨(R Z1359 u82 82),Z4698,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨(R u112 Z2065 112),Z5453,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R Z6357 u82 82) u89 89),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u75 Z545 75),Z4050,Z7485,(R u75 Z545 75)⟩,⟨(R u32 Z1521 32),Z4933,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2212 u11 11),Z5627,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2985,(R Z6512 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u71 Z764 71),Z4238,(R Z7585 u89 89),(R u71 Z764 71)⟩,⟨(R u96 Z1656 96),Z5176,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2335,Z5784,Z2335,Z2335⟩,⟨Z3133,Z6907,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z4478,Z7733,(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z1900,Z5303,Z1900,Z1900⟩,⟨(R u48 Z2469 48),Z6049,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3331,Z7018,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3828,Z7414,(R Z298 u66 66)⟩,⟨Z1404,Z4740,Z1404,Z1404⟩,⟨Z2121,Z5479,Z2121,Z2121⟩,⟨Z2822,(R Z6375 u82 82),Z2822,Z2822⟩⟩,⟨⟨(R u75 Z601 75),Z4094,(R (R Z7514 u82 82) u89 89),(R u75 Z601 75)⟩,⟨(R u96 Z1559 96),Z5065,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2236,Z5702,Z2236,Z2236⟩,⟨Z3009,Z6568,Z3009,Z3009⟩⟩,⟨⟨Z894,Z4294,Z7603,Z894⟩,⟨Z1755,Z5213,Z1755,Z1755⟩,⟨(R u48 Z2352 48),Z5814,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u54 Z3166 54),(R Z6946 u82 82),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R u71 Z1193 71),Z4526,Z7765,(R u71 Z1193 71)⟩,⟨(R u54 Z1936 54),Z5351,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u112 Z2487 112),(R Z6178 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3439,(R Z7202 u82 82),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R Z352 u67 67) 71),Z3877,(R Z7443 u89 89),(R u71 (R Z352 u67 67) 71)⟩,⟨(R u96 Z1444 96),Z4779,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2159,Z5505,Z2159,Z2159⟩,⟨Z2865,(R Z6405 u89 89),Z2865,Z2865⟩⟩,⟨⟨(R Z665 u73 73),Z4148,(R Z7532 u82 82),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z5097,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2279 112),Z5723,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3051 u115 115),Z6604,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z989,Z4358,(R Z7690 u89 89),Z989⟩,⟨(R (R Z1817 u67 67) u115 115),Z5236,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2390 112),Z5849,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3223,Z6965,Z3223,Z3223⟩⟩,⟨⟨(R u96 Z1235 96),Z4586,Z7800,(R u96 Z1235 96)⟩,⟨Z1988,Z5389,Z1988,Z1988⟩,⟨Z2628,(R Z6293 u82 82),Z2628,Z2628⟩,⟨Z3543,Z7224,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z3660,Z7264,(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1321,Z4656,Z1321,Z1321⟩,⟨(R u48 Z2032 48),Z5430,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2677 u115 115),Z6334,(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z4006,Z7466,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u21 Z1486 21),Z4878,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2185,Z5583,Z2185,Z2185⟩,⟨Z2962,(R Z6494 u89 89),Z2962,Z2962⟩⟩,⟨⟨Z719,Z4212,(R Z7561 u82 82),Z719⟩,⟨(R u96 Z1644 96),Z5146,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2314,Z5752,Z2314,Z2314⟩,⟨Z3101,Z6692,Z3101,Z3101⟩⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),Z4430,(R Z7715 u89 89),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1859 68),Z5266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u112 Z2434 112),Z5922,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3260,Z7000,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3735,(R (R Z7400 u82 82) u89 89),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1369,Z4710,Z1369,Z1369⟩,⟨(R u112 Z2073 112),Z5458,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2795,(R Z6361 u82 82),Z2795,Z2795⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4058,(R (R Z7490 u82 82) u89 89),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5047,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2218,Z5646,Z2218,Z2218⟩,⟨Z2990,(R Z6530 u89 89),Z2990,Z2990⟩⟩,⟨⟨(R u75 (R u71 Z768 71) 75),Z4248,Z7589,(R u75 (R u71 Z768 71) 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5184,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2340,Z5792,Z2340,Z2340⟩,⟨Z3145,Z6914,Z3145,Z3145⟩⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z4490,Z7738,(R (R Z1147 u82 82) u118 118)⟩,⟨Z1919,Z5307,Z1919,Z1919⟩,⟨(R u112 Z2474 112),Z6061,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3339,Z7034,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3832,Z7419,(R u71 Z330 71)⟩,⟨Z1413,Z4755,Z1413,Z1413⟩,⟨(R Z2135 u73 73),Z5483,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2833,(R Z6380 u82 82),Z2833,Z2833⟩⟩,⟨⟨Z618,Z4106,(R (R Z7519 u82 82) u89 89),Z618⟩,⟨Z1572,Z5069,Z1572,Z1572⟩,⟨(R u48 Z2248 48),Z5706,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z6574,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z4310,Z7609,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1762 u66 66),Z5217,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2362 48),Z5822,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,(R Z6951 u82 82),Z3181,Z3181⟩⟩,⟨⟨(R u32 Z1203 32),Z4538,Z7773,(R u32 Z1203 32)⟩,⟨Z1955,Z5364,Z1955,Z1955⟩,⟨(R u113 Z2510 113),Z6197,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3455,(R Z7207 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z377 u7 7),Z3881,Z7447,(R Z377 u7 7)⟩,⟨(R u96 Z1451 96),Z4783,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2166,Z5526,Z2166,Z2166⟩,⟨Z2885,Z6412,Z2885,Z2885⟩⟩,⟨⟨(R Z670 u73 73),Z4162,(R Z7537 u82 82),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z5104,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2286 112),Z5728,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3060,Z6620,Z3060,Z3060⟩⟩,⟨⟨Z1004,Z4374,(R Z7696 u89 89),Z1004⟩,⟨Z1824,Z5242,Z1824,Z1824⟩,⟨(R u48 Z2403 48),Z5855,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3228,Z6970,Z3228,Z3228⟩⟩,⟨⟨(R u96 Z1242 96),Z4602,Z7813,(R u96 Z1242 96)⟩,⟨(R Z2001 u7 7),Z5396,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2648,Z6298,Z2648,Z2648⟩,⟨Z3575,(R Z7241 u89 89),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3684,Z7271,(R u68 (R Z192 u67 67) 68)⟩,⟨Z1333,Z4670,Z1333,Z1333⟩,⟨(R u48 Z2041 48),Z5438,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2719 113),Z6342,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z501,Z4022,Z7471,Z501⟩,⟨(R (R Z1513 u85 85) u89 89),Z4906,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2189,Z5599,Z2189,Z2189⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z6500 u89 89),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z724,Z4220,(R Z7565 u82 82),Z724⟩,⟨(R u96 Z1648 96),Z5158,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,Z5764,Z2326,Z2326⟩,⟨Z3108,Z6704,Z3108,Z3108⟩⟩,⟨⟨(R u21 Z1100 21),Z4444,(R Z7721 u89 89),(R u21 Z1100 21)⟩,⟨Z1865,Z5281,Z1865,Z1865⟩,⟨(R u48 Z2456 48),Z5946,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7005,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z283,Z3759,(R Z7404 u82 82),Z283⟩,⟨Z1378,Z4722,Z1378,Z1378⟩,⟨Z2083,Z5464,Z2083,Z2083⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6365 u82 82),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z565,Z4068,(R Z7494 u82 82),Z565⟩,⟨(R u32 Z1535 32),Z5057,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2226,Z5658,Z2226,Z2226⟩,⟨Z2994,Z6538,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4262,Z7594,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1723,Z5191,Z1723,Z1723⟩,⟨Z2344,Z5801,Z2344,Z2344⟩,⟨Z3153,(R Z6935 u89 89),Z3153,Z3153⟩⟩,⟨⟨(R u21 Z1159 21),Z4498,Z7745,(R u21 Z1159 21)⟩,⟨Z1924,Z5316,Z1924,Z1924⟩,⟨(R u112 Z2478 112),Z6072,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3395,Z7192,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u71 Z340 71),Z3861,(R Z7434 u89 89),(R u71 Z340 71)⟩,⟨(R u32 Z1420 32),Z4769,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2140,Z5493,Z2140,Z2140⟩,⟨(R Z2838 u115 115),(R Z6389 u82 82),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z634,Z4122,(R Z7523 u82 82),Z634⟩,⟨(R u32 Z1576 32),Z5073,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2255 48),Z5713,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3032,Z6588,Z3032,Z3032⟩⟩,⟨⟨(R u3 Z944 3),Z4326,Z7615,(R u3 Z944 3)⟩,⟨(R u3 Z1772 3),Z5221,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2376 112),Z5832,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3203,(R Z6956 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u32 Z1212 32),Z4554,Z7783,(R u32 Z1212 32)⟩,⟨Z1968,Z5372,Z1968,Z1968⟩,⟨(R u113 Z2518 113),Z6202,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,(R Z7213 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u71 Z382 71),Z3885,Z7452,(R u71 Z382 71)⟩,⟨(R u96 Z1458 96),Z4804,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2170,Z5540,Z2170,Z2170⟩,⟨Z2891,Z6418,Z2891,Z2891⟩⟩,⟨⟨Z695,Z4174,(R Z7542 u82 82),Z695⟩,⟨(R u96 Z1608 96),Z5118,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2300,Z5738,Z2300,Z2300⟩,⟨Z3074,Z6640,Z3074,Z3074⟩⟩,⟨⟨(R u68 Z1021 68),Z4390,(R Z7701 u89 89),(R u68 Z1021 68)⟩,⟨(R Z1844 u4 4),Z5247,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u48 Z2407 48),Z5862,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3234,(R Z6985 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z1255,Z4618,Z7817,Z1255⟩,⟨(R u71 Z2010 71),Z5410,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6312,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z3596,(R Z7246 u89 89),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z3618,Z7256,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1307,Z4636,Z7837,Z1307⟩,⟨(R u71 Z2019 71),Z5416,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2670,Z6320,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z391 68),Z3982,Z7458,(R u68 Z391 68)⟩,⟨(R u21 Z1477 21),Z4833,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2178,Z5563,Z2178,Z2178⟩,⟨(R u113 Z2930 113),Z6428,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z705,Z4194,(R Z7548 u82 82),Z705⟩,⟨(R u32 Z1634 32),Z5139,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2306,Z5744,Z2306,Z2306⟩,⟨Z3081,Z6652,Z3081,Z3081⟩⟩,⟨⟨(R u68 Z1034 68),Z4404,(R Z7706 u89 89),(R u68 Z1034 68)⟩,⟨(R u68 Z1851 68),Z5259,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2427 u175 175),Z5868,(R Z2427 u175 175),(R Z2427 u175 175)⟩,⟨Z3251,Z6992,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3716,Z7279,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1356 u89 89),Z4686,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u112 Z2058 112),Z5443,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z2750 54),(R Z6350 u82 82),(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4038,Z7477,(R (R Z509 u66 66) u73 73)⟩,⟨(R (R Z1518 u85 85) u89 89),Z4926,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2206,Z5617,Z2206,Z2206⟩,⟨Z2982,(R Z6506 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z4230,(R Z7581 u89 89),(R (R Z749 u7 7) u11 11)⟩,⟨(R u96 Z1653 96),Z5167,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,Z5775,Z2331,Z2331⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z6903 u82 82),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u54 Z1113 54),Z4462,(R Z7730 u89 89),(R u54 Z1113 54)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5290,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2464 48),(R Z6045 u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7013,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3764,(R Z7410 u82 82),(R Z294 u66 66)⟩,⟨Z1395,Z4734,Z1395,Z1395⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5476,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2816,(R Z6372 u82 82),Z2816,Z2816⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4082,(R Z7500 u82 82),(R u75 (R u68 Z593 68) 75)⟩,⟨(R u96 Z1556 96),Z5062,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2233 75),Z5679,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2999,Z6560,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4282,Z7599,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1749,Z5209,Z1749,Z1749⟩,⟨(R u48 Z2349 48),Z5811,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3158,Z6940,Z3158,Z3158⟩⟩,⟨⟨(R u71 Z1184 71),Z4514,Z7755,(R u71 Z1184 71)⟩,⟨Z1931,Z5325,Z1931,Z1931⟩,⟨(R u112 Z2483 112),Z6100,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3434,Z7199,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R Z348 u67 67) 71),Z3874,(R Z7440 u89 89),(R u71 (R Z348 u67 67) 71)⟩,⟨(R u32 Z1431 32),Z4776,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2153,Z5502,Z2153,Z2153⟩,⟨(R u54 Z2844 54),(R Z6396 u82 82),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z653,Z4138,(R Z7529 u82 82),Z653⟩,⟨(R u32 Z1581 32),Z5091,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2273 112),Z5720,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3047 u115 115),Z6601,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4346,Z7629,(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1812 u115 115),Z5228,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2387 112),Z5846,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3210 u118 118),Z6962,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u32 Z1221 32),Z4574,Z7796,(R u32 Z1221 32)⟩,⟨Z1977,Z5385,Z1977,Z1977⟩,⟨(R u113 Z2551 113),Z6218,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3515,Z7219,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z3654,Z7261,(R u68 Z185 68)⟩,⟨Z1315,Z4650,Z1315,Z1315⟩,⟨(R u71 Z2023 71),Z5423,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2674,Z6324,Z2674,Z2674⟩⟩,⟨⟨Z472,Z3994,Z7462,Z472⟩,⟨(R u21 Z1483 21),Z4858,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2182,Z5576,Z2182,Z2182⟩,⟨Z2946,Z6444,Z2946,Z2946⟩⟩,⟨⟨Z716,Z4202,(R Z7553 u82 82),Z716⟩,⟨(R u32 Z1639 32),Z5143,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2311,Z5748,Z2311,Z2311⟩,⟨Z3094,Z6668,Z3094,Z3094⟩⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z4418,(R Z7711 u89 89),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z1856,Z5263,Z1856,Z1856⟩,⟨(R u112 Z2431 112),Z5887,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3256,Z6997,Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z262,Z3722,Z7289,Z262⟩,⟨Z1360,Z4700,Z1360,Z1360⟩,⟨(R u112 Z2067 112),Z5455,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R Z6358 u82 82) u89 89),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u75 Z548 75),Z4052,Z7486,(R u75 Z548 75)⟩,⟨(R u32 Z1522 32),Z4934,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2213 u11 11),Z5631,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z2986,(R Z6520 u89 89),Z2986,Z2986⟩⟩,⟨⟨(R u71 Z765 71),Z4240,(R Z7586 u89 89),(R u71 Z765 71)⟩,⟨(R u96 Z1657 96),Z5178,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2337,Z5785,Z2337,Z2337⟩,⟨Z3134,Z6908,Z3134,Z3134⟩⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z4482,Z7734,(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z1905,Z5304,Z1905,Z1905⟩,⟨(R u48 Z2471 48),Z6050,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3333,Z7021,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3829,Z7415,(R Z299 u66 66)⟩,⟨(R u75 Z1405 75),Z4751,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2131 u73 73),Z5480,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2823,(R Z6376 u82 82),Z2823,Z2823⟩⟩,⟨⟨(R u68 Z605 68),Z4098,(R (R Z7515 u82 82) u89 89),(R u68 Z605 68)⟩,⟨(R u96 Z1560 96),Z5066,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2242,Z5703,Z2242,Z2242⟩,⟨Z3018,Z6569,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z4298,Z7604,(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1759,Z5214,Z1759,Z1759⟩,⟨(R u48 Z2359 48),Z5816,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u54 Z3167 54),(R (R Z6948 u82 82) u89 89),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R u71 Z1194 71),Z4530,Z7767,(R u71 Z1194 71)⟩,⟨(R u54 Z1941 54),Z5353,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2507 113),Z6182,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R (R Z7204 u82 82) u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z353,Z3878,Z7444,Z353⟩,⟨(R u96 Z1445 96),Z4780,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2162,Z5507,Z2162,Z2162⟩,⟨Z2872,(R Z6408 u89 89),Z2872,Z2872⟩⟩,⟨⟨(R Z666 u73 73),Z4150,(R Z7533 u82 82),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z5100,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2280 112),Z5724,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3052,Z6606,Z3052,Z3052⟩⟩,⟨⟨Z991,Z4362,(R Z7693 u89 89),Z991⟩,⟨Z1818,Z5238,Z1818,Z1818⟩,⟨Z2399,Z5850,Z2399,Z2399⟩,⟨Z3224,Z6967,Z3224,Z3224⟩⟩,⟨⟨(R u96 Z1236 96),Z4590,Z7801,(R u96 Z1236 96)⟩,⟨Z1989,Z5392,Z1989,Z1989⟩,⟨Z2645,(R Z6294 u82 82),Z2645,Z2645⟩,⟨Z3564,(R Z7238 u89 89),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z3680,Z7265,(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1327,Z4658,Z1327,Z1327⟩,⟨(R u48 Z2035 48),Z5432,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2678 u115 115),Z6336,(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z4010,Z7467,(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1489,Z4899,Z1489,Z1489⟩,⟨Z2186,Z5584,Z2186,Z2186⟩,⟨Z2965,(R Z6496 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z720,Z4214,(R Z7562 u82 82),Z720⟩,⟨(R u96 Z1645 96),Z5147,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2315,Z5757,Z2315,Z2315⟩,⟨Z3103,Z6696,Z3103,Z3103⟩⟩,⟨⟨Z1095,Z4434,(R Z7717 u89 89),Z1095⟩,⟨(R u68 Z1860 68),Z5267,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u112 Z2435 112),Z5926,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3261,Z7001,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3737,(R Z7401 u82 82),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1371,Z4714,Z1371,Z1371⟩,⟨(R u112 Z2074 112),Z5459,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2796,(R Z6362 u82 82),Z2796,Z2796⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4062,(R Z7491 u82 82),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5052,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2219 75),Z5647,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2991,(R Z6532 u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u71 Z770 71),Z4250,Z7590,(R u71 Z770 71)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5185,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2341,Z5794,Z2341,Z2341⟩,⟨Z3147,Z6916,Z3147,Z3147⟩⟩,⟨⟨Z1148,Z4492,Z7739,Z1148⟩,⟨Z1920,Z5308,Z1920,Z1920⟩,⟨(R u112 Z2475 112),Z6062,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3343,(R Z7188 u82 82),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3858,Z7420,(R u71 Z334 71)⟩,⟨(R u32 Z1414 32),Z4757,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2136,Z5484,Z2136,Z2136⟩,⟨(R Z2834 u115 115),(R Z6385 u82 82),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z621,Z4110,(R (R Z7520 u82 82) u89 89),Z621⟩,⟨(R u32 Z1573 32),Z5070,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2249 48),Z5707,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z6576,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z936,Z4314,Z7611,Z936⟩,⟨(R Z1763 u66 66),Z5218,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2363 48),Z5825,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3190,(R Z6952 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u32 Z1206 32),Z4542,Z7775,(R u32 Z1206 32)⟩,⟨Z1957,Z5365,Z1957,Z1957⟩,⟨(R u113 Z2515 113),Z6198,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,(R Z7208 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u7 7),Z3882,Z7449,(R (R Z378 u4 4) u7 7)⟩,⟨(R u96 Z1452 96),Z4794,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2167,Z5529,Z2167,Z2167⟩,⟨(R Z2887 u118 118),Z6413,(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z671,Z4166,(R Z7538 u82 82),Z671⟩,⟨(R u96 Z1605 96),Z5110,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2287 112),Z5730,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3061,Z6624,Z3061,Z3061⟩⟩,⟨⟨(R Z1010 u4 4),Z4378,(R Z7697 u89 89),(R Z1010 u4 4)⟩,⟨Z1839,Z5243,Z1839,Z1839⟩,⟨(R u48 Z2404 48),Z5856,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3229,(R Z6982 u89 89),Z3229,Z3229⟩⟩,⟨⟨(R u96 Z1244 96),Z4606,Z7814,(R u96 Z1244 96)⟩,⟨(R Z2002 u7 7),Z5404,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z6306 u89 89),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z3578,(R Z7242 u89 89),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3688,Z7274,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1349,Z4672,Z1349,Z1349⟩,⟨(R u48 Z2045 48),Z5439,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2724 113),Z6344,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z504,Z4024,Z7472,Z504⟩,⟨(R (R Z1514 u85 85) u89 89),Z4910,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2192,Z5600,Z2192,Z2192⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z6501 u89 89),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z4222,(R Z7566 u82 82),(R (R Z745 u7 7) u11 11)⟩,⟨(R u96 Z1649 96),Z5160,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,Z5765,Z2327,Z2327⟩,⟨Z3109,Z6708,Z3109,Z3109⟩⟩,⟨⟨(R u21 Z1101 21),Z4446,(R Z7722 u89 89),(R u21 Z1101 21)⟩,⟨Z1871,Z5283,Z1871,Z1871⟩,⟨(R u48 Z2457 48),Z5951,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7006,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z287,Z3760,(R Z7405 u82 82),Z287⟩,⟨Z1382,Z4726,Z1382,Z1382⟩,⟨Z2084,Z5469,Z2084,Z2084⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6366 u82 82),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z587 u4 4) u11 11),Z4070,(R Z7495 u82 82),(R (R Z587 u4 4) u11 11)⟩,⟨(R u96 Z1546 96),Z5058,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u75 Z2228 75),Z5661,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2995,Z6540,Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4266,Z7595,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z5192,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2345,Z5803,Z2345,Z2345⟩,⟨Z3154,Z6936,Z3154,Z3154⟩⟩,⟨⟨(R u21 Z1161 21),Z4502,Z7747,(R u21 Z1161 21)⟩,⟨Z1925,Z5318,Z1925,Z1925⟩,⟨(R u112 Z2479 112),Z6080,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3397,Z7193,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u71 Z341 71),Z3862,(R Z7435 u89 89),(R u71 Z341 71)⟩,⟨(R u32 Z1424 32),Z4770,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2141,Z5496,Z2141,Z2141⟩,⟨(R Z2839 u115 115),(R Z6390 u82 82),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4124,(R Z7524 u82 82),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1577 32),Z5079,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2259 48),Z5715,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3035,Z6592,Z3035,Z3035⟩⟩,⟨⟨(R u3 Z953 3),Z4330,Z7617,(R u3 Z953 3)⟩,⟨(R u3 Z1774 3),Z5224,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2377 112),Z5833,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3205 u118 118),(R Z6957 u82 82),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u32 Z1215 32),Z4556,Z7785,(R u32 Z1215 32)⟩,⟨(R Z1971 u118 118),Z5374,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u113 Z2519 113),Z6206,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R Z7214 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u71 Z383 71),Z3886,Z7453,(R u71 Z383 71)⟩,⟨Z1466,Z4806,Z1466,Z1466⟩,⟨Z2171,Z5541,Z2171,Z2171⟩,⟨(R Z2892 u118 118),Z6420,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z697,Z4178,(R Z7543 u82 82),Z697⟩,⟨(R u32 Z1628 32),Z5119,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2301,Z5739,Z2301,Z2301⟩,⟨Z3075,Z6642,Z3075,Z3075⟩⟩,⟨⟨Z1022,Z4394,(R Z7702 u89 89),Z1022⟩,⟨Z1845,Z5253,Z1845,Z1845⟩,⟨(R u48 Z2408 48),Z5863,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3235,(R Z6988 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z4620,Z7819,(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R u71 Z2013 71),Z5411,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2665,Z6313,Z2665,Z2665⟩,⟨Z3614,(R Z7247 u89 89),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3619,Z7257,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1312,Z4638,Z7851,Z1312⟩,⟨Z2020,Z5417,Z2020,Z2020⟩,⟨Z2671,Z6321,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z398 68),Z3984,Z7459,(R u68 Z398 68)⟩,⟨(R u21 Z1480 21),Z4850,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2179,Z5564,Z2179,Z2179⟩,⟨(R u113 Z2933 113),Z6433,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z706,Z4196,(R Z7549 u82 82),Z706⟩,⟨(R u32 Z1636 32),Z5140,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2307,Z5745,Z2307,Z2307⟩,⟨Z3086,Z6660,Z3086,Z3086⟩⟩,⟨⟨(R u68 Z1035 68),Z4406,(R Z7708 u89 89),(R u68 Z1035 68)⟩,⟨Z1852,Z5260,Z1852,Z1852⟩,⟨(R u112 Z2428 112),Z5869,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3252,Z6993,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3718,Z7280,(R u65 Z238 65)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4690,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨(R u112 Z2061 112),Z5446,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u54 Z2754 54),(R Z6351 u82 82),(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4042,Z7478,(R (R Z510 u66 66) u73 73)⟩,⟨Z1519,Z4929,Z1519,Z1519⟩,⟨Z2210,Z5620,Z2210,Z2210⟩,⟨Z2983,(R Z6508 u89 89),Z2983,Z2983⟩⟩,⟨⟨(R u75 (R u71 Z761 71) 75),Z4234,(R Z7582 u89 89),(R u75 (R u71 Z761 71) 75)⟩,⟨(R u96 Z1654 96),Z5171,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,Z5776,Z2332,Z2332⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6904,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨(R u54 Z1114 54),Z4466,(R Z7731 u89 89),(R u54 Z1114 54)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5293,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2466 48),(R Z6046 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7014,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3826,(R Z7412 u89 89),(R Z295 u66 66)⟩,⟨(R u75 Z1396 75),Z4736,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2110,Z5477,Z2110,Z2110⟩,⟨Z2817,(R Z6373 u82 82),Z2817,Z2817⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4086,(R (R Z7512 u82 82) u89 89),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1557 96),Z5063,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2234 75),Z5681,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3005,Z6562,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4286,Z7601,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1750,Z5211,Z1750,Z1750⟩,⟨(R u48 Z2350 48),Z5812,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u54 Z3163 54),Z6944,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R u71 Z1191 71),Z4518,Z7757,(R u71 Z1191 71)⟩,⟨(R u54 Z1932 54),Z5326,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u112 Z2484 112),Z6174,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3436,Z7200,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u71 (R Z349 u67 67) 71),Z3875,(R Z7441 u89 89),(R u71 (R Z349 u67 67) 71)⟩,⟨(R u32 Z1432 32),Z4777,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,Z5503,Z2156,Z2156⟩,⟨(R u54 Z2852 54),(R Z6398 u82 82),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z654,Z4142,(R Z7530 u82 82),Z654⟩,⟨(R u32 Z1582 32),Z5093,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2274 112),Z5721,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3049 u115 115),Z6602,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4350,(R Z7688 u89 89),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5230,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2388 112),Z5847,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3211,Z6963,Z3211,Z3211⟩⟩,⟨⟨(R u96 Z1229 96),Z4578,Z7797,(R u96 Z1229 96)⟩,⟨Z1978,Z5386,Z1978,Z1978⟩,⟨(R u113 Z2556 113),Z6222,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3536,Z7220,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z3656,Z7262,(R u68 Z186 68)⟩,⟨Z1316,Z4652,Z1316,Z1316⟩,⟨Z2024,Z5427,Z2024,Z2024⟩,⟨(R Z2675 u115 115),Z6326,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z475,Z3998,Z7464,Z475⟩,⟨(R u21 Z1484 21),Z4871,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2183,Z5581,Z2183,Z2183⟩,⟨Z2958,Z6446,Z2958,Z2958⟩⟩,⟨⟨Z717,Z4206,(R Z7554 u82 82),Z717⟩,⟨(R u32 Z1642 32),Z5144,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2312,Z5750,Z2312,Z2312⟩,⟨Z3099,Z6670,Z3099,Z3099⟩⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),Z4422,(R Z7712 u89 89),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R u68 Z1857 68),Z5264,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u112 Z2432 112),Z5895,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3258,Z6998,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z263,Z3724,Z7291,Z263⟩,⟨Z1362,Z4702,Z1362,Z1362⟩,⟨(R u112 Z2070 112),Z5456,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z6359 u82 82) u89 89),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩⟩,⟨⟨(R u75 Z557 75),Z4054,Z7487,(R u75 Z557 75)⟩,⟨(R u32 Z1523 32),Z4935,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2214 u11 11),Z5640,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2988,(R Z6524 u89 89),Z2988,Z2988⟩⟩,⟨⟨Z766,Z4242,(R Z7587 u89 89),Z766⟩,⟨(R u96 Z1658 96),Z5179,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2338,Z5787,Z2338,Z2338⟩,⟨Z3135,Z6909,Z3135,Z3135⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4486,Z7735,(R (R Z1145 u85 85) u118 118)⟩,⟨Z1906,Z5305,Z1906,Z1906⟩,⟨(R u112 Z2472 112),Z6051,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3335,Z7025,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3830,Z7416,(R u71 Z328 71)⟩,⟨(R u75 Z1406 75),Z4752,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2133 u73 73),Z5481,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2827,(R Z6377 u82 82),Z2827,Z2827⟩⟩,⟨⟨(R u68 Z606 68),Z4102,(R (R Z7516 u82 82) u89 89),(R u68 Z606 68)⟩,⟨(R u96 Z1561 96),Z5067,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2243 48),Z5704,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z6571,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z4302,Z7605,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1760 u66 66),Z5215,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2360 48),Z5818,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u54 Z3175 54),(R Z6949 u82 82),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨(R Z1196 u85 85),Z4534,Z7768,(R Z1196 u85 85)⟩,⟨(R u54 Z1943 54),Z5359,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R Z7205 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u7 7),Z3879,Z7445,(R (R Z374 u4 4) u7 7)⟩,⟨(R u96 Z1446 96),Z4781,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2164,Z5508,Z2164,Z2164⟩,⟨Z2873,Z6409,Z2873,Z2873⟩⟩,⟨⟨(R Z667 u73 73),Z4154,(R Z7535 u82 82),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z5101,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2281 112),Z5725,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3054,Z6608,Z3054,Z3054⟩⟩,⟨⟨Z993,Z4366,(R Z7694 u89 89),Z993⟩,⟨Z1820,Z5239,Z1820,Z1820⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3225,Z6968,Z3225,Z3225⟩⟩,⟨⟨(R u96 Z1238 96),Z4594,Z7802,(R u96 Z1238 96)⟩,⟨Z1991,Z5393,Z1991,Z1991⟩,⟨Z2646,(R Z6295 u82 82),Z2646,Z2646⟩,⟨Z3566,(R Z7239 u89 89),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z3682,Z7269,(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1329,Z4662,Z1329,Z1329⟩,⟨(R u48 Z2038 48),Z5434,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2679 u115 115),Z6338,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z497,Z4014,Z7468,Z497⟩,⟨Z1502,Z4903,Z1502,Z1502⟩,⟨Z2187,Z5585,Z2187,Z2187⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z6497 u89 89),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z721,Z4216,(R Z7563 u82 82),Z721⟩,⟨(R u96 Z1646 96),Z5152,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2318,Z5758,Z2318,Z2318⟩,⟨Z3104,Z6698,Z3104,Z3104⟩⟩,⟨⟨(R u21 Z1096 21),Z4438,(R Z7719 u89 89),(R u21 Z1096 21)⟩,⟨(R u68 Z1863 68),Z5272,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2436 112),Z5930,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3262,Z7002,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3741,(R Z7402 u82 82),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1373,Z4718,Z1373,Z1373⟩,⟨(R u112 Z2076 112),Z5462,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2797,(R Z6363 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4064,(R Z7492 u82 82),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1533 32),Z5055,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u75 Z2224 75),Z5651,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2992,Z6533,Z2992,Z2992⟩⟩,⟨⟨Z777,Z4254,Z7591,Z777⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5186,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2342,Z5797,Z2342,Z2342⟩,⟨Z3151,(R Z6932 u82 82),Z3151,Z3151⟩⟩,⟨⟨(R u21 Z1149 21),Z4494,Z7741,(R u21 Z1149 21)⟩,⟨Z1922,Z5310,Z1922,Z1922⟩,⟨(R u112 Z2476 112),Z6064,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3392,Z7189,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u71 Z335 71),Z3859,Z7421,(R u71 Z335 71)⟩,⟨(R u32 Z1418 32),Z4763,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2138,Z5486,Z2138,Z2138⟩,⟨(R Z2835 u115 115),(R Z6387 u82 82),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z622,Z4114,(R (R Z7521 u82 82) u89 89),Z622⟩,⟨(R u32 Z1574 32),Z5071,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2253 48),Z5708,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3028,Z6580,Z3028,Z3028⟩⟩,⟨⟨Z941,Z4318,Z7612,Z941⟩,⟨Z1765,Z5219,Z1765,Z1765⟩,⟨(R u48 Z2364 48),Z5827,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3191,(R Z6953 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u32 Z1209 32),Z4546,Z7780,(R u32 Z1209 32)⟩,⟨Z1959,Z5368,Z1959,Z1959⟩,⟨(R u113 Z2516 113),Z6199,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R Z7211 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z379 u4 4),Z3883,Z7450,(R Z379 u4 4)⟩,⟨(R u96 Z1456 96),Z4800,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2168,Z5531,Z2168,Z2168⟩,⟨(R Z2888 u118 118),Z6415,(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z676,Z4170,(R Z7539 u82 82),Z676⟩,⟨(R u96 Z1606 96),Z5114,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2292,Z5733,Z2292,Z2292⟩,⟨Z3066,Z6628,Z3066,Z3066⟩⟩,⟨⟨(R Z1014 u4 4),Z4382,(R Z7698 u89 89),(R Z1014 u4 4)⟩,⟨(R Z1840 u4 4),Z5244,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u48 Z2405 48),Z5857,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3232,(R Z6983 u89 89),Z3232,Z3232⟩⟩,⟨⟨(R u96 Z1245 96),Z4610,Z7815,(R u96 Z1245 96)⟩,⟨(R u71 Z2007 71),Z5405,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z6308 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z3589,(R Z7244 u89 89),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z3707,Z7275,(R u65 Z225 65)⟩,⟨Z1352,Z4674,Z1352,Z1352⟩,⟨(R u48 Z2047 48),Z5440,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2731 u85 85) u118 118),Z6346,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4026,Z7473,(R (R Z506 u66 66) u73 73)⟩,⟨(R Z1515 u89 89),Z4916,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2197,Z5603,Z2197,Z2197⟩,⟨Z2973,(R Z6502 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z4224,(R Z7578 u89 89),(R (R Z746 u7 7) u11 11)⟩,⟨(R u96 Z1650 96),Z5161,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,Z5766,Z2328,Z2328⟩,⟨Z3115,Z6710,Z3115,Z3115⟩⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z4450,(R Z7727 u89 89),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z1873,Z5287,Z1873,Z1873⟩,⟨(R u48 Z2458 48),Z6041,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7008,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z288,Z3761,(R Z7407 u82 82),Z288⟩,⟨(R Z1383 u11 11),Z4730,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z5470,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6367 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R Z588 u11 11),Z4074,(R Z7497 u82 82),(R Z588 u11 11)⟩,⟨(R u96 Z1547 96),Z5059,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2229,Z5662,Z2229,Z2229⟩,⟨Z2996,Z6541,Z2996,Z2996⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4270,Z7596,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5193,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2346,Z5805,Z2346,Z2346⟩,⟨Z3155,Z6937,Z3155,Z3155⟩⟩,⟨⟨(R u21 Z1163 21),Z4506,Z7748,(R u21 Z1163 21)⟩,⟨(R u54 Z1927 54),Z5319,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u112 Z2480 112),Z6088,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3399,Z7194,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u71 Z342 71),Z3863,(R Z7436 u89 89),(R u71 Z342 71)⟩,⟨(R u32 Z1425 32),Z4771,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z5498,Z2144,Z2144⟩,⟨Z2840,(R Z6391 u82 82),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z4126,(R Z7525 u82 82),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1578 32),Z5080,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2260 48),Z5716,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3037,Z6596,Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z4334,Z7621,(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u3 Z1783 3),Z5225,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2378 112),Z5835,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3206 u118 118),(R Z6958 u82 82),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u32 Z1216 32),Z4558,Z7791,(R u32 Z1216 32)⟩,⟨Z1972,Z5376,Z1972,Z1972⟩,⟨(R u113 Z2520 113),Z6208,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,(R Z7216 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u71 (R u68 Z385 68) 71),Z3974,Z7454,(R u71 (R u68 Z385 68) 71)⟩,⟨(R u21 Z1471 21),Z4808,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨Z2172,Z5549,Z2172,Z2172⟩,⟨(R u113 Z2921 113),Z6421,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z702,Z4182,(R Z7544 u82 82),Z702⟩,⟨(R u32 Z1629 32),Z5122,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2303,Z5741,Z2303,Z2303⟩,⟨Z3077,Z6644,Z3077,Z3077⟩⟩,⟨⟨(R u68 Z1023 68),Z4396,(R Z7703 u89 89),(R u68 Z1023 68)⟩,⟨Z1846,Z5254,Z1846,Z1846⟩,⟨(R u48 Z2409 48),Z5864,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3236,(R Z6989 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z4626,Z7828,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2015,Z5413,Z2015,Z2015⟩,⟨Z2667,Z6315,Z2667,Z2667⟩,⟨Z3615,Z7248,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42358 ok42358)
