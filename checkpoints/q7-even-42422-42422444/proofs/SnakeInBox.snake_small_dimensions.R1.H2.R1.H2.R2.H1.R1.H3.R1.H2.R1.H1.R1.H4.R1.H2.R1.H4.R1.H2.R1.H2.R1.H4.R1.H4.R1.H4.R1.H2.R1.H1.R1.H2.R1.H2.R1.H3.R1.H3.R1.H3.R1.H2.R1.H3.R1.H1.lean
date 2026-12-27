import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36938 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3375425) (lf 945847188461338662) (lf 2113542)) (node (lf 10920724719606218145828) (lf 981897979403911246) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 4899528711) (lf 8043744286519220420662) (lf 4899528711) (lf 4899528711)) (node (lf 778329) (lf 693629117593239560) (lf 778329) (lf 778329))) (node (node (lf 43431850270727) (lf 3457393) (lf 43431850270727) (lf 43431850270727)) (node (lf 11879702673) (lf 7527082309176361648144) (lf 11879702673) (lf 11879702673)) (node (lf 120960239378628) (lf 1157509776159227918) (lf 120960239378628) (lf 120960239378628)) (node (lf 16175161551) (lf 738668411462385678) (lf 16175161551) (lf 16175161551))) (node (node (lf 47830836371463) (lf 878296495538143256) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825655833) (lf 7600833263271384809500) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 1098966830100152346) (lf 134704738771155) (lf 134704738771155)) (node (lf 13872528070710125068344) (lf 9002758787979561713686) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 86441664234464075638292494) (lf 819749701120606252) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8523341879) (lf 9150422816960100646942) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195851) (lf 1157536168062566468) (lf 67626341195851) (lf 67626341195851)) (node (lf 3326221) (lf 909811795312066586) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 891810590942085170) (lf 4764803079)) (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 12101460473106039095304) (lf 8043735291414593568844) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1810593) (lf 9002758780282980319240) (lf 1810593) (lf 1810593))) (node (node (lf 113811198713999) (lf 3539321) (lf 113811198713999) (lf 113811198713999)) (node (lf 1089971177462849698) (lf 7526974227183351070744) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 13893197967) (lf 945844441963970574) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200706608) (lf 9002812826777043746830) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 963870386419859607) (lf 774708756574732316) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1531963) (lf 8043618171436002656284) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157533966891794468) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 891795196839772182) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8191210140627843072142) (lf 918829992434565166) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516129) (lf 9298275992726942973982) (lf 516129) (lf 516129)) (node (lf 8191345281055680184474) (lf 141300532723782) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3195163) (lf 7305712384087305895972) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143287027277830) (lf 3342675) (lf 909834884116725828) (lf 9740205143287027277830)) (node (lf 103365905588388) (lf 7822122127965194256400) (lf 103365905588388) (lf 103365905588388)) (node (lf 7969930299079227113608) (lf 9372026971011221946454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1089999767986520226) (lf 891787500258377736) (lf 1089999767986520226) (lf 1089999767986520226))) (node (node (lf 44533509398537) (lf 3408255) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322573477) (lf 7527046284777389129752) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 891795194289332246) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 909805198242299918) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 50031738740763) (lf 1134996726765027356) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295844221082) (lf 9372080982320913285148) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 118211661586583) (lf 882796790993436705) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056895) (lf 738675008532152346) (lf 1056895) (lf 1056895))) (node (node (lf 160531650773029) (lf 918834390481076278) (lf 160531650773029) (lf 160531650773029)) (node (lf 1515681) (lf 9297996777246626889772) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 134148606820385) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 7748542328248197529636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900812294652559497) (lf 3408225) (lf 1098987168515063878) (lf 900812294652559497)) (node (lf 12819226791) (lf 6420223621556246741008) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 801729253485199368) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 6051225688587089690638) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 12147990661) (lf 810737552788455440) (lf 12147990661) (lf 12147990661)) (node (lf 12416639155) (lf 6862900449926877265948) (lf 12416639155) (lf 12416639155)) (node (lf 185823505596499) (lf 747686059164614682) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114800343) (lf 693636814174634006) (lf 17114800343) (lf 17114800343))) (node (node (lf 981886983952629915) (lf 981874339568369694) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 7822203200455068467230) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 91270270631974) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 9002812833374113513498) (lf 3326211) (lf 3326211))) (node (node (lf 3691372583) (lf 1144016570873266234) (lf 3691372583) (lf 3691372583)) (node (lf 178126521466949) (lf 7896044228741662457902) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 5682272789415183171592) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 801732001324744742) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 91267653271590) (lf 1335435)) (node (lf 11342766245) (lf 1117009266760155220) (lf 11342766245) (lf 11342766245)) (node (lf 5839052807) (lf 8043681238323460374586) (lf 5839052807) (lf 5839052807)) (node (lf 1056857) (lf 7305649318299359805448) (lf 1056857) (lf 1056857))) (node (node (lf 25840603750407) (lf 3178869) (lf 25840603750407) (lf 25840603750407)) (node (lf 16174686381) (lf 8043618164838932889616) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720590862) (lf 747686058359308302) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16174932143) (lf 7231871352502177021966) (lf 16174932143) (lf 16174932143))) (node (node (lf 10256777031044749778950) (lf 837759151089598488) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8120639541) (lf 9371720694350722990108) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 84671053381658) (lf 14832804051) (lf 14832804051)) (node (lf 16712114393) (lf 7453286328980669349910) (lf 16712114393) (lf 16712114393))) (node (node (lf 87421577519247) (lf 927836092177694764) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 7600977379558972555294) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 1157559257807093828) (lf 67626072694811) (lf 67626072694811)) (node (lf 3440913) (lf 1098962979259252762) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617434119) (lf 3260747) (lf 909824989451599922) (lf 2617434119)) (node (lf 19998916654) (lf 6346364587667236257808) (lf 19998916654) (lf 19998916654)) (node (lf 13490512069) (lf 9298140910026889052236) (lf 13490512069) (lf 13490512069)) (node (lf 2105553) (lf 7453286321284087955464) (lf 2105553) (lf 2105553))) (node (node (lf 113811198828687) (lf 3277179) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339638579237) (lf 6198817661073102192664) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972559) (lf 1098966829294845966) (lf 14966972559) (lf 14966972559)) (node (lf 1974481) (lf 7748515294555805351950) (lf 1974481) (lf 1974481))) (node (node (lf 84628054252200188107210760) (lf 900809546141335580) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638576115739) (lf 9371783744745506291740) (lf 34638576115739) (lf 34638576115739)) (node (lf 47834326425623) (lf 945846092506480676) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754468896988) (lf 909809595349286934) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 270361) (lf 981880387217866798) (lf 270361) (lf 270361)) (node (lf 401441) (lf 8043618178033072422952) (lf 401441) (lf 401441)) (node (lf 999919527894007962) (lf 1157559258209747018) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 9002812838871671652388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92918464454789) (lf 3539285) (lf 9002956971651933814852) (lf 92918464454789)) (node (lf 12617883812) (lf 9371648630159615164432) (lf 12617883812) (lf 12617883812)) (node (lf 181425459003467) (lf 9298276025712291807322) (lf 181425459003467) (lf 181425459003467)) (node (lf 16443547845) (lf 909801899707416584) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559503) (lf 3539327) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058213) (lf 7896026202248525037592) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 1157536164975558678) (lf 14027432137) (lf 14027432137)) (node (lf 1675407238955171892) (lf 1098956382189486094) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1270064576834289691) (lf 810737553727979550) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1548349) (lf 8043537107742221467678) (lf 1548349) (lf 1548349)) (node (lf 14967038103) (lf 891803996489564198) (lf 14967038103) (lf 14967038103)) (node (lf 2105599) (lf 7231871359099246788634) (lf 2105599) (lf 2105599))) (node (node (lf 99517145063557) (lf 981884785264377910) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105505) (lf 7822338316140471222316) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 5534662808028219293704) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 945846088949710884) (lf 3326245) (lf 3326245)))) (node (node (node (lf 111061010333835) (lf 3514795) (lf 945866980610162762) (lf 111061010333835)) (node (lf 3288719405) (lf 6862963493724590800912) (lf 3288719405) (lf 3288719405)) (node (lf 7315497035) (lf 909815644542287880) (lf 7315497035) (lf 7315497035)) (node (lf 136355549610152) (lf 7305604285601620901902) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 98966516727940) (lf 900809545336029200) (lf 98966516727940) (lf 98966516727940)) (node (lf 12819292339) (lf 7895918118056491204636) (lf 12819292339) (lf 12819292339)) (node (lf 1089990970819895490) (lf 1157522971104264218) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 17114751159) (lf 7305649325995941199894) (lf 17114751159) (lf 17114751159))) (node (node (lf 10478164998020239958042) (lf 810740302842593320) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 7379508364282998194206) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 891810593559330866) (lf 16711885015) (lf 16711885015)) (node (lf 3482023) (lf 7748515301152875118618) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 1080973872671359048) (lf 100617059377319) (lf 100617059377319)) (node (lf 125908377182341) (lf 9298077843139431333934) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523603999) (lf 7305586267904576503816) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 882796793678037030) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 11074084997) (lf 3195205) (lf 7748515314347014651954) (lf 11074084997)) (node (lf 12416524455) (lf 1144031964036055126) (lf 12416524455) (lf 12416524455)) (node (lf 113263121064130) (lf 8043744288718243676218) (lf 113263121064130) (lf 113263121064130)) (node (lf 1827037) (lf 9002749773083725561864) (lf 1827037) (lf 1827037))) (node (node (lf 9961593097067841052678) (lf 3342709) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8855234388183685070992) (lf 9371864802941729341456) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448519) (lf 801718807654973454) (lf 14027448519) (lf 14027448519)) (node (lf 17114456239) (lf 747675610717143054) (lf 17114456239) (lf 17114456239))) (node (node (lf 10256777044239291965446) (lf 927831143637172248) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 7600842270470639566876) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 1157516374705487908) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243499579) (lf 7305793441184017317910) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 122606218076303) (lf 1080958479508570156) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 8043735266125826129950) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 909835987185123398) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227927) (lf 7231871364596804927524) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13745036271623) (lf 3440975) (lf 97864723038258) (lf 13745036271623)) (node (lf 368677) (lf 7526956208386795044880) (lf 368677) (lf 368677)) (node (lf 14564270279) (lf 9298276018015710412876) (lf 14564270279) (lf 14564270279)) (node (lf 1990885) (lf 801715508650328072) (lf 1990885) (lf 1990885))) (node (node (lf 927837191354318991) (lf 3391869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 64325255864357) (lf 6862900447727854010392) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 725164212468531222) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 7453376396575170412558) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007063) (lf 927848736091652124) (lf 119309428007063) (lf 119309428007063)) (node (lf 8254873651) (lf 8043699236229295472668) (lf 8254873651) (lf 8254873651)) (node (lf 14564384979) (lf 141298250907684) (lf 14564384979) (lf 14564384979)) (node (lf 2089087) (lf 82471560249366) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 1144009973803499566) (lf 1319065) (lf 1319065)) (node (lf 1564849) (lf 6862999537914772619308) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 141300801159242) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 7748515306650433257508) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3539287) (lf 1098986069406154820) (lf 92919001391241)) (node (lf 4228243495) (lf 6641539514444890226704) (lf 4228243495) (lf 4228243495)) (node (lf 120410282221707) (lf 88520216551438) (lf 120410282221707) (lf 120410282221707)) (node (lf 24025546790) (lf 5682272792713718054926) (lf 24025546790) (lf 24025546790))) (node (node (lf 7674638256168252850312) (lf 878287698908119056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 8043744270026546003992) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 141297311383574) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 6125012669280108625942) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102814874558603) (lf 900809546275553310) (lf 102814874558603) (lf 102814874558603)) (node (lf 8389107771) (lf 7527046288075924013086) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 945847192018108454) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 747682207786909722) (lf 3162371) (lf 3162371))) (node (node (lf 8412490009117514285188) (lf 918836589504331834) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 9298077842039919706156) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 6567680476157833232392) (lf 16980353181) (lf 16980353181)) (node (lf 3457321) (lf 90168141643812) (lf 3457321) (lf 3457321)))) (node (node (node (lf 5167751197) (lf 3178861) (lf 1098993765584830546) (lf 5167751197)) (node (lf 3288703017) (lf 7822194185559232315408) (lf 3288703017) (lf 3288703017)) (node (lf 7315497029) (lf 141296371859464) (lf 7315497029) (lf 7315497029)) (node (lf 68727060930605) (lf 9002704740385986658318) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116560313417860) (lf 981874338628845584) (lf 116560313417860) (lf 116560313417860)) (node (lf 105015642742935) (lf 9297870667660967264284) (lf 105015642742935) (lf 105015642742935)) (node (lf 51132995625029) (lf 891797397272313882) (lf 51132995625029) (lf 51132995625029)) (node (lf 139654621708470) (lf 9002749780780306956310) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 990895282853224602) (lf 927833893154439208) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091037) (lf 9297978755151535980574) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 1157536166854606898) (lf 14564368537) (lf 14564368537)) (node (lf 3178761) (lf 7453376403172240179226) (lf 3178761) (lf 3178761))) (node (node (lf 100067236438178) (lf 927853684363739212) (lf 100067236438178) (lf 100067236438178)) (node (lf 8412670170696942895236) (lf 9371864822732938641460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587355) (lf 675614719083724808) (lf 17114587355) (lf 17114587355)) (node (lf 3326259) (lf 7748524314949199642662) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13221798021) (lf 3342661) (lf 7453376416366379712562) (lf 13221798021)) (node (lf 11342749833) (lf 1144046259834699888) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 9371927876426256826426) (lf 44535120453701) (lf 44535120453701)) (node (lf 1826977) (lf 7305658325498614562824) (lf 1826977) (lf 1826977))) (node (node (lf 96216999387275) (lf 3424633) (lf 96216999387275) (lf 96216999387275)) (node (lf 168229171789875) (lf 6346382606463792283672) (lf 168229171789875) (lf 168229171789875)) (node (lf 13893198023) (lf 1157532865903755278) (lf 13893198023) (lf 13893198023)) (node (lf 139654084542638) (lf 7305712371992677990414) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 118209782210711) (lf 1144003925751349272) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622745) (lf 7379535384781250838556) (lf 12416622745) (lf 12416622745)) (node (lf 14832804037) (lf 882795691481792545) (lf 14832804037) (lf 14832804037)) (node (lf 2072701) (lf 9002893895968383074326) (lf 2072701) (lf 2072701))) (node (node (lf 7010483411371519295630) (lf 810743601377476654) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325167) (lf 9298140884738121613342) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066907) (lf 108858899480609) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 747687705345048612) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 891820485607211076) (lf 22541666230281)) (node (lf 892973) (lf 6862891436130552741904) (lf 892973) (lf 892973)) (node (lf 14564270277) (lf 9372081009808703979598) (lf 14564270277) (lf 14564270277)) (node (lf 1925315) (lf 9002893888271801679880) (lf 1925315) (lf 1925315))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 12416622771) (lf 9297870665461944008728) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 801729254424723478) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 891790799732785166) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 981874339434151964) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 9150566931048665137180) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976631495) (lf 141298251022372) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720445434923302974) (lf 7231862351899992031258) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 1466531) (lf 927840490224205876) (lf 1466531) (lf 1466531)) (node (lf 1548465) (lf 7822257251347178405932) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 141301338030162) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 7748524313849688014884) (lf 3440927) (lf 3440927)))) (node (node (node (lf 756688309946753156) (lf 3539291) (lf 909835984567877702) (lf 756688309946753156)) (node (lf 97318524477583) (lf 7822131135164449013776) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043708269824413548682) (lf 725162012505718792) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712081609) (lf 7305586271203111387150) (lf 16712081609) (lf 16712081609))) (node (node (lf 14295474329) (lf 878294295977984016) (lf 14295474329) (lf 14295474329)) (node (lf 34638307680279) (lf 6198817663272125448220) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033618231379) (lf 88520753365014) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150688575524852891828) (lf 7453178242589612261398) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194820747) (lf 927831144039825438) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094009373) (lf 8855211861385427648542) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1098969576328445985) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 7305712378589747757082) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 981886984287633466) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 8855419034664868462636) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 7748272096877392019464) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 7453286337776762372134) (lf 3195179) (lf 3195179)))) (node (node (node (lf 147339658756124) (lf 3285391) (lf 147339658756124) (lf 147339658756124)) (node (lf 7583703081) (lf 9371720687753653223440) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 725162012908371982) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639378441600868396) (lf 7231862345302922264590) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 47830836387863) (lf 734173610880778264) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 6420241642551826022428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544200349672429731908) (lf 1157536165243994138) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 7305658333195195957270) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915351) (lf 1080956280485314600) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341791) (lf 7822257243650597011486) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 97864722563105) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 891797396802551834) (lf 3195149) (lf 3195149))) (node (node (lf 22542605918217) (lf 1080976071694614604) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302198343) (lf 8043618185729653817398) (lf 5302198343) (lf 5302198343)) (node (lf 14967038111) (lf 7305604282303086018568) (lf 14967038111) (lf 14967038111)) (node (lf 3522871) (lf 7748542329347709157414) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 9002956955159259398182) (lf 1138821)) (node (lf 10920724719606218145800) (lf 1080977171206242382) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5839118407) (lf 9372026953419035902006) (lf 5839118407) (lf 5839118407)) (node (lf 778321) (lf 6125057697579801018376) (lf 778321) (lf 778321))) (node (node (lf 25840603766799) (lf 3482023) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 9371765723749927010320) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 738668406630522894) (lf 1695823) (lf 1695823)) (node (lf 16175161519) (lf 9002749776382260445198) (lf 16175161519) (lf 16175161519))) (node (node (lf 47832447049751) (lf 783715955561054232) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 7895981168451274506268) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 1157559254988521498) (lf 14564368595) (lf 14564368595)) (node (lf 2040053) (lf 747680009703178262) (lf 2040053) (lf 2040053))) (node (node (lf 86441664369572614550798358) (lf 837764099630121004) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 9297996769550045495326) (lf 4228243487) (lf 4228243487)) (node (lf 67626341195803) (lf 1157540566109143108) (lf 67626341195803) (lf 67626341195803)) (node (lf 3211535) (lf 945840591391571994) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543626759) (lf 3490121) (lf 7748542335944778924082) (lf 1543626759)) (node (lf 163831125229612) (lf 5756068777307456864272) (lf 163831125229612) (lf 163831125229612)) (node (lf 12101460473106039078920) (lf 8855392030659290234956) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777873) (lf 747672313121783816) (lf 1777873) (lf 1777873))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089973376486105250) (lf 7600761203478323494936) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 14966972615) (lf 1157540562485264398) (lf 14966972615) (lf 14966972615)) (node (lf 13577380161132188794928) (lf 801718807185211406) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 117659959279767) (lf 783715955829489692) (lf 117659959279767) (lf 117659959279767)) (node (lf 33539064487963) (lf 8855274910680699322396) (lf 33539064487963) (lf 33539064487963)) (node (lf 48934106587207) (lf 909817295487451172) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 9002902903167637831702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1318945) (lf 927837191689322542) (lf 1318945) (lf 1318945)) (node (lf 499745) (lf 9372080983420424912926) (lf 499745) (lf 499745)) (node (lf 999920078253867162) (lf 945866983227408458) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 7453286336677250744356) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205152083120300038) (lf 3391829) (lf 9002920942854914785348) (lf 9740205152083120300038)) (node (lf 103365905588388) (lf 7895909104260166680592) (lf 103365905588388) (lf 103365905588388)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 9002902895471056437256) (lf 2007269) (lf 2007269))) (node (node (lf 82209907429036952849072136) (lf 3441023) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154611) (lf 7600833261072361553944) (lf 16443154611) (lf 16443154611)) (node (lf 14027448521) (lf 891801246972297238) (lf 14027448521) (lf 14027448521)) (node (lf 68727329169461) (lf 945833994321805326) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1270046982769180699) (lf 774708756708950046) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 104466222637210) (lf 6346436652957855711262) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430134423) (lf 882796797234806822) (lf 14430134423) (lf 14430134423)) (node (lf 1056893) (lf 9002749782979330211866) (lf 1056893) (lf 1056893))) (node (node (lf 160532187643941) (lf 927841589735833654) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105529) (lf 7527172396562072010796) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 134151224115316) (lf 16980353243) (lf 16980353243)) (node (lf 3227941) (lf 909817291930681380) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10403045515) (lf 3440993) (lf 108859839316038) (lf 10403045515)) (node (lf 11745419407) (lf 6420241635954756255760) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921925) (lf 882794046778015752) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355549839528) (lf 6125012664882062114830) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14295474309) (lf 878300893047848976) (lf 14295474309) (lf 14295474309)) (node (lf 101717107859607) (lf 7379409283991684235292) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410953392339) (lf 1157516374034399258) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114800311) (lf 6125057705276382412822) (lf 17114800311) (lf 17114800311))) (node (node (lf 981886983818403978) (lf 981891931754414110) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12685107357) (lf 8043564129339985739806) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 141298385240102) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 801725404254978074) (lf 3350935) (lf 3350935))) (node (node (lf 3154436103) (lf 918844286085726280) (lf 3154436103) (lf 3154436103)) (node (lf 117111747322053) (lf 8043618181331607306286) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 6051207670890045292552) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 7305793449980110340134) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 1098969576731738150) (lf 1597579)) (node (lf 97318121824393) (lf 1135023665269669972) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512367419398) (lf 8043699252721969889338) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 729121) (lf 7453223270889304653832) (lf 729121) (lf 729121))) (node (node (lf 43433863536647) (lf 3228021) (lf 43433863536647) (lf 43433863536647)) (node (lf 11879653521) (lf 7527172381168909221904) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300615) (lf 1157516373229092878) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114685647) (lf 7305658328797149446158) (lf 17114685647) (lf 17114685647))) (node (node (lf 10256777044239291973655) (lf 878304192119652376) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 3825541145) (lf 6862972507520915324956) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 141297579933722) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827377979483) (lf 801723204292198422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 105014032031895) (lf 954857689941966892) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 8043699237328807100446) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 107762945048644) (lf 67626072629275) (lf 67626072629275)) (node (lf 3457297) (lf 84670583504922) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3293515) (lf 945853785531105330) (lf 4764917767)) (node (lf 1417261) (lf 6420151563962208682000) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 9150666036628746534988) (lf 110514274869385) (lf 110514274869385)) (node (lf 1712289) (lf 7748434226463977652232) (lf 1712289) (lf 1712289))) (node (node (lf 783713206245908618) (lf 3309947) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 33538661834789) (lf 6346391613663047041048) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 1157559254183215118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974449) (lf 882783599538503694) (lf 1974449) (lf 1974449))) (node (node (lf 10330573028833030774792) (lf 900827138327379996) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341787) (lf 7527172387765978988572) (lf 4228341787) (lf 4228341787)) (node (lf 12617996333166656897046) (lf 1157540563961659428) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 140754468896956) (lf 909809596288811030) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 270353) (lf 1080959579020197934) (lf 270353) (lf 270353)) (node (lf 96718788214909369626001440) (lf 9372026945722454507560) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 111058862293025) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 801730901813116964) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110510650499205) (lf 3359063) (lf 945863682075279428) (lf 110510650499205)) (node (lf 103365905588388) (lf 6198817656675055681552) (lf 103365905588388) (lf 103365905588388)) (node (lf 181425459019851) (lf 9372063014101892137072) (lf 181425459019851) (lf 181425459019851)) (node (lf 16443547813) (lf 945830696726446088) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844559497) (lf 734170311808974864) (lf 114910844559497) (lf 114910844559497)) (node (lf 16443220149) (lf 9371765728147973521432) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 945844442500841494) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 78073513738254) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 87421711769739) (lf 819744752982736926) (lf 87421711769739) (lf 87421711769739)) (node (lf 4094124085) (lf 6420241643651337650206) (lf 4094124085) (lf 4094124085)) (node (lf 14430036119) (lf 891803994342080550) (lf 14430036119) (lf 14430036119)) (node (lf 2105597) (lf 7305658335394219212826) (lf 2105597) (lf 2105597))) (node (node (lf 125906229502117) (lf 1135007172595253302) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 8043699245025388494892) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 5682236760618164142088) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 9002956954059747770404) (lf 3211559) (lf 3211559)))) (node (node (node (lf 3020136465) (lf 3539297) (lf 1098989367538319434) (lf 3020136465)) (node (lf 3288719401) (lf 7379472327789397770256) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162629) (lf 1157536164036034568) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117024664285675688) (lf 7453178238191565750286) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 116558702772356) (lf 918823943845543952) (lf 116558702772356) (lf 116558702772356)) (node (lf 100617327796375) (lf 8043492070646436053020) (lf 100617327796375) (lf 100617327796375)) (node (lf 1089990970954113218) (lf 882794047985975322) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309215415) (lf 7453223278585886048278) (lf 16309215415) (lf 16309215415))) (node (node (lf 12684861595) (lf 837761900606865448) (lf 12684861595) (lf 12684861595)) (node (lf 16980091061) (lf 8043591150937750011934) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 891810591411847218) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 882790196608270362) (lf 3514795) (lf 3514795))) (node (node (lf 819750800968704162) (lf 1117002669690388552) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 8412670172896167502018) (lf 9372080992216517935150) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 105785658223678075989245982) (lf 7453160220494521352200) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227955) (lf 9002893904764476096550) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 13221568645) (lf 3227973) (lf 882803390747803698) (lf 13221568645)) (node (lf 11342766217) (lf 1135026963804553306) (lf 11342766217) (lf 11342766217)) (node (lf 117661167575234) (lf 8855419042361449857082) (lf 117661167575234) (lf 117661167575234)) (node (lf 1827033) (lf 738665113867026440) (lf 1827033) (lf 1827033))) (node (node (lf 9961593105863934074886) (lf 3252619) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1466419) (lf 9372026932528314974224) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 1157522970298957838) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654084772046) (lf 9002758783581515202574) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 100615985504407) (lf 954852741401444376) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639145) (lf 8043564128240474112028) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 801730896981164065) (lf 14564368581) (lf 14564368581)) (node (lf 13946306041455445753914) (lf 7453367393773962166294) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 122608365592731) (lf 1116987276527599660) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292319) (lf 8043744273325080887326) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 1157536168196784198) (lf 121510733439131) (lf 121510733439131)) (node (lf 3277079) (lf 7305658340891777351716) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293831) (lf 3457359) (lf 1098976173801504818) (lf 22541129293831)) (node (lf 7315234853) (lf 5829873768000938803216) (lf 7315234853) (lf 7315234853)) (node (lf 119310502125705) (lf 9372062994310682837068) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876163) (lf 7453367386077380771848) (lf 1876163) (lf 1876163))) (node (node (lf 927837191354310794) (lf 3416479) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 64325524299813) (lf 7379409281792660979736) (lf 64325524299813) (lf 64325524299813)) (node (lf 7583965263) (lf 738672804677034006) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 7748524301755060109326) (lf 16443662515) (lf 16443662515))) (node (node (lf 12416393353) (lf 954852741669879836) (lf 12416393353) (lf 12416393353)) (node (lf 67623924949019) (lf 8855355975473992138780) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384967) (lf 1098968479837356068) (lf 14564384967) (lf 14564384967)) (node (lf 1720445434923532350) (lf 1098960780638715926) (lf 1720445434923532350) (lf 1720445434923532350))) (node (node (lf 1319057) (lf 837768497676632116) (lf 1319057) (lf 1319057)) (node (lf 1564833) (lf 7527082324569524437036) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 115459526328402) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 882795694166409252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 7748542346939895201862) (lf 110511187435657)) (node (lf 3154436111) (lf 6862900443329807499280) (lf 3154436111) (lf 3154436111)) (node (lf 129206375243915) (lf 10805583994) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175112393) (lf 6124994650483552600078) (lf 16175112393) (lf 16175112393))) (node (node (lf 936845490254913672) (lf 734173610343907344) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 31339772796967) (lf 9372026936926361485336) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 1098960780235382806) (lf 16174948497) (lf 16174948497)) (node (lf 9298276040563618513108) (lf 6567734527049943171094) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120407060603019) (lf 900827138461597726) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094074925) (lf 7600833264370896437278) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 1157540564095877158) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 9002758790178584969242) (lf 3187075) (lf 3187075))) (node (node (lf 8412526037914533249156) (lf 927843788759089210) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 9371864818334892130348) (lf 1728707) (lf 1728707)) (node (lf 9298154428528259072156) (lf 7231763262812585050120) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3506473) (lf 1098968477220110372) (lf 3506473) (lf 3506473)))) (node (node (node (lf 147337511141392) (lf 3244397) (lf 115456909082706) (lf 147337511141392)) (node (lf 3288702993) (lf 7895981161854204739600) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082885) (lf 1157559253780561928) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 693632416128122894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1237015) (lf 981891930814890000) (lf 1237015) (lf 1237015)) (node (lf 12819292327) (lf 9371657643955939688476) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158341) (lf 1157533966220705818) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355683942582) (lf 738672810448420886) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 1302559) (lf 954855490918711336) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 7379535385880762466334) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 945853789087875122) (lf 16711885001) (lf 16711885001)) (node (lf 3211529) (lf 7748524308352129875994) (lf 3211529) (lf 3211529))) (node (node (lf 1384489) (lf 954875282128011340) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9298140896832749518900) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967070879) (lf 6051225685288554807304) (lf 14967070879) (lf 14967070879)) (node (lf 3391797) (lf 891803992932794406) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1006706695) (lf 3211591) (lf 7748524321546269409330) (lf 1006706695)) (node (lf 11879653513) (lf 1135043456478969976) (lf 11879653513) (lf 11879653513)) (node (lf 48933166964805) (lf 9372026955618059157562) (lf 48933166964805) (lf 48933166964805)) (node (lf 1810649) (lf 7453232278088559411208) (lf 1810649) (lf 1810649))) (node (node (lf 113809185431691) (lf 3449251) (lf 113809185431691) (lf 113809185431691)) (node (lf 168229171806259) (lf 6420169582758764707864) (lf 168229171806259) (lf 168229171806259)) (node (lf 113813078204559) (lf 891790796242821134) (lf 113813078204559) (lf 113813078204559)) (node (lf 139653681889454) (lf 7453286324582622838798) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 100066162573463) (lf 734173611149213724) (lf 100066162573463) (lf 100066162573463)) (node (lf 16711622837) (lf 7527109337371195686940) (lf 16711622837) (lf 16711622837)) (node (lf 16443482325) (lf 882795697723179044) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084845) (lf 882787998524538902) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191075032088930599054) (lf 819750800632234030) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 9371927861033094037534) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 108862456561734) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473689) (lf 9002758795676143108132) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 9002902928456405270596) (lf 40133852274697)) (node (lf 59926672416805) (lf 7379400270195359711248) (lf 59926672416805) (lf 59926672416805)) (node (lf 13490495625) (lf 9298140914424935563348) (lf 13490495625) (lf 13490495625)) (node (lf 1925283) (lf 882780301943144456) (lf 1925283) (lf 1925283))) (node (node (lf 5435957263) (lf 3539325) (lf 5435957263) (lf 5435957263)) (node (lf 12685058227) (lf 9371657641756916432920) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 1157522970835828758) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 7748542316153569624078) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 1080953531236483100) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911276699) (lf 9298140883638609985564) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967038163) (lf 801731996492808225) (lf 14967038163) (lf 14967038163)) (node (lf 2089183) (lf 7305649328194964455450) (lf 2089183) (lf 2089183))) (node (node (lf 1351717) (lf 963869287243235380) (lf 1351717) (lf 1351717)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 141303619682412) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 891802893421166628) (lf 3473695) (lf 3473695)))) (node (node (node (lf 900803498022609028) (lf 3318163) (lf 945864780647383110) (lf 900803498022609028)) (node (lf 11879702695) (lf 8043492064049366286352) (lf 11879702695) (lf 11879702695)) (node (lf 8634004080183119200394) (lf 725164211529007112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712081577) (lf 7453160223793056235534) (lf 16712081577) (lf 16712081577))) (node (node (lf 12147957893) (lf 774708755769425936) (lf 12147957893) (lf 12147957893)) (node (lf 30239992635415) (lf 6346391615862070296604) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 141297311498262) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298262528114529304756) (lf 7748326147769501958166) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073901723) (lf 954852741804097566) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 6862972508620426952734) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1098969579348983846) (lf 8120901717) (lf 8120901717)) (node (lf 3260675) (lf 7453286331179692605466) (lf 3260675) (lf 3260675))) (node (node (lf 3154452519) (lf 1080966176089964602) (lf 3154452519) (lf 3154452519)) (node (lf 1459212463857270853) (lf 9298140892434703007788) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 639585921125171208) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 7748434242956652068902) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171471) (lf 3375473) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 7379481334988652527632) (lf 7583703057) (lf 7583703057)) (node (lf 114362968260804) (lf 1157507577135939598) (lf 114362968260804) (lf 114362968260804)) (node (lf 1639371844329504812) (lf 7305649321597894688782) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 47830433718279) (lf 878288798956634136) (lf 47830433718279) (lf 47830433718279)) (node (lf 1515577) (lf 6862963500321660567580) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 84669643366426) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1693423836756607064) (lf 7453232285785140805654) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 34636696870927) (lf 1134999476013858856) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341883) (lf 7896044219945569435678) (lf 8523341883) (lf 8523341883)) (node (lf 67626206978123) (lf 97867340398642) (lf 67626206978123) (lf 67626206978123)) (node (lf 3244301) (lf 7748542322750639390746) (lf 3244301) (lf 3244301))) (node (node (lf 26940786647049) (lf 1117004868713644108) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435608825863) (lf 9371846809433940754486) (lf 43435608825863) (lf 43435608825863)) (node (lf 17114587343) (lf 7453178234893030866952) (lf 17114587343) (lf 17114587343)) (node (lf 3359035) (lf 909818391442309158) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1335429) (lf 3440961) (lf 945847189400862758) (lf 1335429)) (node (lf 10920724719606218129416) (lf 1135020366734786638) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 47834057990151) (lf 9372062982216054931510) (lf 47834057990151) (lf 47834057990151)) (node (lf 778273) (lf 6567779555349635563528) (lf 778273) (lf 778273))) (node (node (lf 43432789811215) (lf 3506545) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 7527109330774125920272) (lf 11879686313) (lf 11879686313)) (node (lf 43435743043599) (lf 738678859104550926) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734799) (lf 738668412401909774) (lf 17114734799) (lf 17114734799))) (node (node (lf 47832446984199) (lf 878297595049787416) (lf 47832446984199) (lf 47832446984199)) (node (lf 3825639465) (lf 8043555121041219354652) (lf 3825639465) (lf 3825639465)) (node (lf 121510330785989) (lf 84670582890522) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040025) (lf 7231925400095752077334) (lf 2040025) (lf 2040025))) (node (node (lf 86441664369572614550798350) (lf 900814494413422636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9371783745845017919518) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 107762944933956) (lf 67626072694859) (lf 67626072694859)) (node (lf 3244303) (lf 9002956948562189631514) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 909824988512075826) (lf 2617368583)) (node (lf 19998818348) (lf 5829855753602429288464) (lf 19998818348) (lf 19998818348)) (node (lf 114912455614661) (lf 9371900864724097204300) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105561) (lf 7231925392399170682888) (lf 2105561) (lf 2105561))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 1089973376620322978) (lf 7895909108658213191704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 122609439662223) (lf 88520216379406) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200477232) (lf 7305793436785970806798) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1253401) (lf 810737553593761820) (lf 1253401) (lf 1253401)) (node (lf 8254890043) (lf 9150422815860589019164) (lf 8254890043) (lf 8254890043)) (node (lf 48934106587159) (lf 1157536165915082788) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792889672121417788) (lf 891795197779296278) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 954858789453594670) (lf 270367) (lf 270367)) (node (lf 466993) (lf 7527046293573482151976) (lf 466993) (lf 466993)) (node (lf 999920078253801626) (lf 1157540566511796298) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 7748434241857140441124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205152083657170950) (lf 3424597) (lf 909834885056249924) (lf 9740205152083657170950)) (node (lf 11812577444) (lf 8043483056850111528976) (lf 11812577444) (lf 11812577444)) (node (lf 50033081294923) (lf 9298239996915272777818) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 891787501197901832) (lf 1876165) (lf 1876165))) (node (node (lf 97316511015049) (lf 3473791) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622757) (lf 7895981166252251250712) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 909809593067249686) (lf 16174948559) (lf 16174948559)) (node (lf 1675407239156768852) (lf 9002956941965119864846) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1270064574955225115) (lf 878296495940796446) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 103366643826842) (lf 6862945487022662680606) (lf 103366643826842) (lf 103366643826842)) (node (lf 14967038151) (lf 1157532867514368038) (lf 14967038151) (lf 14967038151)) (node (lf 1056889) (lf 738675009471676442) (lf 1056889) (lf 1056889))) (node (node (lf 160532187676709) (lf 927848737836482614) (lf 160532187676709) (lf 160532187676709)) (node (lf 1450145) (lf 9298059827641410191404) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 134149076631668) (lf 14832853149) (lf 14832853149)) (node (lf 3260709) (lf 9002920925262728740900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 1098987168917782598) (lf 13624270987)) (node (lf 12819226767) (lf 6641602564839673528336) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710789) (lf 1157532865501102088) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956697792680) (lf 6567734522651896659982) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14295670941) (lf 819744752043212816) (lf 14295670941) (lf 14295670941)) (node (lf 12416639143) (lf 7526983236581629083676) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739748034) (lf 801729254693158938) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16711868599) (lf 6567779563046216957974) (lf 16711868599) (lf 16711868599))) (node (node (lf 981886983952621706) (lf 1116982328389730334) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091067) (lf 9297942726354516951070) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 882803394304573490) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 7305793443383040573466) (lf 3416479) (lf 3416479))) (node (node (lf 3691307015) (lf 918844288233209928) (lf 3691307015) (lf 3691307015)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 6124994647185017716744) (lf 8523604047) (lf 8523604047)) (node (lf 3457327) (lf 7453367402570055188518) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 106663500660868) (lf 3547567) (lf 7305793456577180106802) (lf 106663500660868)) (node (lf 11879653543) (lf 1080981569252753494) (lf 11879653543) (lf 11879653543)) (node (lf 118211393167559) (lf 8043708259921224646714) (lf 118211393167559) (lf 118211393167559)) (node (lf 663585) (lf 7748371176069194350600) (lf 663585) (lf 663585))) (node (node (lf 43433863667727) (lf 3277173) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686377) (lf 7600977371862391160848) (lf 16174686377) (lf 16174686377)) (node (lf 14027448523) (lf 801718802353233934) (lf 14027448523) (lf 14027448523)) (node (lf 17114685615) (lf 7453232281387094294542) (lf 17114685615) (lf 17114685615))) (node (node (lf 10256777044238889312262) (lf 900809545872900120) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 8120639529) (lf 7379481341585722294300) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 747687700647411745) (lf 14295916741) (lf 14295916741)) (node (lf 69827377979451) (lf 9002812831175090257942) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 122606218076311) (lf 963864889196724268) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 8043708244528061857822) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961242) (lf 141300398506052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3490065) (lf 1098962979661971482) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 9002956961756329164850) (lf 4765048839)) (node (lf 401453) (lf 6641512492847125954576) (lf 401453) (lf 401453)) (node (lf 14027399367) (lf 9298239989218691383372) (lf 14027399367) (lf 14027399367)) (node (lf 9445732885817342951584) (lf 801715507710803976) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927828394321764490) (lf 3342715) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524299827) (lf 6420178589958019465240) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 88520216494094) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 9002893891570336563214) (lf 16174948529) (lf 16174948529))) (node (node (lf 10268893321) (lf 918823944650850332) (lf 10268893321) (lf 10268893321)) (node (lf 8254906427) (lf 8043681221830785957916) (lf 8254906427) (lf 8254906427)) (node (lf 12617996333166656798742) (lf 90167201529889) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 1153060609204125884) (lf 945838392368316438) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319071) (lf 1116988376039227438) (lf 1319071) (lf 1319071)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 111061479931978) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 7305793448880598712356) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92919001325701) (lf 3424599) (lf 1098986069003436100) (lf 92919001325701)) (node (lf 1433647) (lf 6346391609265000529936) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 9372081028500401651824) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369543845) (lf 74774978854920) (lf 15369543845) (lf 15369543845))) (node (node (lf 936836693155233928) (lf 878285499884830736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443154597) (lf 7527109335172172431384) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 82470620110870) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 1098956382592204814) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008792731) (lf 837759151492251678) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 6862963501421172195358) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 909818394999078950) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105593) (lf 7453232287984164061210) (lf 2105593) (lf 2105593))) (node (node (lf 6641602578041397330052) (lf 1144021519950659638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 8855355984270085161004) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 6051171642093026263048) (lf 16980353229) (lf 16980353229)) (node (lf 3309863) (lf 945846089889234980) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5167620113) (lf 3359079) (lf 111058862571594) (lf 5167620113)) (node (lf 3288719377) (lf 7527046280379342618640) (lf 3288719377) (lf 3288719377)) (node (lf 5436448837) (lf 945844441561317384) (lf 5436448837) (lf 5436448837)) (node (lf 1925323) (lf 7748326143371455447054) (lf 1925323) (lf 1925323))) (node (node (lf 116560313417880) (lf 927831143100301328) (lf 116560313417880) (lf 116560313417880)) (node (lf 12282388647) (lf 8855148809891132719132) (lf 12282388647) (lf 12282388647)) (node (lf 1744981) (lf 891797393312587802) (lf 1744981) (lf 1744981)) (node (lf 17114521783) (lf 7748371183765775745046) (lf 17114521783) (lf 17114521783))) (node (node (lf 14832345243) (lf 900812295390167080) (lf 14832345243) (lf 14832345243)) (node (lf 12684992669) (lf 6863008537417445982238) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 909824986230177825) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 9002893898167406329882) (lf 3547567) (lf 3547567))) (node (node (lf 95668787273890) (lf 1135017068199903304) (lf 95668787273890) (lf 95668787273890)) (node (lf 7822338331541218279556) (lf 9371765743541136310324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070935) (lf 675614718144200712) (lf 14967070935) (lf 14967070935)) (node (lf 3277107) (lf 882796794617561126) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1351813) (lf 3260741) (lf 9002893911361545863218) (lf 1351813)) (node (lf 97318121808009) (lf 1135039058432458864) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570228418) (lf 9150566947541339553850) (lf 117661570228418) (lf 117661570228418)) (node (lf 1827025) (lf 6567788562548890320904) (lf 1827025) (lf 1827025))) (node (node (lf 9961593105864873598982) (lf 3375481) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 32439284441139) (lf 9372080975723843518480) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448463) (lf 882783596853862414) (lf 14027448463) (lf 14027448463)) (node (lf 139654084772014) (lf 747675611656667150) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 118208171548823) (lf 963859940656201752) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 8855220867485170778140) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 801730904430362660) (lf 16443449557) (lf 16443449557)) (node (lf 1702428837122097210) (lf 7748515298953851863062) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 105014031999119) (lf 1135001675037114412) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 8855419026968287068190) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 945864778902454305) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375385) (lf 7453232293481722200100) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133315338247) (lf 3539279) (lf 7453376426261984362564) (lf 40133315338247)) (node (lf 499757) (lf 6198808649475800924176) (lf 499757) (lf 499757)) (node (lf 13490512009) (lf 9372081008709192351820) (lf 13490512009) (lf 13490512009)) (node (lf 1876131) (lf 7748515291257270468616) (lf 1876131) (lf 1876131))) (node (node (lf 1187857) (lf 3441021) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136882) (lf 8043492068447412797464) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465169) (lf 738678859641421846) (lf 5436465169) (lf 5436465169)) (node (lf 1990867) (lf 891790798793261070) (lf 1990867) (lf 1990867))) (node (node (lf 14563877001) (lf 963859940924637212) (lf 14563877001) (lf 14563877001)) (node (lf 8254873627) (lf 9371864809538799108124) (lf 8254873627) (lf 8254873627)) (node (lf 119311441649815) (lf 1157559255659610148) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889002893577273406) (lf 6125057707475405668378) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1351843) (lf 900818892459933748) (lf 1351843) (lf 1351843)) (node (lf 2105535) (lf 9371765739143089799212) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 141301337915474) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 882795695105933348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261177481) (lf 3391835) (lf 909835983628353606) (lf 110512261177481)) (node (lf 4228243471) (lf 7379409277394614468624) (lf 4228243471) (lf 4228243471)) (node (lf 120410416439435) (lf 725157614459142152) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711983305) (lf 6567716508253387145230) (lf 16711983305) (lf 16711983305))) (node (node (lf 10537345157) (lf 878288798419763216) (lf 10537345157) (lf 10537345157)) (node (lf 31339772796951) (lf 9372062965723380514840) (lf 31339772796951) (lf 31339772796951)) (node (lf 8855378520966094717072) (lf 1098966829831716886) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298276040563618513076) (lf 7231817313704694988822) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073885339) (lf 918823944785068062) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 7822194193255813709854) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 91270270517286) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 747682208726433818) (lf 3195139) (lf 3195139))) (node (node (lf 8412526040113556504708) (lf 954865386523361338) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9298086849239174463532) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 7305550239107557474312) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 7231925408891845099558) (lf 3522857) (lf 3522857)))) (node (node (node (lf 147339658625040) (lf 3309933) (lf 1098993765987549266) (lf 147339658625040)) (node (lf 7583703085) (lf 8043555114444149587984) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849541) (lf 88519813840904) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792233005) (lf 6125057700878335901710) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 17044108140551) (lf 734172511369134104) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819292311) (lf 6862945485923151052828) (lf 12819292311) (lf 12819292311)) (node (lf 64327403610181) (lf 909811792090505242) (lf 64327403610181) (lf 64327403610181)) (node (lf 139654621479094) (lf 6567788570245471715350) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 17044242358287) (lf 963862690173468712) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341815) (lf 7527109338470707314718) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 97867340283954) (lf 14564270233) (lf 14564270233)) (node (lf 3326217) (lf 891797395863027738) (lf 3326217) (lf 3326217))) (node (node (lf 26940786663461) (lf 963882481382768716) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 9372026952319524274228) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 6125012661583527231496) (lf 14967038159) (lf 14967038159)) (node (lf 3424565) (lf 9002902911963730853926) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1543577607) (lf 3342663) (lf 891810590002561074) (lf 1543577607)) (node (lf 12416524425) (lf 1144050655733727352) (lf 12416524425) (lf 12416524425)) (node (lf 40136939708425) (lf 9372026963314640552008) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 7748380183268449107976) (lf 1810641) (lf 1810641))) (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (node (lf 102816619602099) (lf 6862891440528599253016) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966972619) (lf 891801246435426318) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 7748434229762512535566) (lf 1974385) (lf 1974385))) (node (node (lf 117658348617879) (lf 878288799225069596) (lf 117658348617879) (lf 117658348617879)) (node (lf 12416524441) (lf 7600896313666168111132) (lf 12416524441) (lf 12416524441)) (node (lf 16443416773) (lf 1157532867380150308) (lf 16443416773) (lf 16443416773)) (node (lf 68727732084797) (lf 7453376400973216923670) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 8191210140627843104918) (lf 837765199141748782) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516153) (lf 9298239963929923944478) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 141300532609094) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 747687706284572708) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 891820486546735172) (lf 40134926016521)) (node (lf 59927477723173) (lf 7526974222785304559632) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027399305) (lf 9372026969911710318676) (lf 14027399305) (lf 14027399305)) (node (lf 1990851) (lf 7453376393276635529224) (lf 1990851) (lf 1990851))) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (node (lf 134702859460787) (lf 6862963498122637312024) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 882787994900373526) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 909805197302775822) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 1080971123422527516) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221082) (lf 9371927859933582409756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122609976631447) (lf 801732003941990438) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089151) (lf 7453223280784909303834) (lf 2089151) (lf 2089151))) (node (node (lf 29140078370853) (lf 981883685752750132) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105533) (lf 8855274919476792344620) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 10805526636) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 9002902910864219226148) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900812294115631236) (lf 3342687) (lf 9002956972751445442630) (lf 900812294115631236)) (node (lf 11879702671) (lf 9297870661063897497616) (lf 11879702671) (lf 11879702671)) (node (lf 8634058123378647646346) (lf 738678858701897736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16174882985) (lf 7748308128972945932302) (lf 16174882985) (lf 16174882985))) (node (node (lf 14295441541) (lf 878296495001272336) (lf 14295441541) (lf 14295441541)) (node (lf 11437260579666835849238) (lf 6420178592157042720796) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 185823237144659) (lf 738675003700289562) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040562678857908) (lf 693636813235109910) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 837756402579759242) (lf 954870333990141982) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8389107741) (lf 7379481342685233922078) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1098969577201500198) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 7748434236359582302234) (lf 3293443) (lf 3293443))) (node (node (lf 30239321546759) (lf 1116994973108994106) (lf 30239321546759) (lf 30239321546759)) (node (lf 178125984563269) (lf 9372026947921477763116) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 9002650693891923230728) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 801732000385220646) (lf 3260715) (lf 3260715)))) (node (node (node (lf 17043571204103) (lf 3408241) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702701) (lf 7527055287578597376016) (lf 11879702701) (lf 11879702701)) (node (lf 120960239378634) (lf 725164211931660302) (lf 120960239378634) (lf 120960239378634)) (node (lf 1639378441399271468) (lf 7453223274187839537166) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 47832447000599) (lf 756694357796782104) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825655861) (lf 7379472334386467536924) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262711230532) (lf 88521021685786) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 13872528070710125068344) (lf 7748380190965030502422) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 52231030431771) (lf 783720904101576748) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8043618172535514284062) (lf 4228309039) (lf 4228309039)) (node (lf 51133398212635) (lf 141299190546482) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260685) (lf 909811794372542490) (lf 3260685) (lf 3260685))) (node (node (lf 31338833158153) (lf 1135019267223158860) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 9371864823832450269238) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 7748326140072920563720) (lf 14966972575) (lf 14966972575)) (node (lf 3506491) (lf 9002920926362240368678) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1597573) (lf 3473729) (lf 1098969576329019430) (lf 1597573)) (node (lf 92919941079177) (lf 1144027565989544014) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302181895) (lf 9372080996614564446262) (lf 5302181895) (lf 5302181895)) (node (lf 761889) (lf 7231862342004387381256) (lf 761889) (lf 761889))) (node (node (lf 43433863553039) (lf 3539313) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 7896044212248988041232) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720623630) (lf 1157515273717448718) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114734767) (lf 6567788565847425204238) (lf 17114734767) (lf 17114734767))) (node (node (lf 10256632915856673923078) (lf 819744752580083736) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3825639449) (lf 8855211860285916020764) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 88521021800474) (lf 134705007206611) (lf 134705007206611)) (node (lf 2039993) (lf 7305712376390724501526) (lf 2039993) (lf 2039993))) (node (node (lf 86441664369572614550765582) (lf 918828892922937388) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 8043681222930297585694) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 141300398391364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 945840592331096090) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 9002920932959310135346) (lf 4764852231)) (node (lf 19998916652) (lf 6198790635077291409424) (lf 19998916652) (lf 19998916652)) (node (lf 119310502125765) (lf 8855419052257054507084) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777825) (lf 7305712368694143107080) (lf 1777825) (lf 1777825))) (node (node (lf 113811198697611) (lf 3244411) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 8043483061248158040088) (lf 1482805) (lf 1482805)) (node (lf 13893165199) (lf 141296774512654) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188794928) (lf 7453367389375915655182) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 10330573028833030774806) (lf 837759151358033948) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 4228341811) (lf 9297996768450533867548) (lf 4228341811) (lf 4228341811)) (node (lf 52232641470487) (lf 945846087204503585) (lf 52232641470487) (lf 52232641470487)) (node (lf 114852675792886373586534460) (lf 7748542320551616135190) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 963865988708352046) (lf 270365) (lf 270365)) (node (lf 466977) (lf 9371765736944066543656) (lf 466977) (lf 466977)) (node (lf 990912328639266970) (lf 141300801044554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 801730900873592868) (lf 3293467) (lf 3293467)))) (node (node (node (lf 84122371432581) (lf 3473749) (lf 945863681135755332) (lf 84122371432581)) (node (lf 12617908397) (lf 8855139796094808195088) (lf 12617908397) (lf 12617908397)) (node (lf 181424653697099) (lf 9372026973210245202010) (lf 181424653697099) (lf 181424653697099)) (node (lf 1876133) (lf 9002920909869565952008) (lf 1876133) (lf 1876133))) (node (node (lf 114908697059465) (lf 3506559) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443187381) (lf 8043555118842196099096) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 909815645481811990) (lf 14027448465) (lf 14027448465)) (node (lf 1675405039931916340) (lf 945833995261329422) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1270064576834273307) (lf 783715955963707422) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 104466155454618) (lf 7379454321087469649950) (lf 104466155454618) (lf 104466155454618)) (node (lf 122609976533143) (lf 891803990382395425) (lf 122609976533143) (lf 122609976533143)) (node (lf 1056881) (lf 6567788572444494970906) (lf 1056881) (lf 1056881))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105521) (lf 7600977387255553949740) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 141303619731572) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 909817292870205476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624369291) (lf 3490145) (lf 945866979670638666) (lf 13624369291)) (node (lf 855780697969049742) (lf 6715389541134645952528) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5167996997) (lf 891801246032773128) (lf 5167996997) (lf 5167996997)) (node (lf 136354744303784) (lf 7231817309306648477710) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14295670917) (lf 837759150552727568) (lf 14295670917) (lf 14295670917)) (node (lf 12416639127) (lf 7600770212876601507868) (lf 12416639127) (lf 12416639127)) (node (lf 1089988771796639938) (lf 801725404724740122) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 17114751191) (lf 7231862349700968775702) (lf 17114751191) (lf 17114751191))) (node (node (lf 1286173) (lf 774711505823563816) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 6862999530218191224862) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1157532868319674418) (lf 14564384969) (lf 14564384969)) (node (lf 3449251) (lf 7453367395972985421850) (lf 3449251) (lf 3449251))) (node (node (lf 10846928735012546469894) (lf 954873083104755784) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 117111747289221) (lf 9371783754641110941742) (lf 117111747289221) (lf 117111747289221)) (node (lf 6375989279) (lf 6567716504954852261896) (lf 6375989279) (lf 6375989279)) (node (lf 3162419) (lf 7748515307749944885286) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1122437) (lf 3178821) (lf 7453367409167124955186) (lf 1122437)) (node (lf 101716168335497) (lf 1135024764781297750) (lf 101716168335497) (lf 101716168335497)) (node (lf 963883583378350274) (lf 8043735281518988918842) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 738665112927502344) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 9961448981879765196806) (lf 3309941) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16174686353) (lf 7896125277042280857616) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 801729253887852558) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772278959) (lf 7748380186566983991310) (lf 15772278959) (lf 15772278959))) (node (node (lf 84023517546408279848181766) (lf 918823944382414872) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8120639513) (lf 7527055294175667142684) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 747687708901818404) (lf 16443416787) (lf 16443416787)) (node (lf 68727731871803) (lf 801723205231722518) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 105014032031887) (lf 981879287706239020) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357895706) (lf 909835981346619425) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 6567788577942053109796) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122313) (lf 3359055) (lf 945853786470629426) (lf 1122313)) (node (lf 7315267629) (lf 6862873421732043227152) (lf 7315267629) (lf 7315267629)) (node (lf 114912455614601) (lf 9372026965513663807564) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925349) (lf 9002812823478508863496) (lf 1925349) (lf 1925349))) (node (node (lf 927837190414786698) (lf 3375485) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 64324987412517) (lf 6641539518842936737816) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 141296774627342) (lf 5436465229) (lf 5436465229)) (node (lf 2007283) (lf 882783600478027790) (lf 2007283) (lf 2007283))) (node (node (lf 119307280507017) (lf 927831143905607708) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840795) (lf 7600977378459460927516) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748167) (lf 90170758889508) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754468700348) (lf 945838393307840534) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1319069) (lf 1135002774548742190) (lf 1319069) (lf 1319069)) (node (lf 1564857) (lf 7527055302971760164908) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 111059332448330) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 7453367401470543560740) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110512261111941) (lf 3473751) (lf 107760327688260) (lf 110512261111941)) (node (lf 3288719375) (lf 6420178585559972954128) (lf 3288719375) (lf 3288719375)) (node (lf 113813212455051) (lf 9372081032898448162936) (lf 113813212455051) (lf 113813212455051)) (node (lf 581671) (lf 1098953084057321480) (lf 581671) (lf 581671))) (node (node (lf 936845490254913678) (lf 734172510832263184) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9002857885867424759972) (lf 8043618169236979400728) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 88520753250326) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 6051225692985136201750) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194837147) (lf 878304192522305566) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 7379472335485979164702) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 1157536166049300518) (lf 1777753) (lf 1777753)) (node (lf 2105585) (lf 7748380193164053757978) (lf 2105585) (lf 2105585))) (node (node (lf 8412526040113757855906) (lf 900822190994817082) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 9150503889449974857772) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 6124958618387998687240) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 1098968476817391652) (lf 3424553) (lf 3424553)))) (node (node (node (lf 5167751185) (lf 3424615) (lf 1098989367941038154) (lf 5167751185)) (node (lf 7583703087) (lf 7600833256674315042832) (lf 7583703087) (lf 7583703087)) (node (lf 6241755205) (lf 1157540562082611208) (lf 6241755205) (lf 6241755205)) (node (lf 68727060930637) (lf 693632415188598798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 116560313385092) (lf 963859940119330832) (lf 116560313385092) (lf 116560313385092)) (node (lf 12282388631) (lf 9150296715071022415900) (lf 12282388631) (lf 12282388631)) (node (lf 48933972369477) (lf 891801247240732698) (lf 48933972369477) (lf 48933972369477)) (node (lf 139654621708502) (lf 738672809508896790) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 14832607389) (lf 918826693899681832) (lf 14832607389) (lf 14832607389)) (node (lf 16980091053) (lf 8043600158137004769310) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 909824992068845618) (lf 16711885013) (lf 16711885013)) (node (lf 3383707) (lf 882790197547794458) (lf 3383707) (lf 3383707))) (node (node (lf 100066833784994) (lf 1144024267454660680) (lf 100066833784994) (lf 100066833784994)) (node (lf 8412634141899923931268) (lf 8043618184630142189620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070927) (lf 9002686722688942260232) (lf 14967070927) (lf 14967070927)) (node (lf 3309875) (lf 7453376409769309945894) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1613957) (lf 3293509) (lf 882803391687327794) (lf 1613957)) (node (lf 12416524453) (lf 1144046257687216240) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 9298140900131284402234) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 7231871349203642138632) (lf 2105567) (lf 2105567))) (node (node (lf 87420906365067) (lf 3408249) (lf 87420906365067) (lf 87420906365067)) (node (lf 168228903354419) (lf 5829873772398985314328) (lf 168228903354419) (lf 168228903354419)) (node (lf 122609439695047) (lf 882794047180668942) (lf 122609439695047) (lf 122609439695047)) (node (lf 131957100495022) (lf 7231925395697705566222) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 118209782161559) (lf 981874339165716504) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 6863008536317934354460) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 1157522971775352868) (lf 134705007206597) (lf 134705007206597)) (node (lf 1702429936633724986) (lf 882787997585014806) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 122606218043535) (lf 1144008874291871788) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 9150566932148176764958) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066955) (lf 945864784204152902) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 7748380198661611896868) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134925950983) (lf 3162451) (lf 7748524331441874059332) (lf 40134925950983)) (node (lf 7315365933) (lf 6420169578360718196752) (lf 7315365933) (lf 7315365933)) (node (lf 14027399365) (lf 9372026966613175435342) (lf 14027399365) (lf 14027399365)) (node (lf 1990891) (lf 882780301003620360) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 3473789) (lf 1140973577) (lf 1140973577)) (node (lf 11363716799950966136868) (lf 8855148807692109463576) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436448841) (lf 747686058896179222) (lf 5436448841) (lf 5436448841)) (node (lf 1990835) (lf 9002902898769591320590) (lf 1990835) (lf 1990835))) (node (node (lf 7969822190145161576584) (lf 963877533110681628) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 8855419025868775440412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384919) (lf 90170759004196) (lf 14564384919) (lf 14564384919)) (node (lf 14093889002893577273406) (lf 6567779565245240213530) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1368227) (lf 918833290969448500) (lf 1368227) (lf 1368227)) (node (lf 1548473) (lf 7527109346167288709164) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 1157559258746617938) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 7453376408669798318116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261243017) (lf 3490139) (lf 9002920943954426413126) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 7526983229984559317008) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8634058124478226456770) (lf 1157503178686709768) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15369576617) (lf 7231799294908138962958) (lf 15369576617) (lf 15369576617))) (node (node (lf 12147990681) (lf 756694357259911184) (lf 12147990681) (lf 12147990681)) (node (lf 34638307680295) (lf 9372080980121890029592) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1157559254720086038) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618382004) (lf 7305604289999667413014) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008776331) (lf 918841536971112478) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107765) (lf 8043555122140730982430) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 141298385125414) (lf 5973401625) (lf 5973401625)) (node (lf 3227907) (lf 7231925402294775332890) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 963872585778118714) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9298122878036193493036) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087639) (lf 7453124191697502322696) (lf 6376087639) (lf 6376087639)) (node (lf 3162411) (lf 7305712385186817523750) (lf 3162411) (lf 3162411)))) (node (node (node (lf 147339658756112) (lf 3342701) (lf 134148606820460) (lf 147339658756112)) (node (lf 3288670225) (lf 9297933711458680799248) (lf 3288670225) (lf 3288670225)) (node (lf 990906280989769924) (lf 141296371974152) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1639378441600868428) (lf 6567779558648170446862) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 30238650343447) (lf 878287699444989976) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282290327) (lf 8043537106642709839900) (lf 12282290327) (lf 12282290327)) (node (lf 64327672045637) (lf 909815645750247450) (lf 64327672045637) (lf 64327672045637)) (node (lf 139654218825910) (lf 7231871356900223533078) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 34636696870935) (lf 981877088682983464) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341807) (lf 7600896314765679738910) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 141299190431794) (lf 16711884953) (lf 16711884953)) (node (lf 3178765) (lf 9002902905366661087258) (lf 3178765) (lf 3178765))) (node (node (lf 31338833174565) (lf 981896879892283468) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 9372080995515052818484) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 7231817306008113594376) (lf 17114587351) (lf 17114587351)) (node (lf 3473717) (lf 891803993872318502) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 2617319431) (lf 3424585) (lf 9002902918560800620594) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 1144052854756982908) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 48933166964745) (lf 9372081006510169096264) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105565) (lf 747672312182259720) (lf 2105565) (lf 2105565))) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273753084066) (lf 7379400274593406222360) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 122609439694991) (lf 909815644944941070) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657395039200706640) (lf 801718806245687310) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 117659959230615) (lf 756694358065217564) (lf 117659959230615) (lf 117659959230615)) (node (lf 16711622809) (lf 7896044218846057807900) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406084) (lf 891802896977936420) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727732019261) (lf 7748524306153106620438) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 8191210140627843104910) (lf 900815593925050414) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 999920078253867210) (lf 108862456676422) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522841) (lf 7231925407792333471780) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40134926082057) (lf 3293523) (lf 7748542345840383574084) (lf 40134926082057)) (node (lf 7315234853) (lf 7600761199080276983824) (lf 7315234853) (lf 7315234853)) (node (lf 14564270217) (lf 9372081013107238862932) (lf 14564270217) (lf 14564270217)) (node (lf 1990819) (lf 7748524298456525225992) (lf 1990819) (lf 1990819))) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (node (lf 12148170917) (lf 7379472332187444281368) (lf 12148170917) (lf 12148170917)) (node (lf 7583965201) (lf 882794047717539862) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9002920913168100835342) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 1116982328255512604) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637234) (lf 9372026939125384740892) (lf 104466222637234) (lf 104466222637234)) (node (lf 14430134471) (lf 801732001794506790) (lf 14430134471) (lf 14430134471)) (node (lf 2105473) (lf 7748371185964799000602) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447624741) (lf 837769597188259894) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 9150422824656682041388) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 17247977580) (lf 14832853205) (lf 14832853205)) (node (lf 3522847) (lf 891802894360690724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294652502148) (lf 3375457) (lf 945864781586907206) (lf 900812294652502148)) (node (lf 105015105872015) (lf 6346436645261274316816) (lf 105015105872015) (lf 105015105872015)) (node (lf 8634058124478159274122) (lf 747686057956655112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16711753897) (lf 675618017618608142) (lf 16711753897) (lf 16711753897))) (node (node (lf 14295670937) (lf 783715955024183312) (lf 14295670937) (lf 14295670937)) (node (lf 101717107957927) (lf 6641539521041959993372) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505580115) (lf 738678859909857306) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712098007) (lf 9002704744784033169430) (lf 16712098007) (lf 16712098007))) (node (node (lf 981871590655615114) (lf 963859941058854942) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12685107381) (lf 7527055295275178770462) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 1157559255793827878) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 801725403315453978) (lf 3318163) (lf 3318163))) (node (node (lf 2751782919) (lf 1135009371618508858) (lf 2751782919) (lf 2751782919)) (node (lf 178126521434181) (lf 9372080991117006307372) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 639585922064695304) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867)))) (node (node (node (lf 25839664226311) (lf 3441009) (lf 25839664226311) (lf 25839664226311)) (node (lf 11879702697) (lf 7600842263873569800208) (lf 11879702697) (lf 11879702697)) (node (lf 120960038027460) (lf 693632416597884942) (lf 120960038027460) (lf 120960038027460)) (node (lf 17114734827) (lf 7748371179367729233934) (lf 17114734827) (lf 17114734827))) (node (node (lf 30238650327047) (lf 774708756306296856) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655849) (lf 7527046286976412385308) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 141297579819034) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693423836756377656) (lf 747680008763654166) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 86440483642843358226989070) (lf 810742501865848876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228309023) (lf 8855274911780210950174) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 909834887673495620) (lf 67626206978075) (lf 67626206978075)) (node (lf 3293453) (lf 9002920919765170602010) (lf 3293453) (lf 3293453))) (node (node (lf 89462576903014139050622984) (lf 963883580894396494) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 47833655336967) (lf 9371900852629469298742) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587295) (lf 9002704737087451774984) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 909818392381833254) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x301444c8bfb0abe1d2c603873f078e0ef48dc91b101be2fb41ab83090e02225c125876503761fca8d8c9cd0e921d34602874b2362301a8dccbff139a1d243a78c030e9a30143a58c07176a19c46dd91b18d7e037c5f64bff8e9e1d3444c91b8939b1d2444c89cd17fe005c88c4bff8e961d246038bff0e9e300c44c8bfb0c52187c8d8848117f946ee3a7874d2373190c33051b18cde0f5c6c351af8c922e9e00b83f291331d245d38bfd113200bc31483c9078e034c8d88a82974f18a430f91b30e921d3460291af174e0c343a58c070e7e18a430f8bff0d7a156c2db8701112e1d9442184fd236b0f5424051afa35e46d46dd86290c3e195c8d9874d0e9646de35786d2a36b1d243a68c050e96301c314861f0d7a2ffc8d9c3e3090146be314861f09021d243a58c07235e1d34602873f07aa0f8c5ff86bd0ab616dc38088970eca210c27e51b18e920f1c1de806f048e2ed28d6c1712353019c00648998e921d3c601874b180e18a430f88990cde2ff48d691a9090146be3a4874f18061d2c6038671176a1d3460283c7077a0c341848ba722262fb28d6c7490e9a30145ff874b180e1af43a78c03113219c45da83c7077a46b463986430dba092c0e38662a35b1d243a58c070e9e300c44c866f17fa18a430f91ab88761202638c55b0e0122663a4874d180a31c48d784350e9e300c8d591ad10fe1d9c3e78d9d1132158c5658057174e193c10151af861a0c3c5d380571595226663887490e9e300c8d591ad10fe1d9c44c874d180a1cfc37f51ad8e921d3c601873f0d4146ae13c827b174e015454151a98e921d3c601874b180e0f8c5fe866f087631c28d3c6af0da9469644b86fea34709ec25f86a6a3430d5c393519f916622c28cec62907920f1c069519b8d7a156c2db870109f644cc44b5199a32a0f828cbc74d0e9e198a8cac8190f9207128c9c7c7102f216c40b479f8eda1e7a8c8c2311a61463e31a86310549424e32586b32125463619890aaa317018c0b25189867e05928c3c4e1107b000441e88790eb5452e3a7874d0e92452c3495185a10220ea8c1c467046202dc536477191461dc28c0cd9d0c9e355a8bfc541107d45f6031800ca2f7161426f51798e9217ec31641538b8a054c0b85177871a055c0cf517586fa0bf41d55173850a071c10f517187561bfc89b8804a2af13248ab51418c2e1d248a0516f876a185c0cf516d82a200328b5c64507e5459e0a9800ca26b183c89a84fc8e6b183c8b38734a2d3183c86f9167a246217a8aac1af0b8a45523f9c7f3056d45961c89164917b1dbc45e90dea2cb09fc8b1c1e904cd45860d7836307120f2a8afc1af02e145761c8913f227141ee1df83af20f5456e32381d2a2b309f4123515787c611028aac5ef0c59454e1f185c708f145462df85c107e5453e22684aaa29b200c1d5514b8c6e1bba8a4c00b00ce104c2555147879a0fc2892d125075545160da81b7043d450e35786f0a28312ac3368694a27f1adc1514ad58e821d1456a513d86620a6a89dc76d10d544e60f482f8a2530e0489451378ece2262897c1af225d44d643091339166210a433c76b10ce183a898c1af0b9605c2897c5cf02e144b630984aaa25708840a1512985fa449e1d590df224b2004891c8bf11791e3e452878ea243087c0f8c1b703e1447e7e685871f8d447626f911b829220ec3d1c8930f45446632283f0a22f156c27e5115850a0d9c889c1c70481444669b8d390795443e0d890f10c4a0f2a886c89b0fe9442e1b382ce833306b40cc51098f620eac3b58808a20f05248808226a20b0cbc7ec510387120cf286bc3cd21ad209e27088270f1d44063d290ff90f21f7287ec57121e143ee15f80e8a1f3111c848d091044d43de3228640a1eb08ac11350f3836215d409b50f1836204da877c1ad071a0662876c4df21d71124874c7db1075439e0a487150f4e216c455478591261e1239cc7410bc21ce2872c6470c811fee45f87faa1c70f3c24c845e881f0f3c20750e18e82179439c4679a1b619e286fc7410e71437645987aaa1b71d1c35290d9875622044418806a1af143427450d59076229e44988a6a1a70f34214840ea1a31adc32050cf88523eca20ac00b0829433645f884aa19721ec417c8bf105d20fe1e784148ebf20fc364875f111d43263eb8871914621c2862c6472189431e3eb875310e219f2862c2cd03a91e4e43c8792a1870f1c1de80190495425e84b844aa18342fc11447578eae000284ac25304511f8684a87a28ec71d8c3f050bf8fbe1d76000875f0eb942f622590bba12208a23d0c175029202543d08783914a1e0a85cc0150019209e45288388fb7224c41347598fb607043ac87c28f931d8c3e450b7a1461f5a85ad08b106d420e0009083038942ce073800ca1630a6485484dea15f216c41f50ad90f220f2855c4e1053642a641f885b0fdd429e00a80f0a14b1f9c851c8a30f81428615782988eef228c3bb509f802e1434078509d8e9a1d2c28786d2a13721e43f650998892425e0008827212b224c3ab50938e9a1d2c16086d4a11b42341ee50918fbe20ae42d882aa11f1194224508d904a422e451880ea1131d343a4853f0ddd421e0e190858002420e3e088a30ea1206e452881aa103224c3ed507f847211a45e5507d8ce619d462247cb914a1f2a83dc1b704cd41e625d82790d49) (ReplayFast.packedGroup 6 0x19248f285a2817302ec3a4874f077a0f1c05c824b04722f7205dc7490e9e0ef41e380b9049646445ee40b9817602e43b288430e961d243a78c4d0b7a1d3462586290c3e31c424083d507c630f435e911698e32a443a78749078e0ef4038824717b9307632683f0916318a430f83c7077a019c12387b788fa1f0454840bb817608648ce41cb8d7e0c2415b40bb8e961d243a78c4d0e9a312c31483c9078e034c54987b70d7e2fd40358bdd038e46743a4874f01721d9405d81cb18791ede3a7874901721d9405d8c3d11621eac3a58c4d06ba16f439f87230e921d3c31483c70792034c549874b189a0d742de81a70c3e185c0b4806d02722a44240851d0a1a168c6db8589188d02ee3a4874f0c520f1c1e480d31526210c3a58c4d0b7a1d34625861f0d7a156c27e806d07aa02ea0e5c7490e9e18a41e383c901a62a4c0e583e30e0301b454841cb8e921d3c31483c70792034c549861f00da02ee2408a9081731d243a781a70e9a312c3cb80b915a6158c187812681731d243a780b917ea225c3a68c4b078e0f0c1de83b50176443c3fc80df19ae30f42ad8c71061a2eac02b91ba81771d243a6874f0c520f241e380bb1526034c02880530cd102ee3a4874d0e9e312c60e8c410aaa21843db874b189a16f40d3873f0e020e7418181cb02262e7c2f1860f0176061a380c8970e921d3c3a68c4b183a31042aa870098e31d243a6874f18961c0639f87f90e0130763a4874f01722fd444b874d18961cfc08b81cb06061fe406f8c71187902e640187b70f2e1d2c3a4874f189a0d740d3874d18961cfc31483c9078e1afc18491e915a647ac30085550ab6157c6208c3d183a47b408a8117173e072c1bf83ab030e01ec06780b9152547b63a78749142e286466b80dd0ea630de28e8c3681731d3c3a4862507860e7c13b80b91756061c02b8b9f022a43c28f5c7490e9e1d3462583090e96313435f88970e7e1c0261bcc37001947a618481a70ac6049a335c74d0e920bb433551e78f361f4644187d0a2871d343a49142a3cb1d343a5850b0d621b4a3ccc89b0f31478e40283aaa3c31d9444b8700a3bf191433051dd8e9e1d2431491410d311e263cc889b0f1145be61e80e517e9320632386608ff31d2c3a4874f189a1d3462586bd0d7e30f406f8bf485bb228416e876d0ff130de3a787490c52187c1e483c7077a11e4228806500ce113c62380cf02e245bc61b8a93167e2e7c042813d1901476e18786fd0256476644f91d790d21e728eac0650019474e3a7874904c61a528d0c6bf2341473e3a7874d03e619a28e3c76b03521e7409551ad8c3e0f241de91ad01d51e2e3cc889b10c51da63b4878aa37f1db442c47b5917e1ed28b5c1590019208600b916a8ea730bc3a988210c862f4a854c74d0e961d2435786ef0de21b5429082d1054e13748548296a34f1d343a491a6904320848c0c643184920863579181104246d63a6874907860ed417c86af234f152c3775181985e1d4c548874d0e96190c5e986af0daa0b3454187c12301465e3278d9ca32704b408f43ff87fe0f7a617c3cd185d1d4e3a9880f8c4a18a422091ba8ea71d343a58643234e2a44321874f0e9a198c3308417079e473c3a98d87238e1f063a7874b0e92465c8da8c4c8ea70f1c0f9864315221d343a587490c520f243a986d50da646fc15382cd09da034c3e08d31232601c40378a488ea707cc548880f054e0b343a987c1878e0ef4125919723611d4e6df8d3103861f043a987e706620a62407c6b10c6e1d343a586d709da47446da8dbf07be203c3a9883709be15e42c4858519fe369c033845ca3a311c454851cf984a2a446bb84711acd30963a6874b184947362c2918ca39716248c65193837e464c1ef51c981a62a4a8e3c2cd150547160da864b03a5470e3a6874b01b2035c36b51c18a9a1bba8dfc74d0e9646f636a91b981ca1b4a8dac67317bd46c63a587490c520f241e383bd01a6092c54a91af80de2f7a8cbc74f0e92465a8cec74f0e9a19a28cbc66f0cea2f72619c74f0e9a18a431284410cc130be28e91ae984b1acc16186d4980b10ec1f74bffa326070a5e9c74f0e9a084c3314a91878e2a443a4874b186a1d3c61783bd04962f4c338919097e3158c0954b358c520f241e3805501a52a463a6874918661d2c61a874f185e2ffc5f88c05232e071c5488bd3166a19c46dd80e50d7a30928cbc647232d30163a48bff059a2fc2548c74917fe2fc431483c9078e071c10c8bd301a601ac5484c038c8e1d3c3a682090cc52ffe323874d0e9230cc3a58c35054e1afc5ff91a71b752ffe1de83c70e921d3c617874b186a19c41238bd297f70f745f6d19303812ed63d588b30f2d2b2e3b4888095070f1c1de8242939b1d3c3a6866300ae198244cc74f0e9a1982410c74d0e921bc23f9c89d0dbb220c41046d78dba18c436b466b8d6e1bc20e5c74f0e9a1d2c3a4873f180e300c602889917f612ec2af87f3159606a418781cb176a09d433886a710fe1d9c3cc89cd0255072e3a4874d180a22643a58c07078e0ef454186bf17da090c3a7874d0396071c3354bfd8eda1f52541c7490e9a30143f98acb061e2ffc3a78c0311322fec2af84bb0e96301c39f86290c3e36ec380866f113a2ff43b48821139a46d421149cd8e921fcc565889917f600bc01d919d15051fce4e687490e9a)) (q (ReplayFast.packedGroup 6 0x1d243a58629078e0f243ea80d1152a12fc13d80150ea61cfc3538c4b085222023eac1bb0e961d243a68c4f005e312c62687d500aa014c5d68ad7061a32040d4856323ce04aa440c74b0e92287c51086290c3e22c42408b4100da30d23eac7490e962a540d58c4b18e2313401781bb0e9a313c05c873f0d4a22044438883101a1e6c3ea8c81175a015c56b830f17e13206186820498971d3c3a68c8097bb1ad4844475397ba1d3c3a686450cc21d3c3a4874b0c520f1c1e4875301a22a546258bdd0c8a1d3467c8663017212fc13d8c4f0e7e18941de91dd0d4a07a41208881180e2f7c44183030f8222748ab8c3f0ab61bfa67ccbdd078e1d4c322874f0e9a0f0c10f866298970f1c1da8c031883099c8ee4bdd8c521d4c3a7874d0c4a110464086290e961d2430f8481236230d2458c3c90c3e0ef40b888b100191d4e3a587490e9a313c62087531882313421d8c710e921d2c6258a95035600bc5ee88691afa221c40687d50f3a1d346278cf9175a015c5f88ad69afb02e4681c73f0d4933e63a587490c52187c1e383bd040a06ec240824b19af46bc61a4bdd988231c462680b90e7e2f72638c74b0e9202e41e48629078e12fc0678a94989b02e43a5874904f209ec5d680551529310662087490e9631340968ad6989b04946264c4198823136007805b189718a41e383c9019d311e25582670d3131063a587490c2e0ed41e481a117461d3c3a68669042608640288a951882321c3a5874915062f7c1198ca698831d2c3a483c7076a020c1338bea987b1adc3774c378e921d3c34c478d910a21a43c64bab8e9a1d24377480f80d62f7a3a9c30d061e2eb402b8ad681ab190c06a43f18d62427206ac75317560354007874b0e92288428e843b07e1035606a874b0e9a203c28e91b6984b036c0064c1b8d5e190c3204c198e961d2450f8a2100192fd64348bdd910a1a9206ac3cf0e9a1d2c06a87531756192428e80170da618fc0064bb5879e004c21583ee975718a45cfc61f09012cfe1e783c7077a2ca41204b3d8d5e42a427686d2965306d485c4b098b7a0d74393816915a722e43d8c8690f612a4e357864094f31acc3204803a33e200a50cc3e709011ede3db8b3d1652050457947b78f6e2e1409e8c18942f192c12547f9879e19023fac6b303720b0c151445388a60cd41978d7c8edb093434c47018eda1efa229cd0b066233a206ac45300ca0352229c61f077a0f2438081710c520f1c06780690dae113c22987648daf1b5c54847b7827e04ec5cd47ab878e0ef4123476b866a089a3b2c74f0e921a4a380c06701a91b5e3a483c7077a091c36b8a4900e229e236bc06d00de2c2206ac6290c3e11f43a940bb8856016a05cc3bd0c3e0f243a4874f01722cfc06a87530176003c0b88a17143218a4006806708f903561de861f07921d243a780b9167e02ec007870102e2285c50c800d116236ea05dc0d501761d243a780b9167e285c3a58a190e9a03843b28c370dad1d963a4874f01722cfc30f80e1238602ec50b8a190c5203948d6847c81c31d343a580e101c61b5a06ac0bb0e921d3c31483c70792034c54987010c3e31cc05b8cab01aa005c24040d58e921d3c1e4861f077a02e459f817100c6335a05dc7490e9e18a41e383c901a62a4c380861f077a02e459f8171142e28643a98c73016e32ac05d8063175600e456980d500191c063a4874f01722cfc3a58c4d0e9a312c35e86bf22dd02ee3a4874f0c520f1c1e480d3152602ec1de861f01722cfc3a98171142e1d2c6268a190e9a312c88a8bf50d7e31cc05b8cab00c6003400a824081772a443a7874900de2f7205cc7490e9e18a41e483c70172034c54987010c5202ec0e5c61f08f902e63a4874f005e1eac61e81cb15a61d2c62685bd06ba02e43a68c4b0ac61d923b3c46919f1072e05c80bb0e961d243a78c4d06ba16f40d3874d18961cfc314861f078e0ef43fc80df17ea05a43d687b10ece1dac3fa88b903961c9c0dd824b0f6d02e605d80b901e61d3c3a4861f0c2e0f241da8b9e8f5702ec05c80f30e921d3c30f861707920ed43d58b9f827206745cf813d0b4a311a3d5c7490e9a1d3c625855b0e96313435e80bb06ba16f40d3873f0c52187c0b487ad0f621d9c3b58845117213f439383d508f247423b2c1a7061e04ac5da816881771d243a787650176019c50b8a190edf003c00647658e9e1d2405d81390e9a312c1e383b5077a0f0c05c80f3221e2b4c18785630e9631341ae85bd034e1cfc0b487ab0eca469205fc017001902ee22180b901e61d3c3a4861707920ed40ce8b9f0176311c09e85dd0ede2b4c3a4874d0e9e312c18785630e9631341ae85bd034e1cfc31483c9078e05a43d587650f2e2184095860f005e02fc8e4476f8e921d3c1da8617017203cc1e4819d173e177409e874b189a0d742de81a70c52187c1de87f902d2340c3d487530ede214c2c7870f183612041a08649184902ee3a4874f0c52187c6db8c4115a61fe4681875301761202620cdb70e921d3c1da8617017203cc1e4819d173e1d2c626874d1896187c07c8c41222e31c461e5117861e158c1ae85bd034e1cfc35e816923c21eaa6dbc7490e9e0ed430b80b901e60f240ce8b9f077a04ec1a18c1a99af285c50c800c98e3138c2d147c1877a0f1c1208a910f824642421c3bd076a0d0a05dc61f0c2e) (q (ReplayFast.packedGroup 6 0x6860d681a0833b06b40ce43ed879a0fb21f9c3cd07e5139e1e984e689cb0f4c2724c998e8e41e21f5c3cd07d5104e1e7841288230f3c20844e987a613a2275c3d309d5115e1e8845688bf0f4422f41ed836e07b222cc3d108b111761e8845c854b06e415241ef836e07ba0f5c1b703d507460da81d083a706d40e941cd836a07320e7c1b5039d07560da81d4854306e4150429f83720a7a151c1b90545066e0d6819a833f06b40cf472f8e961cba396c74b0e591cae3a5872a8e531d2c3944b9f83662e7a407c3cd101d322e1b6912e900b080c1d588050f9f226c3e7480b85361fb411348018756183c89d880a8ff70eac19b87fb100131ee40083aa98e30eac406880a98cb0a6c11487eda1fe1fb262bc1890159313e253883e989b06248c54b1b80c62c6a619cbd31865312e43d87e3917e1f8a621c2d1053530fe37882f723811d6e3ad80009873193c6d04c37816e024a61ac74f0e9a18a431283c70786087c2208668909f20cc441884e984f167422f48a990f222a260fc00d01ba047205cc74f0e9602e4622870d18252866314861f143130662c5844a980b1c5c86a84e097ef06240914be98e1a1c2c85e4b1b831202ca06ac7110e1e03523cecbb715f601b453443c98472355a0b8c4430c3e0ef41e481710f3a18a423e8617076a0d0c2d28c1f17d22fdc3b38a85950a01ac58d476788861d9c2c58bf097d3307c31484430c3e11f43a5822118322fa43868c04983f110c30f86170b4a1d2c60f876717e2162c5fa4c1f8886187c30b85a50c5211f46038c049833110c3b3833517e1301e5db871117953016221861f0c2e1694314847d1a1636fc83f8239176e05045a84bf7964201ac54447678ece33fa5facbbb0e1a2f6a5f8c4691b7d2fb653e8a8d011a295a5f5c085010e2d8a5efcc29184e19c45e54bad834e0c2c0954bab850e033a5cfc4d3051e03425a0c3710e5d2b5e260914e952b13242e0862c8d4b1d1c3524a8389a2033a510c6d10b921cb2458c287048d22661ae872491031ed43ca480f8026191460248038ace17d4261862c8fc30d5c3a182690cea45d440185b68fab069c1a7813f02d11efe0c1858d237e1efa3e0c55701f2049a3c5c01522b516de3a185b70d861c9a0a1c0010fc2050a3bac6b107a6143c2744753861e158c307878b024d03563ba800f0c3e18a43a987c108f203540328c188f8303543ba874b0e92287c51083c90c3e0f1c1de8c35048e2f7c3e0807100222d048be81708eeb1d2c3a483c90c520f1c1de80d3152a1dd412387490e96335a3bac629173e1d4e3a4874b0c3e035400b8c1900c60ef41e48171168218a41e3874d0e9e1dd40698a9500d62f7c0368c35026e191431287530cc6455c88a80f08f3b18a430f847d0dad1dd6322843b0cc11d4e32288988d4f11f41f640d58ea6035409bc74f0e9a10a48ef40d58ea61d2c3a483c90c520f1c06a8a9501a200bc21a87d481ab03543ba84ed0d4e04dc6438c990e961d2400780dd01c6315c56b8b41007600e403580db97da0f7a06ac0d5026e32ac353879d0ea61d2c3a4874d189e28841e48617078e0f0c1de83b5187e1b045fb82cf0d72139c2a081a118f62e8c3ba800f01b6315c56b803b007203dc60f8bad180e103410f81e9186d1e7609b8c9901aa32ac3a587490c4a187c4588ca28eeb04dc4408ca6826f1d4c3a4874d079218941e18775086a1e7409b880f022a044c37a480f8ea61dd421a83c90e921d2c31483c701a22a541da8ba301062fac133874b0e922e8c3ba87530c520f1c1e4843501a22a540428c39081a1a9c1e186250f3a04dc091808317d603541de82eb03d20b3c5d68bf717560364541880f16812eae35387490e9603543a68c4f187e1b0469a81bd15062f7a3cec7490e9618a41e383c90ea61dd421a80d1152a10a435380d50c4a187c1e183bd15ae1e745f8851f00722fd45d682cf0cd6087a3cec74b0e921d346278ad70ac60c3c3a98775086a02e431483c70792034454a84bf04f606ac39f8bab01e61e740934bab8e921d2c31483c707921d4c3ba843501a22a5430b83b503422e8c0428c39081a2eaa5fac7490e962fdc3a98775086a18a41e383c901a22a5406a874d189e30fc36080b718e51e765fa879c8eeb1dd43eac74d0ea61d2c3a480b9183e12ec627855f07ea10844118869110a227c3a587490e9a313c05c873f0dfe0e9435247758e961d241e48629078e00bc63246a7989631340928c430d4e1d4c06a874d0e9e105c60186470852198c0f987d51956322c64c801f008a1dd43ff881907be13cc651854117551f563a587490d4e18a41e383c90faa319606880b7152931363a5874915ae1d243a58629078e0f243ea80d1152a06ac62180f30e9a313c2b1830f024e1e744348885017212fc13d8d0298871a9c3a4874b0c520f1c1e487d501a22a540d5875307ea189430b83c3076a04dc0d08ad7174600ec01c8c1f175a310c2068c39186e021463d80f722c6301a621c74b0e921d346278563061e310c07c85e3024e1e54425c8bf109614b2353c7d50ea61d2c3a4874d189e0f2431283c3189a04dc56b8563061e1a9a626cc4d0852312a626cbf10a822fc45d5c6b517552fc663280d518e61d2c3a486250c3e31bc458c51f09e630fa353c7490e9618a41e383c90faa034454a81ab02561e7443488850172) (ReplayFast.packedGroup 6 0x138206ac82b2102112c06a8226a4a3494441d52d5889a167a969c54b0de94b462c29236a59f08c485181c0a59b2b2c46252cb840e07b2964d08104514b1e198880a90bf2a443858448874b06ac42f885d0ed21e6406183a502554b1600180cf019a0a2c02f52c3a2be0da407752c18b964afe1b1915ea57b16fc2d252bb81524ad295cc01907dd4ade1b68246a56b0e5c0cf5203a40602ca959c28101a54ac600f80291bd146ee12691baa55f07440e992ad84560a9c92752ab9056111a954d19f22994a9e232925987c211242769258a54b0b440f752a3a17e089a8dfc20903dd208e12687fd85a231922c6d1bf03a90cde19b858d10461ff2854c64d0456075415384610cea42a427686c8a543008c8ae529f87a645f294ec06302c54a6e1b3827d07954a6600d915ca52f122486586a4a52b42fc112529389e61b2291cc4f307b30f6440987db088e120c91c883ea52300048459266a51f3bdc2798f00a51b44dc37e528b898a1042892d1250e6d4a263ed8448a50f0b0415052858a4220fa941c697051e02ba940c3cd165149fe0b38078a4fb0b343c5527b899a2eaa93cd1f524ef1f7c3f7911887b30f6420b84132473148491c52759076210484087f1223149ce11c8076a4e3191c10c84350cc949be26e926d882e1484209526b841207b290cd2191059310e62181f0a41b10ec9065269803a1d5a918c0212461499e23283e0a4cb0934114515d8eae48d43ed915ca4c70a6c930d09b0eb5497e84281c0a4bb07a48ad525b865e0a6a334c6890cd149662bc84e8a4af124492ac42d0821494e3e19251a102089a927c2270fda0a62926c42b0825492e2ee87bea493191421483eea48f15e427484ed23f747ec1f052458fbe490e40b882b07ba45768ae8446a4831424274523f9fce094c754523d8a16139a91dc21103d948e626e883b106e1f6c845844722ba0f6291bd0eb09c148d68fd83dca467084417181eea463006c73d522f889643a426f522d84b648ae10681eca453008c8d651af8b0e46ba913c83d09b9489627684dea4470f7403b92218f02206290fc83f0826487624184172437423422352198ec6089290bc425082148562148410a427005c1f6521183f20702907c75b09da42b426e520d8026328a625cc4b04ad482e0108de4a4131ef41d552078852104a902c2332359480e056825d01a54806190815ca3b7476c15150f7879a43da8ffc12d001e017a8fec2af052d47ee8458000853f0a9c190829ea3f315e422451f784a608928fac019215e20ac2c3844909be118427690a8a3e707cc0f751f1840e07328f7c01b0ec147b608691eb8f261d6a8f4c01b0eb9479e3ae87ef052d47963b091e1905a111a8efcacb0d49309e3268c26a3b71d8c8e8c321044d225e44b919f0e45472643187e6a38711941ee51c1816e01da8dfc2a7053146ee16881f0a36f112c2908483107d46c62c384110826120c29091af889643a444c51ad8eae000484090a3234b089c0e2889b8642226a8d1c1f303d9468600e875ca33b01dc8cdc77f0fbd45de13181eca2eb129c208517385a2456e0f881ef049a07cc8ad516fa2a2071416887c303e2458e840824d044942ae2c38899065e20ec855908105a208a412681f0a2bb105c2418410a2b71d641125157803602dc3ab877b00ed454e1579151852e42940e2514f865e202a8a4c81310ca19f289fc76322770704112913983e609340f65119865e445e14c8227054e08ac0ea50ff89e61372862c12d01d542e643388c6a15319341f9509d84ae1f943a850898c9a00641f9507f847211a433e50798906111a613c01903a92eb626e90b507c12c262348446917f161c197844b053622ce3f8882c914b15e4241844a91470a9c0e2489b854e0a8a44cc58709c1224e415844a8f7f06943df46a7879a1a9a3a9c1a90ea522363a291da91130c4c8ae4883834e2c2243cc743233521ce031914890df06e43b7486d80ce309a434c55d17591f060d487c090b71d0c44c48578e8a4682406c31322711bfe3a286fe8df71d1437d4169834e05a239bc7410e6d1cce3a087328dfb1d1437e46a18e8e1a8234fc7470d3d04ae0d4812a824f06a40934129835204a2391c7430e451c9e3a187268e4b1d0c39246a38e8e1a8a3d9c80d0f65208e43488568fff21a441147bd90d21ef23b0c7ff0ec11fc63ff87f08f031ffc3c047a790b61e9a3bfc85b0efd20ce44188328fcb220c3f2486191362182426c89b1099211644d8844903f226c40f485591662152328c8bf0ca1214e45f885290d721e444647a590f21e92432c89310e51dee449877a8ee722943b9486391462222328c86d0ca1218643786508c1f21ac307485f90ca183a42ec8630c1d2026430860e900f217c30745eb90ba17aa1d5c80907551d4640383aa80031d4400047618ec200023aac755000106060d28180830706940c14185834a06120bfc1a502fd030e0d580c2830f06940c34ad78bde2b5a510c74b14412d063a58b40975706cc5d54a8383662a0a60ec01918391e2e0da878a9b6f06e489f45b786ae16da6bec01521891f562d987d49a071d1c8d14ba7879a2e9a410c3cd104133e61e6915082a706bc0a94cd7835a45da655c31722e5329e264915299470f3488c40d38366034a066c1b3019903460d980d087df0f341f740cf8366033a22dc3d108b5)))) (q (q (ReplayFast.packedGroup 6 0x1b5c4218063001a198c330804f043d0f263a4874f09061a4c31d80a703ae02543a7874d0c3e185c1e383c30cc6198410f804f253e210c2d283c88daf187c30b859f07930ef41e38243014e075c5e980950e9e1d343a5873f0c52187c1e186630cc20f2410f89cd087611dc60f919114da2b045e58a91176e2f3c5e88bcd035612d413d8563061e17642d8837b06a220021e4c0950e9e1d341e383c30cc6198402a821e82e3018c04a874f0e9a18a431286630cc208649408440814f029c1e4874d0e9e025433181f30eda120c5e98d63180634e45f88bbd0381029e1e480950e9e1d3433086630c52185c3b684ab078e0ef405381b7180630cc59a8243079a05c403180be82e318a430f847d17a61d2c30b83bd076a0d0c2d2915f0dae301c3b38bf4814f02543a7874d0cc2198c31486170eda12ac5e98625078e0ef45e081b504322cd422083cd0032003412380a5014e018c0b843c98792300c8c8476d99260f246498bd31aae11a4649874d0e9e02543318bd31782086431486610c4a110400c81b50e9231043b68bd3044a1f7c41584491ac616142c58d53253e338a620c3b5078e31025e0cd57012a1d3c3a68661082e198c0f983c70786344410f823308762f046a24c93812a1d3c3a686630e921a643b281e90c6e1bc2635c2db052d2f4e04a8c931976364c5e98c6b0042300c692874f0e9a198c0f98da70466497a649c0950e9e1d343a48cd10d2a1a6431b8c9299a3369c65d80950e9e1d343318c0303d23494664c23322b532ee04a874f0e9a1d241e383c3076a353c65d8cd1049a4bcc253914b17ba152c3318661026e10d43b28da5199207cc10f84171b0218dc01486f105a20be40f390930f9a36a440b87be98af018c62b4cd19976353c3a787490d32129c97b4cbb878e0ed4133874f0e921a541e383b504ce1d3c3a4863723ba1a6404a874f0e9a1d24649d2e70ddd30fe3a6874925a5072e31481ca88a7305c09d8b3a812b114c04a87490c5e18c46d88c3f0e9e1a4c253874d0de20b4434a824d078e0ed4133866b1ae20cc46324c3f812a114c317874f0e921a4c31486170956474c9794c25a5fe36fa611c67118452fa609e8b5097bf1d3c3a58bde88a7114c3228c1e88a70ef41e3864704960254314861f08fa1d24317874f0d26120c3a6874b07860ed46128be91b7e444411f844717a22f3c229882497d30254314861f08fa2a44317874f0e921a54126869309062fa404a86290c3e11f41de83c704961d2c61ad19117a1309632387490c5e1d3c34984830c8a190c6dd8d351b1208fc22388252146422c0e083dd082e473a60fc46908ce361a5e0c46517f52efe175811a977b111c41587c69773428c0e14bb18e9a1d2c6188671179d2db61198dba95f7161c26f486fa26e21723dfc4f307bd1e8684d82968a83424422440958c5e4bb404a44538d7e0fa685181c4812b18bc3a787490d2a18c404a862f25e21d343a486250c2e30fa1f2c8650cf502562a080950af218bc1f28a1909060fa41de83b50f7e01ec1a1849923ba093422983c7077a091c314807b019e187c8af8afb0f4221bc67f4afb878e0ef41238cd110df08e43ce47a180461e823dfc62f0e9e1d2498687490c5e1d3c34a866b0e9a1d2431886f105a218bc1f28a1908a6150412684a10f7d025631783e51432150424183e90c621d343a4845d00ca12648ee824d25e21bc4229866b05a202544374a1980ce167422e43e58c52187c3188541089a13a41f28480812b02546328cba812b08a43ec8783004602540ba8c6519d1114e3a7874908a619ac986486f8e9a1d2431886f105a218bc2a084a123ba0934978866b0f7f319464945bb96f62db407e8ab08a8318bc3b243e98c5e1d9407984d70c6a18cc3a7874b0c52187c30b83c7077a0ed41f4854110de0cfc50c800d00ce0194227845508a645040cf80cf22b2457c36b85bb0c8e46422ddcbb717822bec5dd8b4d0b76176c385813d070e1efa50cc3e90c5e21bc0018bb109c6286422e4bb1877a0ed419f86310e9e1d343a583c7078613a42ce844d08a6190c32382cf048646445dc8bb1177a2efc5db8bc10d8219bc6dd43e98c6a18cc31884eb09ce115400683e90c6a18cc31884eb08aa0034226859d09ce18a430b83c7077a0ed460f8015001e0374071819f0496034c08f849b186a0bac1a1919108a61e72437c6350c6618c4977886f2612037c8c78c2490df4bbc2a0886ea61b4bc434a52ef8c6a18c41de83b505460a841a1811900ce4bba437c2bf10dd463e22a84e890df18bc314861f077a0ed443782eb231e0d0c2ce80672617120422e486f8c6618bc3a7862925e230d48a0806510dd4c2631a86330c620ef400b850d001a13a40a980eaa60f1c6c5e85305849a1a52981c1b70c814c061e383c3077a0ed46df82332221464611c9190a5f7004497d52ff9b6211946c652fd8a42138297dc20703a14be600f90bea5ef193c6c952f587ba422c3eb52f39b26193c6a75219a432111a978c74f0e920f1c1da826709421a4a977c3d10b3a057c27480e300194bb63a7874909321a4a975c8a90fb94ba629090fea5cf103433052e3a15e205c97152e589e6136a971c4f307be49b426d40d583821f1c06a87c2a5c320ac224404b8096034a96fd19f10114b7656587aea5b7224c3ef52d988c213b484452d78b0a) (ReplayFast.packedGroup 6 0x13c8b04223809e18b2070c04f079502561a283ad068d013e30f86b7009e187c31b874f0e921a54978874d012a198c0f48c030446038419886d71992345a36bc0e10446187c19886b71aed088e30f86370e9e1d2434a824d044608a435786b70dae1f746dd8d7721364282111c61f0c6e1d3c3a48695049a02543a6866303e61b5c119875904451b5e04a874f0e9a198420b804f0c3e18dc3a4869525e2198c0f48c03049a1d94250848325da321c690802704521f6437a881b0a42102a335c453173118a609e8b268c3f013c1e880950e9e1d2433686950c8206dc978461786621ff223bcbe517ce1c2c5f143f1a15e223a1e1c7f10531038e5ff83de81c303846d0804f0cda4bb2070c04f012a1d3c3a687490c9e358c3318c030cda34e4980925d0d29035610381ee809f013c06a861701aa038c6c683c308ee03546b183f101c2336c5e9804f012a1d3c3a687490cc6198421a81f318ee470c00f88110f9630fc8d382d10c6e4c140f34477878603540718d8d18064c0406a80950e9e1d343318c0303e62fec69c43c3812a1d3c3a684170cc10ef611c8224826f17a41c3873481c3038406a8bf117a5038602786290c3e19ac1f880e10e9e1d3461587ab17610386027813701c246040278bdd0d6e1d243a686ef0a4203546e38d8d184a36e4073c4f31759038607083bd0d5e02543a6874b01cd0ef6070801717a6307c070804f17a60ef46c4915d001e007463943bd8c3e18a423b80030e960f0c1de80150dae0b3c8c88bd10d7e2eca070c0f301c2217a30bc1371849090e5988b8b0276302a070c0e10eda090a1e3cbb715fe04ec5a843b597d22bfa1adc23921f1090e1ad80d517a62fc430f86170b4a342c314847d07e20f1c1de83b5048e0d0c1218239139a05045db49cd95b62d5c09f8b4c8edb187c1de915f01e6038442f835b87e203545e986290c3e0f1c1de8063048e11f40678bf1195e08e45a88a6d03970214041921881c3013c09b86290c3e11dc07080f30c2e0ed40ce81a100c6013c1e78bd30e962ca436b8c1f1869038e09b804e81c303cc30b83b5033a068403183f10e9e1db41ad835d01c6217c07081cb139a430c57f866f160d273606a8c2513991db60798617076a06740d080630eda072c07180e11521039e36a80e70da52a46027813707e203543a78c25166619c44e6caff0daf2cfc02740e181e6185c1da81a1033a018c070885e81c7013c5ee80d51b8e1af402780f30c2e0ed40ce81a100c6217c1e7861f078e0ef42cf89cd0fbe2a440b180e31652092c36b4a9187e20c84540c239044d27361f880d517a6205c93380171b19217e02783cf0e9a1d241e183b510bd1db60798617076a06740d08063009e0f3c3a68749078e0f0c1de876d221e003c42fc00d037206dc31f82f90de1210e3d881688edb03cc30b83b5033a068403186290c3e11f42de81670272035402783cf17a60f1c1de8b2902d2092c3d888b90e461aec35e86bf0dae1db4074800f002e034c60f8a8100d62eca3b6c04f079e0f0c1de82cf037242ca36bc6290c3e11f41f88bd3012a1d3c5d38c1f18462f22335c13708ed18961268c4287e303546df42438e9e1d2c1218bcb17b619bc5ec424384561d3c3a5907d17bd03565e980d50cd6119431286290c3e013c09b84770e96185c1e383bd04860fc45e8823317ba167c4218d2a8cd71d343a780950cc60f1c330804f086a0f0c312821f01aa04dc5e9861f0c2e0ef41da8d1d17ba19ac2cf8d831ace0cfc1218585066208cc5dd43f18c4a02541e3804f17a60354232871b0dae18a430f813708ee2a443858617077a090c5ef83f10b3d1b5e04a874f0e9a198420b866303e634d45b68bfa8c4b1b5c60180d50c52187c027813708ee02543a7874d0cc210d43318bd30e96189430b876d1b122f7438d859f0a3e360c2c28c29188a312461d86730d822f6c6558bf28edb2f4c0278137012a1d3c3a686610cc607cc20b86290c3e11dc06a8c030dae1d2c30b846510be1db46af8bdd0e36167c4218d5290bf18a430f804f026e11dc04a874f0e9a198421a8bd30e96185c6398bdd0e36167c63788438b0a30a23b6c4652386007c40888130ee61f6c022804310be1d3c3a6874b185a1db46184767861e158c3b3476d861e158c25f827b0ecf1bfc39fc6a51596227236bc04f1806424c8da914281ab1b5c6da873f0ece424c06a8d768ecf2f4c6da85850c3e185c2cf804f026e361c31484770c4a36ec28f84f3183e308239fcdb5012a1d3c3a6866303e634c439f87c72322070239fcbd30e9a1d3c04a8661009e04dc6c38585082e1d2c40b882b25c60f7c2258dbb09da120c36986370ec91b5e5ee804e87931ae415141718032074206ac0950e9a1d2c59e40b98896120c97e883e814f229c84082270cea1c52027c0d5009e029c5e9861f0c2e05c442185a50792093432780b88c730cd411440b98e9636746d08cf3066a162c60b822901721f7c33792e087931d3c3a483c909061a621e4c0a70c720f248cb46399872029a1e4cbd3014e035402781710c3e185c2d288430e96193c67983350b16305c05c86710cde43e206ac0a703ae1d3c3a486290c2e0f1c1da8c46809f029c5e9804f012a1d3c3a686630c9e07cc6ce8d211b4208cc06a404f814e075c1e380950e9e1d343a483c309061a4c31c863b0792)) (q (ReplayFast.packedGroup 6 0x188442e872d0d761b445c885b915ed090e0d1837902760f6c1a791e30f3221bc121812a95ef04ac03684fd006248d242ec379069e04ec06081ad035e0eec1e28ab51732216c39186bf0ce22dac88989cc8cd700ec09543db835a1d1c3a28b950cb62e5a121c379035a04ec43781b314b600c43b0881900762e1c15380c1035e01b412185bb17220f6c1f18d8a8b7706bc0d884ed01d9160e29484e08aff00e413b8d0b02550de60d78379167611de31083bb0e5d0de60d681af15d60de4437835108ee2ce418785630e8606bc0d98a45018206b40d186ff112a22848918c7104da09ec5898b370d0e1ccc3db447790de03046de81af036629140d68477166e19bc3388243160a15fc63a803b00722cb432f8af68aff18ac31091ab03660eec1e281b100c208641254477835e06cc52281b10cb6196457b83a580c200e463a4121824203dc66c40c1874a11dc37186e101820cd40d681b1024218841dd872f16fa305c6088bf90206333c38d870319a9030631083bb0e5e06b40d181b10afe16242c1866b212218a43a180c1027a42cc2dd8b7b0aae1c7e42e884d0a5503063a181ad036204840d981a3035e2b8451c8b17163e03dc180837f0aae14ac6678851219a1c7c3cf8c7b100e0304094466b835a06bc5c04477874a18841dd872f035a06bc23b866b1703050409f870f15e119ae0d981af164a19ac859813d147212fc25a8b230d0a2c72335c66b21212c960d681af170204f45924629835a06bc31450b3836606b452984bf096a2dfc3428b76a12306b40d781b1153a04f4558466b8b0615fc0d1866a88ef0e9431083bb0e5e0cd423b4ab5827616f45cc486f835a06bc0d88ab502762a9a335c745061e158c43786fe88ef06cc0d681a3035e06c45be8a89182e2c845678c150e8616f418785630dfe227444f8acb1892304c3428c0d0bce12d443343a58c420eec39781b3035a06bc0d887b70e8219ac8488b7d1512305c5908acf0bd216f4859827b04ee09b46098ba908ee196c32e8689182a30246068563007612f404283a4a16706bc590862107761cbc60b85bd06ba06b45be85e9070e1d040d19127035a2df42f481b1159e06cc544874103460c2c1878ba9182a196c60984bf0cbe1a9460488850ac2219a849c0c30ed21d42335c1ad035e1c44386866aa12306b40d7870b0c5318a45c1507d88d233f26e3c6b7054936fe21a91b086730ce41514dbb846207026dcc1a703560694519805315c536d62f6854c9b63069c0d580729b5317148af4da7823217e40ce45178aa6177c30745118a22145c1114da58466089a6d0c02d0ec1367617b8bde9b27104c261883e9b1b089c6c4d0b70389361e13e82409b0732ac2c4911a9b031174260845e9aef004c1f64d71847211a42a04ba78c9a14345d34d67905a112a6b1c4ed01e1357e122898697930e240ea8bc9238913fe27f8ca29aaf14fc41f4d538cda117a60ec3cd1839353e26f90d50e29351621486450cc934e610486649a6b08fc0e04d31835a06c42a5811c9a5713cc61a92e49a4b06b40d882f7023534860d981ad015934760d981ad093602b268bc64f1911344638186d49a171e648f14cff8bd20e1c0c24cf386ba1c8a674c6b30541338e1bb83aa99b71bc433f866099a31dcc3aa4bff898e2ffa65dc317062207ba657c2bf0f1532ae2c484e0992710d4208424980b2017c2688baa848b09141dc8248990f009c24291e498ef119c9114c73877e0edc1888247039931be02f80590ace13441114c4984f612fc3524789861e158c09487890185311e18786fc988b17fc0d04c43804a006c70c4c418d72310c15290ef071a067c29e8c4098871ae41c98bc1033e31062f984ea987f162426f42bd83e207bc15082a5071609fc18b82bd01c130ee2b68565082530e626e8c35a16a0f7a510c36b144130ce032849b08b530c641f86ed0d3130b633684a108b50bc617881f0985714a426e4c2989a20342612c2070022191c93581d325f6308e0f783910622013a610c64d03a5307e18a81ee98170e6c2ff819e980f170c39741c9839207b206acbdd06220352601c64b15252ffe14080a1019d2fd6208883f179f17b45e74bf388ce0f725f8c585245d2fa696f872297cf075418b81d08f031e0443b4be58022081c1b34bdf84c607c223fc5c704450d9e0e8836703a511ee23f861d08f52f7600891f097b710741ee4bcd8b0a2f325ecc5ef0bea13aa5e9c21303d92f3e2b3861e979b112c87484e0884f11d4213822297930c4c5de4bc1872604642fc81a0977f17f42ff869a977b0a141b080e0976708243334bb1996a31645c5c1b3036200445c54bad835a06c45df4b8b840e01625b6c015035e06c487d4b3f87c22cf685a84de966b0cfc0ae4b338c9e34f2598c01701d52bfe0d781b101d52a5635c84e6952300840168e1a94d717e40cd488f8bea088a42fc465088d206e34980a10d2909d6338827485af150c35a84e684032ff463882d7040109d613a86a2900702c405785f902320e4c031819c8ffb0dbc39747ab8f5601b40388a6a8f572bf40378a3a8edb0a3c06947658ace15d408f47598cae19023a7c54b107d1d3611c9273233608923a5c36b0e5d1d2631a86628e6b0e6434946d781e203ac18c90f08c5b084417281ee809f013c94d461f809e2a521e5c04f10050d1e0279154868b) (q (ReplayFast.packedGroup 6 0x6c454b80c10346183c3cf817b15c600ec0e38aef0cb6018463a41c7835a06c40d78a97061e04aa0bdc177035a06bc0d98a3303622a5c32c865d15de2b641878039025505de0d681b1035e2a5c2b0856315c619645774121806206b409b8141027e06bc23b8af106a21d0c0d98a3303622a5c06081a30c0612d425e8ae715c61a1434486590f6e2b74577837b04da0c3c8924031826e03040d981ad034606bc1dd8621212200c45708a53073a0484592830f02ee180c25f84b516fe2ddc34286890e5e1edc5ad8629070a09b41ae912482ef04dc8488121164a158c187839d035a06bc0188ae10b6606cc52981a302f61edc2ed860f0f3e05dc335824316e600e432e8b4482f70e7409b909102422c942b181ad035e00c457085b3034605ec307879f10ce227c18781b314a611dc37e86290d7a19ac0e342438f3e04aa0bdc031035a04dc2ec8b770d0a05de01881ad16fe04dc8488121164a158c18781af15c216cc0d98a53018211dc624862910fa0d748cf817d10b61af435f866f0ce22de45b38b7502f62732090c39d035a00c409b81af02ee090c09085d70bb62dec37087b6848706b40188137212215742b081c796f22dcc0d681b314a606bc570862b0c4201b48d98b7482ef06b40d98a53097e12f45bf865916e5048609b81ad035e00c457085b30366294c84881a310ce202430788b90fa644cc3cf812116fe196c32c8b4516e60c2c3354121826e06b40d7803115c216cc0d98a53212203041dd862b0c421a7413d81210d761cb4314885b0cde19c45ba89cd02ee2de40bd8b67060e19ac8d98b7282f70eec3158621078a092c2408647038e0f8c3324177835a06cc52983bb078a1b0c5b3824b0376071c5a2803906160812090c1ad0366294c0d78ae1077618846798b830e5a1b2c3668b7916ce0c1c3358af6806306cc0d78137027a28e40bb8b23097e09ec0d681210f6e00c42ee80c102f31cdc8ef88c482ef06b40d781210f6e1d0401881b3026e04f451c85dd212203040d884770e6e18a446188c7119216c46de913702ee2c9432d8659074a2bd20bbc1b3035e28e40d1830f0ac61bf44338721096a31c458e826d0d122c2a090c1b3035e04dc09e8a39018206b40908b230d0e1a1458580b1010632b2090c1af026e04f484880c1035a06c40bb8b250dc61b840908b1682ef06cc0d7813d147212fc13d87470bba42440d1856302ee06bc1dd86210b621cbc593417790ce22143524031836606bc09b813d1472424406081ad073e0e1c0bd817707060dfc3db8b0b162e1a1c3718b23164a12fc3c4803100721d7457a87cd03d2079c6b04137835a06bc1218b7d02f2304c09b838707061edc3438be2826f06bc1218b21035a2df40bc8c1308ee114c1ae85bd03622b3c09b8c150ac60c3c1ce81b3151203040d183550f6e17a439b88c71192219c63884b504da30343448be286ab06cc54481ad16fa068c343868517c6303413685e7096a20020bec8970df905e60d88243159e04dc60a839d035e2c840d98a89035a2df40d183bb0c4205e4397845282f309ec2b1830f06ba0d540be81790756475c093435586ba16f425f827b0ac60c3c40081770ea504de1ce824303622b3c0d78b2103662a240d68b7d0182068c1dd862106aa0de41858301060e2ea45fc8bef0cb61b8c60987b7097e17a41ed872d0cbe114c60485bd0ac204da1edc1b1159e06bc59081ad16fa068c35d86cf0d9a303c22985b90aba2fa21cec0c118a50de612185e506aa0de40d88acf035e2c840d98a89035a2df406081a3077618841e283ab229a478c8eb83db233e1f3c604857f175200e44348c0f073a1cb422986590b7a216c1028c13037619c41258bba8aff090c2f2835506f215fa2f2c1ad16fa06bc1c3837f0f6e1b8c5fc4355835e090c59081ad16fa0eec310835506ba2fbc2f284528aff06c456781b31512068c1d583db0cbe30221edd1d70ac219aa1cec6bb0d96114c2de872286f306cc544827704f62ea432d8c12848703040d981ad034606bc437837902760d3c52d82430c0218242ab85610ac62e4c5c38b97073a1b843db83db0afe31c413b827b169219745ca457f835a0c2c32f8b4887b7232439b439d835a06bc1ba837b16de1b8c3db4243835a0de409d81b314b60d3c43781a3035e090c5a4803904ee0c2c1ce87b707b62e543a3857f06ea2dbc3718b97061609dc01c81ad035e0eec1e2806b139a04ac125879b03761f44640457f861615fa1edc1b3035a296c0d186850d0e2e340588b63096a2fac1bb8c5121250e76437830b036606b409d8a5b069e068c3a0837b0afd090e0d68379027606cc52d886f0182068c0d783bb0c420f6c121839d06020c3c1838b6f172e2dac32d8b95097e1b8c3db86e51726178439b88c710ce2ad42f2c6cd0e59090e1bc813b035a21bc0d7824306ee0dd41bd8b6316de1edc3438b950d1a17945c381ad12c2258c37487588bcb06cc0d68a5b0bca1e6c5658c488bcb06cc0d6866b14b5090e1bc813b07b606cc0d68a5b0182068c0d783bb0c42090c136827b16c62e5432e86890d0e2e1c5c687b7097a17943978737156a42e2121c37902760f6c0d981ad14b60d3c43781a323c61e643358b870486197c5cb424386f204ec0d6824316d621bc0d98a5b03460f6c1a791e30f3219ac5c3865d172a31c442488bb0776) (ReplayFast.packedGroup 6 0x15e42308b3e89b720f426d50918c22186c2a6507d8bde4af26ded2430f8d19a6649821303da07bc37286689b4f205c8578d89a4de0f7a6bec01f0ec1357e232915c9a43117c22d85ed0b82168a68ec2cf06d203aa685c233210533de18c856b21e133ce1af875899b300ac3ae4cd586be0b3a640c58721d931d6615841d186931ce18c80ea98d71c6c38a4c53846631460e28c478cfa21943e14c458c9e3aca621c64f1cf530969308298982b107491a4c1385e6304613081f0981f0cbc119915b05a2202a604c32f162d2fe621e805c97df0e643784beb871203825f4c21303dd2f2e1c48bca886710cc2094be3865e0a62447c45f1b02223a5e5c38b03e12f2610781ee97770e5c34d4bb38be6066a5d4ce55065e39425d1c39703412e860d881af01d12c1640c88150fe221ac14b8b050d8d19a62068668973b20641f04b9b846646549334b9988021d723d0c1c30f421f12450c70111412e5e2e18728972b09349644b918e621bc25b8c7c90fe22dc25c7c2af16e12cf659e83de971b47243644b858b0e0cbc8584b818b0e11225bfc7c70fde2dc65b881c296ef20548568c2a88ef0abc26e8477106e428c84581c50cea0f825b8c1f3254a0a5a32ac6550de52dbe17682a096d7210440c84dd07fa0f7a5b3c42f08212d9619083c896c716fc2e3845c96b71d844208898808b04940224b578906324a585cb0b052d2d2621a8412968b161c84c4b41905a112259dc2af18d52ce638d867c966f1614596d26708ca2c96944881296430cc458b4b1f865e2c7693090a0962f08cc6c48da496270b4437b4b0b85a21bca582c2d10df21bca57bc7050ddd2bd62d1803095e30abc57543f187e21b1a575c3330b1242c2571d0f121e615ac2074ae18d56099a56fc0e921fa03c256ec86510252b3e24c8c92939b15e44e64ab58932116c544cbf508bd285e0158529244d2736230845c92c720f426f420185fe080245dc019215122e63a09128873b06ac1ce41c78352071a2f2c3750bc9145e2588516884f192c5e44425884a109a3a9c7450ea522360d4888c912f1ac491e4883862631ca437c1b51abd21b63a188828b63158c2d845bd8b7a33ca434c649002e14748a3485d8d7213aa42dc027188513fe21c84fe9093191c5d9484387a621b2406c5bd10b51ff61c8880c8f6f0e4c6d3479f80ca34723cdc39b18891e265c58c248edb134c3b6475f8b9a1ff23acc6b905491d4632692b88e9717445a046e9898e033a1b7c36f0da3172439746cf879e4c0a2d4c3b1077e0be22d3c5a90c22169a351c25b03e11a3617b81f08cd71adc17782a08c531acc36c460f8abe1bfa304c5c30e59180e13e82668c0309bc35245e586960bf43a845b1861e1bfa2bfc563188d12d62a5841288ef0abc3af84dc88a706b40d8811c87b71ad429f84ea873b09ec25f90d907390eae2508d52874b128422f439d84f61a8a1aac22b00fb06d46be4031835a06bc0b0803100fa0f141dd824719fa08e40d98a6914ea06cc1dd86210e5e341c3878a7680fb00c40d681af02c233f403e846120fa33dc1ce835518b611c44078cea873b1184336845c86ab019405b8c7c80fb06b40d78161006233f411c862b0c420d5403e847c8183086402c407d835a06bc0b08031018201f41bdc0650942348203ecc7d010601f494a43798b621c3c2c7435d843207421aac031035a06bc0b083bb078a091c5e58bb7077618843978d070e1e2f42183c6430e061982125c6430e06198a121c2ed03e1071e187856322e105de96e8168818306b40d781610062341c67e80c10e3634040e3867107760f14121824b16fa253c4a68b4d16b61c2c0bb8b84849706b41dd83c50e1e1c344b1896116ae2d8c5cd81778d1a05da121c1ad035e05840188d0719fa030438d8d01038e19c40d983bb078a092c387870d12c6296c4b08b57173604841218b8c849706b40d781610062341c67e80c10e3634040e3867103660eec1e28b7d129e294c4a68b4d0e1604845c28b7704871a2c0bbc6af142e1902060c1ad035e05840188d070c420eec39781c701822e645c18711069e2e8c121832d035a06cc0bb8a5c848706c40d68ab906020c3c5b886e31741048612681b3035a120c09041c7806206b40d7816103660eec310872f1a0e090c1258b99170629743888ba30d0e1a140e3812116c9092e0d6862107761cbc01881af02c2341c1218cfd0e3634041838b7d129e2534385824b17090c1e0d6870f0e1a258c4b08b9b049719fc60d424396fe2e543878b9c838f06b43428477171d05ee42183aa824302c40904137849a02aa060c1af035a030423b8af08243021c63e40c1835a06bc5758ae102c200c43878d06806306cc0d681af018204dc0188141027e28cc0908aed04f612fc0bd81c70f6e0dec0bc41c782f606bc09b8031028206cc0d6813f1466048457684bf0e8e068c1dd8621038e312444288670b621cbc57841c7835e06b40d88a970aae158c57486e115dd05ee0d78137006204fc0a081ad0c4205ec1a8834b15e21d2c56f417b806204dc0a0813f035a06bc2ed87b70bb22b9c3488add06ee06c454b85d715d21b84577830f036628cc0908aed02ef12fc13d81a321b5048609b8031027e05040d681af0242176c2ec87b70d0a2b9a090c1370062050409f8177024206b40d7847715e216c43a181b31466))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1688bdf1cf62bc475b532981e620ec42088a70fe20a6c16d932918d63fd29c7c0f3271e13cc9df538f8666162461f883b10821e8c3f893630ec1126e032849b1a424e3a9f6cfb715e2415a9f2c4f327c94fae7c98af11fe94476199858922394f3e3ad909b279d4fa693486691c8d4f9e357937527860a9c38c829921aa1c529f2c3330b1249a46ee53e3836e47561e891d4a7c313cc7fa8b4924d238829efcfbf0f12391288cc01522314a9695291ca9513019454453dd86664d8a688c6af1a214f6e0128e58a7b31d748d35117a102426c88b53d7880e1d829eac64f1e994f4e2b286f284bf0bcc12f81f0820f06940d48106a7a308cc2c284650a814f3e19793190532402c153937ca79b20f465553cb8cda2a4a9e4c40919554f1e0158760a78b16248b05393a15e1e9c9c9875ca7871abc9e0c7030da54efe79193bda6323fd2994d3291e414eee3579359a13622a414c93590e294ee641d88410f464e443b053b78cda306a9dac58920b12ee65dc8836a767093431c44338a6a10ca9d8ce4900aa3b029d7cc3f215e18929d6d0af25ad16862d08030a75708240e8534980524d229d4c33126894e9e0ba8148a74b1fc49b153a38eba18929d0c7a7215e1d749c9801d1c9d4d1e01480231d214d160149344a63300a49a346258fde1f7c3125269803a49a43ad91870f46426c98c539f88ce0f628dbc58510031d848c3882d236d118e2318800a73b119c11885409b1313cc6c452638662498a9cdc585066242f25c2c2af17092bc62798af0a663007c9b04c35a66230d29c6c02526a70cc49a94b3d8b122cf261ac4f3186a4b8257ac2cd27190d061d9862107760d0457a53998b0e3ffa9cbc1f91c014e561539086a727162419a8cab272304040a4538f893620fa9c6c51b26e94e2e011817527034e043ad514f8466453a9c4c2a726e94c5e0118175262e1d6a9c3c66d1ff94e161539150a36b0a9c8da535d894e45dc9ae865d08214e0e6878ab4a7031e4c088537f8dee1a2c41f53618eb61d749b04be597162f929bec6af26e94db624c936ca6f7437c9bcc1870e0223229bbc4830e9d4dd638186d8a6e713cc9375371854e479a9b7c51b0db54db6690883ea6d71abc38186eea6d3162c22452fb8e9e129c75d52718fbe42521b7c70303aa1b641b786d49abf00a46af4be597ca4b2c10392fb03de074c13e839119760382340cc930d0249c29b3c4a719254d961988f54984749ac10481d3184607429b1c14901fe0a6a9b0d09b0fbe44629afc01d0052386a9aec4a704c630c45ef4ab58cda2ad29adc66d0c814d6638c82a70db50d561aa8540a613191c98453578a96313a8c8c02523212e162798b84a6ab0cbc2c390ab0a4220fc24188bf237642f21e1c2af07864c425e4c2e317914d4e85f90948c4b0cbc312535186420a6a9a7c6431f354d363218f00a69700943b0534985b6479a9a3c32f268b0b6c931521f8a7e487a3f9c6ff0fe610829a1d33d234d4d061198224a32f08c42339243232d2ee60f98bb8a67f119c921533d88ca490a99dc5212673126441f4493894a124c11153378a8a129441f50e38af2438a99ac41722e94cce011875ca663105c8d8531380524c4a8eed1dd05352c9659283e0a65f1514251883e95a72b4c406532d82ce03b2995c4f326254ca616d8ff2a0c3190c8305327846644ea8c8c75d23214c9601491faa6470f941f0532188ca0f6298fc0551d3519a63348b48a63b0c14402531b804648d202acc4f094e098c5ef91771006015420853198292040c14d53178f4a052298ac39104cd44760ba911c95131e7c54453138ec24c4642088191b114c3e1f089cd09bd4c36011875d0fbe4b4a984c6431f794c160118760a60710c42998412a60308fc8ab4c338a6610ca544cc3309362a2297fcbbf0339423e2c3908ea5fb3bd48bb8e54a5ef0a3c146805ca5e711948754d67890a45546b352f19132100c22547ed865e450c3f690a0a5df0cc411452ed8c8e190c7a152e7865e4a8a972d1370b614b8e2798a16a1d7161c87592e189e62bea96fc6431efd4b761099176a5a70cbc5405221a44201e2964c23121054ae62fe819ca537105c02f528985ee456a940c4f3185549be23891faa32b33641979194a4bf10242008c38a4bb0a2c374523d80b22a0c02f522f88e248d2852d0a50531488e2508696a3e346cc03b50fb855e43ea048c783012147760a487a70fdd37be010802b1bdd475e013875d16fd474e3278f8ea39f193c7cb51c9805a008470e51b58e323142889c021222546ce05a805ca3571f7c3f786258c4a08a28d3c233232f1f1c3ef913aa32b1f7c11351918fbe47da1e1c32f0785463e7b7832f202d46363278ef6a303009c3ae517185b60a6a8b0c5290056461a6c1c3331b05369619790a10fda36923cbc8550f2d45560138760a29708cc8a1c32f044d450617b8cc8a25313cc8fd5127842643f2892c32f1047084c0f7882303d9446e294918c982b008460a51138056379a23bc4f308ed2cf62798b3c97f7016c02c841703e62fea887c529230d43f617b81eea1f71f1c0e250ef89e6036a86ccc6b053243563f888aca19b00ac2948b5aa18710742798b7796ee0f7a4b1c58712c542e62c3909687cb0f9440950b5866a4a8a859c5f3015942c614080e0a1530bb4379509385da2fa259fc45f08b6) (ReplayFast.packedGroup 6 0x5925c8c0fb17220e92231c57902c90e969a283311f7d03ee07d83a526762e441e8800d0c76118c01190e3230d2e4699d8029268a461c190857900622ad21d2c1051d16008c1d2410580520e9207dc3d1001a18ec5448b9101f61d8431d8a89020a13b427983a50c7e18d47c98fbd27124d221d2c00121461d5c840877b04624b246dd8db1044a089c15482ab04d6076c1bb8d4b1009041642083a509bd03ee290863f01e60a4c01480fb020a3e4c70c823122a63fd438186ef0de616a41ca82f9076e04cc12088fe97232e4401482db26921d848f682a71082049426e8b9589da03ba5c8c63b151218fc31a80f31f2608c41ea8b9109da13cc7fa84d726ea1c0c15381c522a21f1c16890af0de6138484885791b024c2a5c8c23d0ec6089c1988ff6970b094c6324b5b836a300a585c0151a652bd6032826309424bfc05948618f3e2182578c0111c312bae0078e1890c3019455a423b843210d433341438476050c357864319b2285c3f784ed26ea0a9c5f14143828608ec866802b0a52285c8c384f30b1241ba0a1c143036e08ec1e888610c8e1e2497193b727421f7c3f7911890c30f440a181b704764edc015852910c24b8c9e68fd290c34b8c9e28c0f20ed1bae19782990fd642048a1449ba4ca02aa0a1c23b0936050a367c4cf0ace11021d2c5790749126e32186bb005614a450b918709da16249e741438476050c97186cf219a00ac294864f1c421d8420e9187246a20742bc84610816120c9c38456828708ec866814325c6126a0a1ca1709e6003c294802b230e15e450b84ed0eb61e4c37593191d260cbc0ba81430212059c389c12501d51bae1e88065001a18ec1d246cfa5c643343278ffc8caf191c611446399122ad2194d08524210c8e1e7876e84d306d432383d126b508ee11d865726aa195c11d82690b0e30d419486430d5e0c8c27693750dd60a9c9a482cd1f390ca64308d8284d3161c61a82690c861abc381832309da4dd437582a726920ca4711801d23422bac5ad4329969210d4290866717722262191c6430e26258c014801d1b7e388a134c6cf09e213bc4308dc51b82402c01482db268a4d245ad875d06520c8c15485210a4e1f1c3e68b491c9e07e490881e704d2118c5a248618b0e0ccc9a292691b7e3882367c58709be258c41d884100521e8c3f893dd2015195e11d86cf0cae161c578930910c21abc57a84ed26ea1bac1668fbe95eb1c4c4b1801d27bd2bc62c384f325c2258c41d8841003a1e8c3f893dd27bd195e2c38657277a13cc97089631076210401487a30fe24f747fb46cf8476161c3678b8510c2190c3578af109da4dd415386eb065e49a414c8e450fd6084c5ca81ec8dd7190c3754af18b0e137c19793b921552bae29087ef16152186832833324d2390c10981ef05a2472c14d87ef0f4e4e443ae46cf8d9e4ef432bc6430d5e161c32b84ed26ea0a9c9a48ff70dd70ccc9f346578e26195a367c4f315e2195e4b180291fed0f0e27983c28ca7003c8d9449ba6323ff216cc231101508f64208819261d08ee37586cf0c8e190c24d90591b5636bc7e3906f20da0abc2798b910f8e1fbc0e281c316760a5c11e823b05fe218416c91e28937190c323862f15d6126424d883f0822195c32981ef0dda1a4a575d06515d63efa367c6eb0d9e41646d68db520de1abc98c8fff2606495c997906d0446453c98884ed26ea2bd41538c091f8d453e9828761003a4ec288ec2190f1536d62798b910fde36d47ff832f0536428416891bf1f8d36d616d925a972342bc26e85211692468472446cf8272135c1e8866d0d9e306c00481b726da4c647fb46cf8cda2e4424c86cf0937126c2798d828937135c09c866d09364184420832f1b69418624c84df09ba15e429084151aa536d63f8829b05b64c1474a4d83a632402a5c8c32f20ca13cc98c8ff71b3e19b45c88fbf27be00748fd926908c215e422e800318452e468328aeb9b4a418a375c58906661bac323864315d64fb4942917095d7190c323862f15d612646c18411107e195c29092a495d70ccc2c4932726524fac61f82db09e641848a793088dd70ccc2c486eb1b6a4474389c7030d5e0ccc2c48c3f15d620ec42082a7114e1fc4688829b0e320b445c88712a23b13b49f34db5866616246da911d250b4ebc27993e8a23b0ccc88e84f31ffa0b6c8e5829b0a421fbc5a491a11c8d44761998589187e447442087f105360b6c7fe8e8d094e313c2088521082e34aa8b8c33322e213cc9a28ffca2e34e4c2538c4f0822148420b8c389b6b0ccc82b93ed09e630fc5758841054e1fc414d878b05b608247f746eb8666162409c80f309ae0f4433686eb152600249b683d10cda2a4c149809513b21c0c9f386af0a2a16fc6da85a30be21bba375c66d271e12648b886cf8d9e104441f86eb0dce07bc32e8692a2e3126464984d7027219b424d917109e64a1416d8e93261a401a942c499250a472a8b8c333187e447442090ad0fe20a6c16d8dcf003a1d6a6c1cc9309ae04e424d83330b124e4c9f281751b06052429087a327c21fac8b85393866630fc88e88410fe20a6c16d8e7515e23a4a9c7c3330b124e3c993878904124e4c27992691c854e4e57582a70f154c9e0eb83330b124efc2798fbd27261f1c3ef87ef1156194414c8715115e4c9c2db53bf866630fc88e88410fe2)) (q (ReplayFast.packedGroup 6 0x6a40a9c8fb11f21dba085c0d50352068c0d581a50216054c51280c501322ab41108ab106c61a0496044fd96e608845ae4153834a042c06a84fd01320c540628345000601940638053028a16dc028822b025a035c06c81cd07da1de41d6815322be1df43c283d7168e1ad49204785846234623becb7904422d823bccdb7273116de5af822116e913f608580090356069413a836306e20da452e8239034a06ac5298221149e29441d383a3025a03644448a5914961b0c2db81bd05bf22d488682b684eb182c30383a7074606ac0d2915f01ae03642e785d114a2296452b8a5d0cea1b0c2db88b5221a211415b84fd037a0f5c525805714a9042e0d481ab034a042c5128a4d06da322c16f410b81aa031495b80d50136031c0328003035206945558053021605162e7847901b21a9a085c1a503522aac06a806505a22d4413a810b025a0512085c1a502162d4a13accf508d233ea0a2ccc508d23332085d1eb005636c40d481a7034a1de43be878f0f4a042c0a28521088a103c6c740d5834a0b4406a82750f22011c0288053025a035c06c81cd0f0a2d3c5aa8aa907da2d441eb8c95170e32f2554c4cd225e0ee406747858462069c0d581a519ba320c65980230f0a041a4a2c943128a00324a7c94d129e00323c8c1ab034a09d452680d5062a0b44007812d01ae03643c89165149e08845298363068a457c55485cf14ad1e460d281ab14a2293452581cd037a320c5c38cb28f0b1e443c287a32256023a554c1ab034a29642308057041629541f683d7192a094c6a0427581aa06ac0d2822b06da322c13a82df85be295a429c1ab034a2354469800c85bf06ac0d28da922be035c06c8a5b0ba2294452c8a5d056a294c1c48342856b1b0c3058607074e0e8c30281ab0e1e1c8c45788b510a6443442282b509fa0cbc1eb8c7706f103560d481ab034a289406a827586da2eac30e915e81ab06ac0d281a9144a18341d483a7074218140d1802f15564ee45588221155a45941c8828104ce2aa40eb80d501c20dc41b48ab9155e06f40ff87cf17ba3374461887f066a1cdc13a8ab7157503560d281a915560c4416f80d5155e06f466e832f1a254ee61c48363067a0a7496053b784422ab2960d2c1001e03ba9d8c0cf05021a629d7c4cd0b9e11f2946d28d11692ade3438ab6a74317443964b87804647aa5b4c3d7264d2d1e5b48b4f168e49a45c3539983da0be2147c4d3051d49a60de911e85831acc1609268a72700943ae538f86da0384142938ea7230a1495b5103829a0d8c881538f850e01628f5d1eb020d4e2632381d4a7070a7442e930b01ca05840b1806317812fae283925a8dbf06a40d381ab034a2a5c0238a328d030c445f542bd8d660af215cc2e105720a82178c26105e10926007812d049108ee1e78647036a2d24340823b0dbe19029bac6430a1e4df2898c0e9226203ba9b6c6b305454d6e32284370cc94cee2df85f104454ca67368ebb0b163b1a993d3272652161c2c49044a653412c2c5903ea64f3dbc7b485851ecd447e88f8f451e7e161479e511fa23e162c2c48fc098430064610530f9ff611c47f2530da61a40147a7858b1ff14c3698685890b0a3d32986d3991ea94c2e35c84e8a3972d8c8e553098b8211342d253038b82169297fc54305de048a971c6b705da1bda413c82702214b867a0871b1e854ae667c85a2a54b02ac95c80aea5171ae415052858ba2457a147c28f019d49a621382a2a4b71ac427451e387220a0c07051cb8aca223a8d9c5bf0aca17b41114bcf979e451a8b8c48d0b3d453e2658660a23318d426190e3898a1982338c9fd10de19c44fc5085800a03ba830c467089104c609781311c87199c6e2c661051a45126e0cd8122f2117a6dac095067e0e340af4bcf87e62f3c2744daf89e630e26d5c313043d360e31a83170636199a23fd14707de159423f4cf1847e261261bc42d2516198261ac73b0de1300e0ae85f302c52a4e0db800c9513162498b4a798f0a30da293c64314f114961189190847b0864657410589e608f207dc64f0cda0b6c0a180290886041407d84f30ec21d6c9a291fb108220643c9833108c2137c26e83df020e15e42d785270a4a12dc22e858f00ce214c678880681f7041407d9345066206ec98481b507a22a4c832483d84a646440f3822b03e6073a082c029020a2a2424c80fb037606d40a1802907a230d49a48c03054e019c976883d03aa2cfe1159190907b2a4c73843a589422cfa082c4f3107a418207dc64f0cda041407d83a48f2f4e347df40fb81f600a461a410581f619b43cb8029186a075c08244ef85b600a42774c35800630d26a5cc9318a903ee0eb864f01f522e62f088b8873b1d1c1ce4d33836e2a4a688c6431a21308e32193c298131ad45b74b918966180205dc013017503ee07d801d1722308c33683d1028630d400480670ec24c442798c08986b1264601c45f08b615e42308c0298472e441d24c0998363d0a601d187246a2f8e2908417081d2e4607d879783f20b6c00e91a1268a1f1c3e692110442079a277c75526921f2c12981e7037a464207dc14301f6019c2778f4b159e37d2277c14309de3cec5678df289df4d249a2844305520414198933b00521d6c3c9876110820b6c0a1918723da137408884f109de17742c78797025503ee07d8b9127063e4a5dcc32102e6) (q (ReplayFast.packedGroup 6 0x23d40d58a2311ee00340858a99050e033c3748a830c2a1334551840f153e067c55083f700ce05646c78445154d042e0d481a7000e23d447b81a5152e031406a800d0356288c08584d1051e033c1408a9b04422a7466b85ff021d042e0d481a7000e23d447b81a5152e031406a800d0356288c02f828b22ca2a6c1108a9d19ae185406740d5834e06a4008824507da2a62062c1a70352001c0d58a23034a2a5c04b88f511ee1dba003c0d50726001c1b481a3062203840e680c5040e052c2db82870216051427e4207833e18448af41cd801e051406a8369035206ac085839303460c440708785271e09f2085c29d2205001e0a280d5035206ac103810b036e07341b1800705be233434c42df800e07341b18458800f07341b183b9040e042c0db814501aa0e4c0d481ab000e459413e80cf0092185413a814b033d001e0a2923d0006001c3b741cd840e042c0a280d5072606a40d186a70efa052c1a382df039a038216fc393077e0c4c17182de868f05143be80d50d4e042c1c981a303120d1c1899176868f038410582590ef1042e0a280d50726108c08587870d4e1df40c483468f0f042c103814501aa06a40d5836308b22334465869984fa028c3b74459840e051434c80d48217081c0a280d5072606a40d58bc10f0e0ee41b1931504fa033c30a819f0296053c085801104e9042e0678a830dd2133422c840f07da042a3c3c0d50846081c0a283930352068c353877d01c2052c0e6c00f02a60734140878584fe0162211c207028a035416883bf076e0c4c211800f2479108e3be86a70312108a3bec00f22611a9e0a692c08847108c34cc09d012e13f60d4800f04eb054c0e6c1cd04ea0032211c1a9035628b45138a2900b206f40088d0d042a32ca16fc1a10c2a003c067805884fb28ac5148221145d081e0a280d50726068c1b68207001e4e3a103c3bf04820044441414581aa0e4c0d18315022605140a680d7068e081c1b680e1041609f43bc420781aa0e4c18a8113028a053406b83470296068c16f81ab040e237415ac00f1525081e06a80d707260c540898145029a0d1c5ee83ec828b068c06a82df07260c5408982b703561edc0cc819d0c2217cc007915f01ae03641b6836309ca0d1c0a293e317ba028c444800d11b223cc471926911b9051606a8393062a044c0ce861101ae457c1b1834706e20db406c800f0bfa17cc30a819903460b7c3bc80af00ae01940a2820707da06ac5328a7514e229b453482b514ed0fb611c82311a590d1e6db82f885bf044c18a839300a20b7c0cc80c5013a03841a283690ef10b7e0288113062a0e4c0a6816b0b6e035c3bc42b7837206dc17c427591fe088448141cd9202088448241539212242c006410f8bfa1a62085c1a9158e2b0c5628ac1157e11141fb8d8e81ab06ac0d281a90216289447d80d5021e00440a98aab050e073494d8ab3150607fe0318b28839b08640874153821e00440d281a9021623ec47c80d5039a45b45588153276d0736115810f0022220c0d581a50352042c51288fb11f203540d181cd06d216dc556822122da2ac2087c0d502d6043a0a9c15322c9043e06a810b034a06a400788fb11f245b406a810b034a06a408781511556003c0d58a2511f623e40d18ab104422ab42db831325362acc5418153a2ce462a0a8c36d0481043e0d581a50352042c512828705022aac55682211562003c06a81a50352042c47d88f922d9042e06a81a3062a003c0b6816b025a035c06c810f00a216dc0ff816f02a6042c1d88779273205440dc827507d9042e06a810f02d607fc0b7815303460c542db805301b2035c09a816d001e06941a284fd02160fb40b284cd068e02cc06741ff80a2035c00788b10399043e21180d901ae04b400783a9074e0e8c0d581a505a200bc5288a5914ba1b0c16f81bb056e1fdc3e8810f149647140ff8cd3042b00a48f5410f834a06ac16f88d511a60354007821522da4adc0878a4c85bf035c0d281ab14a2108c52e80d914b21b0c46a88d301aa05ac00782df22da043c5268609850a090216fc607074e0e8c0d581a5149609145268239037a0b7c3934423835606942118609149a035c06a816b02da003c1229391238a1cb2304c1ab034a108c46a88d301aa003c8b6810f845606ac06c81a514b2035c52888d511a604b406a800f03520b445298221149e222452581cd037a32cc429916700c6296c6418023011e1e1c3c9810f0a4213642728d268847036406b80d502d605b40078315034606940288053116207340a985b70846054408584fc8847068c18a85b700a6014409a812d001e0fb42668223084605941c49399037209d600683d1079a09d2211c6090b3621a413a410b834a054403384230f0a09d408545b7872242c2211cd77099a1a9a0a9c05300a203640b6860d0c160694017815300ce018c1478b43169e2d545ac85b708461ffc4428c988b6f0f541eb8b5104eb133423c416f850e0902085c5b707ae1df206ac10b01aa054e0d2800f128a214c1b688b081ab042c0d481a501aa035c0a940d5821603543c8831502de003c8af812d01b2214c063805307da05141e893e3001a06e41d682f882df1e4408585cb0b9e05bc13a83ed84560694023805100a607341f68785108a254c1eb895512ae00324a9c95d12b60032422c95112a600323c8c10b034a) (ReplayFast.packedGroup 6 0x114c005815f11b1002e0da860508a600c40d681b10006002c46a811b053a4e2246cc87f0d49235643f84530062211430c81b3077618ac1e283b3067a35bc69e8d3118c245f42558d69191e099c2428253016e29fa43fc77908a600c40d681af07760ecc19e887f02bd23360d981ad17c22dec0418a86917b02dc1188a6288a71de42294737948629cc0388a8e89fb06cc0d681af0e6e2fb427e8baf00d62c3a27ec083010e2e22229c84508a6227427e8d65079a35bc3028579119a06d400c917d191e2344224882d117a235428991ef18c123560d781b107c603aa45ec1b31aea08e445e8a6c919b114c44e884509fa35946b78605108a345411888cd11a311a46ba48cd8af221140d981ad0892209441687770ec601dc112824d0dba22f62bc8449105a1d8c11288250eee06cc0d681b1191e47040e58c61010e2d4405d8ad716a522762ce87fe89fb211422983d5036606b43158621036218146b7847908ce22f444e8063023a323c2a184fd1a2a08c48c188c58846318244ecd6f0af206b40d7889c917b21142bc8d6f08a606b40d78003113b05741908d711ae9114e22988451ad234945994453908a114c6b985a10af206b40d8879f023a323c29084e110821d8400d8acf18c11a9e03186a68f5706cc0d787ab16562a2c0358bc29113191c9d54883859e2e8243fc3bb0766019c19e4855835e06c42868b30908b2114229c54308a50f9e1f384e890a7461c3ae85790fde4d44018484585261ffa404c42919451ffe1a081ad035e0eec1d986e9067e1fde033815c868318641a047d1885212d2347c619036606b431584ab0d1e02aa3bcc1ad03621de239bc1b3035a1cdc3e887f700e229340468a628fef06cc0d681af146e023451947d1835a06bc037808500da2b6a39bc7cf00da1cda3e7c1b3035e29bc0388a3e8f9718640d681af0c42002c1e9859f02bd1e4630c81ad035e1884352859f0f0f018c0af4785888a461a3bec1b521c91de6177811a8e6f06b40d78b1101062b9a0f3c7d90f96079a352c619077618841d986a48dd318641dd862107660cfc2cf80308dbf06cc0d684a701591b7603180aa8b4318641dd862107661682353c1ad035e0eec1d98b348d4b0d0c2d280308d334b6c112460d843e19922d0c33d0b41182e0128023196d0ca600f83288c0f0a9c5d0460587760f14123458f802a0b345d04513836606c402d44fd87aa189c0d7862103622e8407582cd0a3d13e613180aa88b342dc8fb4423836606c45fd40b9a15e20ac05c44218a26146411143ed8372434216ec2dd0dfd0ea635b82a0874f0e3c1a143a38d664a1a1aec0150c8e0d721d0c46716490d763c58bbd03a90d1e1768cf318110cde17686a285c715bc27342df8e56301c5f5872e851f0d941a142878ad615c4273427d8d6e2dba10ac2090f15081e14580d2840b0cd41988f36839b191c1ae41798aca172411141578726047c0cd40d586d61cb2062c11f0339028e0518f71276a414a051c09b20be162c7b9409b8b0e16147bc404d87a246a2023c80910aa163a003c2d10356069c00380c5062a035404d839302260adc0ab82f9008e23440bc804d00ae003451d80a3014a018c0328803147e20fc0ce8a4307ee17cc6c78ced10ba29142c38d9482f3003c04d8393018a0c5408982b701aa055c0d58007034e0b4402388d100f61834305860707421814006805d014602940318065100628fc0ce8a430c2218542f985ff148a292486f88c1118a44cc4198487088a28f4653847914820f5426c84f8808f069c0238053013e025c00683cf07a624ac498817907ee24dc2fc856b0a9905e666082151a8d055e0d581a7000e031406a809b02ae075c1c9831502260adc3b7839300f60ea41d08605034e06ac0518063012e28dc0ce85ff1492095c3f288c521bd055e4688051013a07b20a2c3f70841043e1fb8488813706940d3800701aa1b7c0d58a3312362474087809b15cd043e08788c3000e069c0d280c51b72183430583a7074218140178145113a1bfc57790df0dc62bca0a2c6dd08420fdc86f8ae90dda2bca087c1a5034e001c06a86df0c160e9c89b815715ce051457986e3021d055e0d381a5123624740d58a330137026c0064145a26e001c0d381a5018a03546dc807b0c1a182c1d383a10c0a437c462883309120fdc57486e5021f1bfc57740d5818a001c0d381ab034a00bc06a8a331b7201441478ad915da043c57386e9050e2b6c0a287cf10fe32620a2c3a9074e08c4102410f834a069c306860b021e2bcc64c88850ffe10841fb86ed15d1043e30683a90742181435288bd10f503560628315000e181c1d483a707460e8430281a7035600bc1c98113178206843cd8199056e18542f98139001e03540a28a3b11a2290c5248a4500ae003451a815714721c440e68179021e0a0c98a81d70e6e080c5fe88c882f318341d483a10c0a05e2085d2cd0e6d03560628113072606842fe86150f36035420b80c502260e4c0d0800f178217f441f8007034e06ac5218a3f07ee017464d8007034e06ac8b28213021628da0e6ca39062a4e643bc829301be0cdc26c8a40828b014c0678bab12560a0457e800d161a08840ab8b18821f291c49e80cf175600341408b0702ae2c541108b228217094c6a340d5851e4ec2062c007018a069c0d481a5152e2f0455280d50726)))) (q (q (ReplayFast.packedGroup 6 0x68c1908031093611543c388450af2163c303871d20c220b43fb8b6d19091fde98284528e3b2db4691460796da346a2c7c1a3064200c42bc849b08aa1e1c42283c90b1e35fc1188607089211a46c24607854e0fa61f488248b1f0a9c3c386b90af2114c11881c50f8e20ac8309229193d11560d183210062163c30c86210b4a019422a832109360f2415384530e3a0cd4656802316da4b24303471d854e31f438e8b6d19bd1c761dd83c5037608c412081c509fa458c3e1458f83460c8424d875905da06b40d783210346126c0ae858f16da181c1e482a708a600a496446079a6e0cd466f45bb88a600a40158d488b1f338419a8d60893700c430c81ad035e18842d187f70b3d04163b0810481eb03d43ae42d58906425a11aca790ead068e24d87ff07760ecc19f81a3113a1a9c11a41a38936163c0d1422d84621fb20d1c6a508a60eec1d9833f006215e40d18d011b860cbc98b887f268a32a41188d5b16164f8a0d1c6a507760ecc19f8453006215e41e083bb078a0ecc2dd9345045a4c5c0d18cad1ac21e7c9f18d9f002a00ac58e9110845b0f041dd8ce1045a316c5c5800f110508b6229801d23422c743f78cdf0532005430341a388a600c49a28579036222f443f88ad262e1d0c38e822d0e2e068c3d3875d028e052407a80711599068e22981a30fbe1fbc114913d070a0b5484e449b87760ecc19f80310af2114c0d981ad1aca35ec45286a519ca0cd498b8c8f00ca1e7c6b4802b0eba1f7c24d48a5806215e40d681af0362057444e80031ade03ac23384ed1649163e3ff83bb07660cfc018857908a6163c44e86a7046a35946b788a5191d08d63028453006215e411a8d8b1b5a32b4452c467260a2d0211ac1b3035e0cc411a8c97193e119c5428bb6846b0cc422980310af218640d1862b00461d743ef87ef1156089c114913d05321c5c1168235049a22e427e88cd0a7e12aa440d1bb227921fe22980310af21dac3ef87dd0f4e426c468458f8d4a0eec1d9833f006215e4229887f1af6339419a9317191e1e7c6b4802b0eba1f7c3b5858f0462345243fc5bb10fe33ac1dd83c5048e220467e487f8b762294462887e91a34d8c3ae48c587760f142c78240914b1a942dd88a4917b1c54456c8ab115a1e9c9d2875c914b00c42bc83bb078a091c44088a5046201f469748a588a64c5c652879f232a366a440c47104722eda43fc453035a06c46c2823910162d3407b8abc8b770cbc1988d068b4308c41124453801621fc663845318f216ec15381af0362220465a8b6d002a32e44528cb10b420cbc42a829901d632fc3f784ed08ce205c1f048a5801616ec153845318f221fc6638881196a2db43534881836606b411881c50f8e1f0c4159081044e0894190824d00622294058487f8016114c1bd8c7888a722f42dd82a7001621fc65f88c508a622048fd44538016006c22948c5801606cc0d892c900363164007805900b607cc20b80e290ff22f42dd82a7001621fc42a8ccb0ec21d7442087ef09be15e40188321053232e45b688c4917b13b445e488180162202462d2c9196922760d681af00ce22740af48bd8b760a9c00588bd196a2bfc0078c5900364b2245ec1af036200540754787835a06bc3c345bb88f216ec0058cbf110311c466745bb8016220463c85bb08f232fc5d083e1001e20648f78c58910316ec23c800b197e06cc0d68ba1000602b405584831102119c2508cc69103002c1f088130fb62204661879f088e331a440c00b0c9e098c65b4845835a06bc422487f801606cc0d8801b004e316405d8cc2908b018c0ae47878b3a1de6033815e8c17210401087608a2706e48be417f910205fa23cc0171741114e5d8860a8847334402143b589da2a520e5cb6d1a51002e229803107760ecc00580c10ef20cf2060c1ad035e1e1a005c00b08a600c41908845084603046478c55190a2eb41188c8925f2089a060c3c500160f042118479043e0ecc13383b5018221fc302845300620c840d981b10396343c62e864f04a602dc68f8a61145600fc2148a7a839706cc0d681af0462089c3ef877f0a26317c1298a6316962be403681ca8a2708c430c81b3035a18ac0d880b7117a47045268a2914be023423087cf007e12ac21487aa88f3108c1da800b08a600c41908845175a34546308231044e1f7c3bf88d12381108e09080c0876b0304005887f0c0a21140d983c5076635bc64f8d23175a099c6a68253117a31a4090c0130876144a060c00b10fe18142298031064206cc3158621078a0ecc23c80c1175a099c09083b509fa120c46a84231a9a31a44628d228847119c21148d58366350c6318d1b118b094c45e44238366108c6878c5d04a602dc53e4423846243e21dac3c50782087c310862b08f2181462a8c851912327c64b823103f2119c5d24121878a0ecc0608bad04ce1884315887f08f2002c302845300620c840d981ad035e23146428c9f192e08c49ce8467084629b45d783b521f2000c0af8120918b06c40d6887f023a03041e283b3175a099c310862b08f2181430c84fd09561034007851281831884315887f08f2002c3028453006221140d981ad035e0eec1d9833d1ade359468a8c8f02be460c233823100062312005c60508a600c40d681af07760ecc0058bad067a057c0018888801706cc0d8800b00220302005c1ad035e) (ReplayFast.packedGroup 6 0x2c11140e1801603820b8c4f321d902ee1778dc6816301941d5404380c6064490140319bbe324c75c400b8682114c0d781b10176000c031837b01d613b43b08841006230ac0188171068202ec031837b016221543b0882d001611844798ca08063068c0218171016221540188d970b0a367a0d1c171068202ec031837b0ec220b4005846120f1010e058800b017606c40d78003008603aa0b8c3410176018c1bd8067016221543b08841036206bc00180eb00160f8c27684530c3218ac6d18c2b09ba3644290840e81771884005862b08fa0d040d681af240202ea060c3cd0c9234ca05dc3410f0e114c05d802b0ec221043ae87df035a06bc0af85790b062a046d940bb806215e4060404387c61042005c1710086068c26d8c9d06f6114c00586270c3232842a685290ec220b405d868f0af211e205dc1af0c0a327c24d80bb089201bc0368b028347010c0b8837b0682002c313861907760f140d987870d1e15342bc82470162114c0d180bb016e090c07c880f0dbd06ce058800b0c4e186431586050956068c0e58085017621542a640bb88a6068c05d80f9036606bc39b404382e20dec1a081ad035e0fd4018857902c20c84353804321820fd401885790d1e18140d1837b08a61d84416875d0fbe0934041808d09fa02ec07c80f710a606b40d7834107ea00c42bc81610642089c118829d0e3a35ba14ec3f5006202c41e081b3035e0eec1e283b30b0a111c0388a43081a1d4488840438d4e02c40b88855008502ee0d981b10f9621cc422404387ea00c42bc81ad035e0d040b08321036202c40d980bb06f60f041dd8c6d016e13e4456824d04a635440f881ed03e6010c20b815f0ea221a400180e9053a0b3a353c3f5006215e434781710936136c650468f8ef20d0224dcc9f0b0a32b21bdc0b108a606cc0d8802b0dd105c61a08063035a06bc0b8815e84871f2c0378242839706bc45c87cf00de01b45804171868203d42bc803100c60fd405881b3035a02b4347817111aa1a9a0b8c0f50f21030645e8340806303043b0803102e2210405881af0362005c42a8d97244a03aa0b8c0b10a42481a090c64d02e103061a080b1036606c409080bb01820dea018c1cb02420d0409c80310396461c43f41cb868200c43c380b1036606c405d879f06f611e436f88d1016e22740588453036606b40d783bb078a06c424d91870396005c0748b6d04620a741208a6701ee2932468c3410f0e1e7c0d880b1036602ec1bd8479016e02c40d9879f036202ec1bd918706821e1c24d8321036206cc058879f01760dec3038a29047236ca374c02306f602ec64e46dfa30e31b2018c03109b7215405840c180c61b7a018c1b1016206cc00586190c4e00c42a680bb0c42167c1a081ad035e1ba40af80c10c0a000c1bd8aff09da11e426d8c6d039602dc1188a7488f3461c65040318c3218842cf803107760ecc19f81b115a2114c0d68b9301ee3004018829d08f10486058812111a123d600991d491e7121422348e3854e309a46ec499242923560dc86b921ed0d061dd83b306820d0c018434181620f341a088d50c32188446685a491b3161422448d58c8a02c223cc47901610d06058885506812346229802b003a319a466c66d07d9149e0dc8526839b00440e6437b86f6114a3bcc1ad035e1de2058c6210c56120405848c58d72143c16186da917b06b40d7815e910708c48ab487380e228a2422c1b3035e06c43e58a9900de288a36ec2af2591103e439840e83471b740d147cb835e06c43e58aa08fef093419090c08f9706cc0d88ac100d628c236ec1b3035a06bc36e8ae500d6295a36ec1b3035a06bc038806f14651a962bc906088ab0a9c96443b588ce47ea1bdc01d0046315209bc58b262d03d60328c2c816302c422a81b3035a04dc3528d7f01ea1fdc64b40f58162115407a41a3836606b40d78b5115b601b45264137816211541bd8c9701eb114c01187572102089c11c8d84816311540d181b3035a04dc35287cb108a02c464f879100c6144c05680ab049a08a43ef87d7102e428c1da80f518d10ed635c8453036606c40088d23046236ec0f991ad00c200ac20b8d9107be10341da40f596da348c118921104c63532058c6a50c0a119c07a80b1088e22e441686dd0ec64992058c1b3035a120c44180c1016215e412690bb20c103d622981ad0362089c5608b5101ea1f7a45cc1b3035e2a345e3806b165d1b7635281b3035a120c87c82390dba3292422c1370c0a11542298023115a093412984fd09062114452c46723c921166a681ed03e61eac9358d228f5708c42ddd2531b75090e0d781b1153201b4560413788aa114c12188450346115409b8243114a114c1e283b309321eac64e82670056181c84985ba914b2294456c453108b008c8604243849a04dc22a81a304862114452c453114a00ac00e8d4b193922963ae87df044e220e5b682311909211622980230c0e13f2121c24d08aa12643d582530486211243fcd970f0e33ba121c2430345211622980230eba1f7c11382391aa91eae09b845508a6327401586070b762f4c68b45bb993a189c315844118aa10743d544f988a6008c668413788aa06cc0d68065026e1e7c03281b3035a08a43ef875d09f216ea3ffc23111451fde03180c1015a02ac2bc8483049a42f2303c22b2545163e00780ea88ab)) (q (ReplayFast.packedGroup 6 0x4ae31d863f001211742748635000a0fcc0db81b5069a165417f82c1116a1b7c3cc89f313ee243c4b7930d223e15740fc812a8b2b18ec004845d036a27f450986df047e447a1a6c635000a0fcc4e8868f0dbd0bfe31d800908ba0d3416086df0e4a1c3c4fb42c18c76002422e81b5047e19d488f89f683bb16540ee81b9036a0d6400280eb06320b3c1af834907720eb436686e90c6a00241608cf905fd0b062ca81dd037206d41ac800501d60c64167835f06920ee41d686cd0dd2002416085c105ff284c0b1898f13b21d0c17f806b11e10bfe0d3861d0c2216ac0db81b901a604b402882f9033a25dc4e4896104e20dd417f813b02f50b0616082390ba51a3e4ef867513a1174e16086e9000a16540dc81b506b203ac18c82cf07720a9c30e8987037206d4036847108d2236c06780f5208a403c5908fae85831ba40028595037206d41ac80eb06320b3c1af83b90c3a0b044c3898b130601b446d80d300a626141eb8517a09e0cc480942c18d9a00141ac85d30b2a06e40da80eb06320b3c1af834907720eb43c3861d0c2201ac03888eb13fa033c06980530e860b040968139027606744aa42c18c7e18ec31a82c1034e16ac00481690ef21ecc0ae8593013e062420889f12122145c4fa459583ba06e40da8359000a03ac18c82cf06be0ee436686e90c6a248449c89270b8233e4496868f0e221de42ca86de8ef306d41188f408e23001407581b90ef21e7c38889288ef3413c19990128e2324b43bc80530e211de630e80d30e2301bc46741dd801206e40da8359000a03ac18c82cf06be15e40b186cd0ba60ee41d686e90c221de43d681dd1316282c4ea813f0e1e21120eec319037206d4167835f0c7e1b342bc835909d21ba40ee899513be04fc429884509b21c4450786e1143d077618c81b9036a0b3c1af863f0af20d6427483b9075a1ba43088005036e00243e5898310aa04f44a7819d033e04b4089821f137e25ac058930d03b207748604855836a211438592e113c21bec370871b13ae13647c147cb8c7e15e42748005036e04fc3e5870f10a63d542798f6f101211d43e7c64f01451eb6004857902c618fc274800501d606dc0da8921128224cc493870f108a050448d819d025a045410f8935123e13648028fcd03f2392a3bcc009037206d41ac800501d60c64167835f0af2058c36687790f5a24fc4a086bd12651eb61ac86cd06be1e4431f857909d21ba409f87d50f5a44dc3e789951436282c2ad88450e22287c42984d9141e1bb44e583030dfd214e0dc847e908b06d47c582331e891f3e0da870f1f163d14119898b0d7a264a3c8c9df13ba1af44ea4779801206e40da8359000a03ac18c82cf06be15e40b186cd07720eb437486110ef21e443e58983001218ec2bc845f0c3a1284067806b11cd1f2e0dc813f1f1a0cc47b04791836a24844a089270e1e41dc11f8fd28ef300242bc81630c7e13a400280eb036a447c3c8877912422504493870f046641da3bcc005001204f409f894f033a045408987788f233dfc7c285851f191de64ef89dd13aa275c4df84d9060621e237dc2331f111b361ac8005037206d41b585d10d9a31cc16746cd8b8618ec00485cd08ba18fc1ac84e90ba21ba435d86cd0ef21e4437d815f071a058a37dc1b9036a025437d479f92660f5c49647918c7e0d642e184e90b9a1ba41b585d10d761b340dc81b50ef218ec004845d067e058c37dd11f0df608c449046fb8462262c4c989830ab61f543d691370df51e1e03889d08ef3263c4fb807112711d4e035806d130d1cde31d86968dd306d41224359836a1ba412283588e3b00bc09446e98c3a1844210435986b2172c49085c7130e01b446d86e90b7e263c00481b70e3a119c2228fe913122ffc4be82531d56027c4a1815f027a3daa38ec1b50c7600245b185c70dd20d644c386a70b7e263c27682a70b5606dc0dc8ffb204a410423681c50f8e1f14857909b10d6146c835850901be2cec83388ff0d8e1d4c2eb84dc8dd30d642e489950b8e261c004863b16c61874308851b084211c423490430e3641121acc0090b96171c2df85c90c762d8c30e86110b561084284823906b224b436fc1b504621a9e7d984671f850d660da83590d4e01c44fb82311f923f0c2c3858515a605a2353c07113f91a3e4a0867512590c3618686fe8d0309bc671465784f6030a315c0170a1a114a313c6ed0d3518860db83d30d6a0bdc2a182d7023e048c27580dd22d5187e40c87c91026420430cc231227518160c4811c82b74bfc2a180bb02b621722dbc5852739160e0af8363067d14462f985f910b913f617b854b107e104c0f881ef0cbe1a4437a44f9825a0472107d06b055e3f0a105c20b041e038226dc4c1086e0fba24dc5f507de1304212449389ce41f42754223802a088a23fcf8706623d7223ec9c3138a003223cc4851799114e22984e68583278c4f286408017002c16042bd80160af2229c00b179d109e00585b6884b002c23f4421801610820bcc00b02f1103e00591e2881b002c8e543e3801637021e5c00b111d0f16005933a8783002c8d943bb80161a021aec00b06b90ece00586568757002c249437b80162ad21a0c00b0a210a760058bf48487002c63742238016109a0e5c00b177906ce0058424809f002c02741b18016187a0d7c00b079506b600591788347) (q (ReplayFast.packedGroup 6 0xc7c2bb90f0871b0e340d048ad822622762ff819c911f171c26481a2821f177c0874657897e195a43fc23104723eea43ec56b034521e635a853b09d50bae1af838b01c10af617582bc90e7426c85688a90532137c36187149007129c4018c4e90db0a9c5ca4857847241fc3878226840f131c10348558c7e1bda422c5730986068a3c3c7b1034500fe01f8787119520d631d873b0d2509d6002800904e920362a2883e86af0d2c1ab89de8fab18d435486648f9718ec35486968f6718ec35486928f63131433247ad89a61a4a3d3c63b0d251e7e01d896c8f0f00f44864779939226f414a89d8807f00e401f88e88e4f37c46f5834d1bc115762ae856113cd1c960db83311c451c462ca81a28d9b26241fb898c81fb03f44e380f712bd03f607c80fd12951afe494893507ee24ba184c6c106121bf235ec2332431160e00481b9012a0e2c2c146a18c761a6a34fcae10d2510c621881a28c2318fc308468f8c7e140c273468184fe099a308c56d0ace139a2e9c4910345172e21681a28b2b18fc29c883f0bde13aa28bc23125290d66002800913b204f44a743518c6a13248a742858c6a15d418e8dc4833f0a148a2415782ae067a0fac365067d04ae31d812b00122d8c27681f50c3a18440db81b506a23e647e184210a121a9c7d98fc90c9e0f647dd435182561464374863b001204ac5b185c703ea06d411c898708e211a47d741f78736150c0ce412b82560014340812b000a07dc07842b1837206d415841f78c7e18d40fa8005001218ec0dc81b50b9e17141f9845d09d207dc7d88f9f1f5e05b479c832f0b0e27dc6b886a683ef07dc1a8863f0b8a13a431d80090b9e117431a800507e604ac36d81f5036a05b47e48fcf1e821a9c87543518c7600242e285cf08ba07d40da8fc283ef18fc2e284e90c7600242e7845d0c6a04ac36d81f5036a07dc7e28fc109e611c44f941f78c7e171427486350b9e04ac36d81f703ea06d423289fd13ee27cc3618fcb02da161c7a141f783ea04ac31f80090c7606d40fb83510b9e171422e89bd09d205b488f4351825607dc28b42b1840a06e40da8fab065e3d120fbc12b0b9624942e3835883eb04ac0da81f50ba604ac002835103ea08cc0fb82af025618fc0028635001218ec0da824510de0ac44ca866f1322165434783f30db611c4821845d0b8a03c2347c86f08e206d412285cb124218ec0048b630ea6236c3b6880f0a36410a2cac59503e90ac609580050d1d07de095800503ee0ac4347c5c90d03174407845d3848a08cc4bf43518b9e0d422d5c2890d2d165611f846910dd0d362c5831b866a2762158c1f50256001431a80090c7606e415880f10b9e171437483f308ba0c6c2348471201d0c6e119898685630ac42df85cb0b8e18ec0048b6303ea187430881b90a361084284834d0e3627f45098595204608cc2c489951eb60c6c0b1459588ca1614808434d83724054813902d08ca16144fb42b1856206e428d903285630acc15881f50b96171c31d800916c613b430e86110b5606e42108509205e06e481481b9202e08cc23292f324ce4c8c49688130e8e069c0b490810f62089c3408224828f1f7c3d3814683eb07d42e7863b0012171422e863f0b9613a431a800507e604ac2e886db036a07dc0b68245069a0abc10790711f1208c42c3898e83ef04ac0da82450d1d07d6095800501e207d40fb85c70ba507de0fb812b0c7e18d49b7812b0c3a1844004863b036a145c5b185c708420d34157820f209a08c4233886e869b06e4118817d10dd0cb631a866086370d8435e41f583ea04ac2d58925063607dc4a0865b0cba24fc494855f0612215c35f928c863704ac49281f712820d5c49d81f50b56002431d81b90a2e2d8c2e3892d063612e41dc83b7228a203c34f887d233e1c9c157817c863704ac49281f7128200140dc80f10a3616fc49c86bd124e1c3c81882af20ed07d6095800503ea172407841f7800a172409580f083eb04ac2ca85bf063607d435e83610d1d07d618d85950b7e171c31d800916c60d3419681f503ee06f437489951242261c4c781a70d42263c4ca81b9132e1c2c04a903102720abc43646a186ae1d0c2d586a113221a1c342897d1312094c12885d9095e11146388835090d1a861ab81b909721a8486d887d04a2467c4be87270d220abc4c4844520491af600481b91b690cb611886e912cd0c6e2ca85bf069a04ac00481b902c60cb44b4897b123e25ac4bb813f0e1e3d8c157831a865b04ac0fa81f70dd21a3c0de832d13051a3e118897e865b00242df81630b560d2c19682af065e0cc428d8f8c865b00240b181b9065a1a3c3a186bd12721c3c3928d7925511af63a181a7229a467c86e880d066a05a2347c1b91282284c0d3813f0faa339c884432d86560cb47b1433d886a12d218dc1b9036a0c6c09c832f046225ac4b38361067a0ec412045d382560d664db80710dd225fa1a6c34d0dd20d622cac12b0a2f00140784359825606dc0dc823112fe0abc7ee43518b8e03c21a6c12b000a06dc803851b01e10c6e4bd886d123d0bfe08d812d01a50b0600481b906be36d20eec1b90a2d05f68098467204904ae36683590c7e18d49e086cd0dd20d642d581b9036a07741b485cf0b8a05b406b82cf075e0bec18d8317067a04ac4ca898f11fe262c4c189930e1e15741a886bd02f9) (ReplayFast.packedGroup 6 0x2ade00280ea956b18d433348cf8ada199a038c8cf00e2261a559c635036e18ec34a8693092a0e5c261826704fe1992093c30f024d2486366898480e3233c0388920925b3af42338eaa919f233c0358ab2919f233c037892c956701c447549958c6a1992339c673132901c63a9807111b501460db81b50516014410f41458aa6051249dc63f127526564c8866f13292ac618e8a8a9557134c5554aaf836a23bc46d88ed11d20fdc43f4aad8d5218d4331866104fe130c3e54aab8c76131c554809d0d2d2aa60db863b098e2a6434b4aa7805e0e8a552c495001218ec05784d30d2d032624a800904ba03240574aa38d5218d40db81b50cc6198421e821e923f06dc00481b504fe087c48f826691a72a8c4a3808711a52a8e046808511bd2a8677d84851ca52a7e00284d3099e017254ec0090156131c0594a9b89961a5a54cc28104cd2a5e3838a8f800a06e40da87098ade1c2449a4907920e03f447c4a8d928e03e44814285850a199a545c6350cce133c3a44a878012031c0554a858c7e18d40dc81b506d246e41674a158aa216b43a3871e9097212c40346738ce619d450a4a7f898e017253ec1b9036a33521acc495034504ee1ac813f02762582027c38b009d241e0b9852101fa040c48347338bd24de4399484d8e8212de2f484b68e7317042f681a28ac7213439c41278b62158c8ec812694f708e48e04a79971a0a6253bc0170a1a1ae422940618876483488e821900c129d635c882d0ec62094851823323491a8e60482ed0d4527161e781b905de1adc4e2864093c71d8440e882d13c62daa179c2f305ca0382494c92909cd29ce007929e94870b0c9b688bd0a1e1dd40768a430b8a4afa538c2391d0129be422841294db205c8578d8894a71ad427541478ed60cd40a3406181be018231ec3d11df63bfc1e68ef707a63bf41e78ef90c7a294c92f92908c7b0f3477b8eff07a23bec31e83d31dfa18cc9be84ed166e3c0a534c4f314cd18f61e98efd079a3bdc1e78ef90c7a294c533d25f0ec22daa31ec63d059a3b8a31ec2a7079a3bdc1e88efb0c7a18cc3818a6709da1b4c38c8eff08ca314a533ceff079a3bdc15383d117363bea532c46702e1298e16690a694c32c2423480b7127320943bb9272892f00843ae41b3892e122c00b8421127206cc1f94a37885228da52fc12d14a929763bb908b00f20f840b38d6294b708fc23491c094b3184c30d92d494af115c22d80670b452956001805a8ab31f3c98644b7896e16d42ac4a53a51e3bf239cc3810e712136426852a8ab71d042ad4a518b9a1cba01ac03504da01fc0614a4f8c2a188c2a64a4d88e6068a06ec2f701ba047a525c7030c5e0c1c333828d043d292694586a38d461d62523c9250c56005c31f804c9477122c90b46a386be2f2c3518a3a948b19143154a4389c605540764a41a11a112251fc0170c9a0afc4bd82a0947b19b457a4a3b9976038251cc4c309a202b22a4c6af0e061bcc29b8549034528de322841309361042212c6450849256e322895a87cf192428586b107d60f9c8a34a35883a0084205844b0a4215e41ef84ed09c928ce096811a8b33166443c4a31855e479a517c0190765174e25185d2945b13349624a2b80060dea514c06706f5289e31a895a8b930b0c33542cb8d5e190c38183070de2134c1cd81a301c20b2c2e44a25858633a20f3c25303ce4252511c2bf1b6d287e2a59338943714bc0d14a13866a31aa13ec2c304f9282e381851e93fb161c41590af25e1098613081ea93ef17b42d249f58662493a4f9c623225923ee10988fa93cf17cc95a4091803602dc048875493cb05cc290812293c7102c26c844a866f1adc15c827d05da0cdc15282eb03e1272e29f84eb09ce271e41f8d930bde16fc61d81a2938b18dc9bf4997827a05a2485c05312150eee1af83ba931f17bc26081a2884b17d4212498b8c8a1b560098b49241a2ed464985650b8e17d426d81a28b931c0c357937d0b921b524bdc38903aa074c18981ca92df15bc9e948fb83da0f3421d8013101e01742668a93013223ea4b4c3ad0772099a4aec471047219f24add207242a10a42fa893892af1ad427484e70b2214c40d149538d66192436d81b9079a005c9b680f106ca45b4942494388e22f6a4a0c2af04624542401c27f043e0ebc133476d894e200c3b68c30927f308402f80df1839213642688c2927b02dc234874c92771c1c17386f29273005c1f791470982108204bc12d09d613e404b85f302ad24de3e381c2926b3474077438d82be0e340b149338af22c92498c3b9077e0b3a0a5c00f025a03ac077816b02960b3c188811a925f0cc43d549258c62167449284ea8b27164c920492ba58603aa494ccf701d52496318862f0b3a019c20684e8923f031c056461d8bde12ac30e859e923b2174206930a9237056c62092fe92170a04614489d873622723cac7950f6a060a258c1130341043e258810e92130c7410f490589664a5a244c4b31722432c244490186fe179c0c348fb8502033a282c505104123de3278f5490af08e40e287c70f8620ac840886510ae112246ac4f309ba2f8c1ef48d18ace068a3c6c38903950e8e624878d0cad002e00583a2917b1ac428784e68ab315641eb9134917310e465148b58e0a068a2adc5e122d104a607b830102510c262ad83088e3f13642eb871e863f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x305a588c5971621164624c85970b22068c297883e94af12643368be308ae116c99c85ed14ae16fc2e2857900ce28ac46e904720963da411c8335044e1f744548c6b209203c415382c30dd640425f1c461093221841bd88dd00ce411c754904b1ed208e419a82270fbe1dfc53d8c931c692f8624c866d08224ce429c84e3111e115a084c1090e2714fc99c45c7a31e0a7619a83311ead0426515849910c22f845f1829d1aa6019c20893390992148446e8f691d52412c240817500460cd42e785c70472089c3ec878f0e2604225f2c33115ad0a7624c829d17c72f8424c866d10c2116c22b80670af223747b48ea9209605d419a8239220d2f8646e904697bb068c24085ed08ad2f6e91083dc979f08e41188fce95c74bd41de431986322b8a0e1c1f9038504fe82f84991926392c09f907292334b3c3eb413f846204fc3ef87d7214621c40e081f312322eac33d904b0d3a35145ed4919827e1f7c2388469209641a446e8bda827f2f741188225049a04fc3e38918827f08c41138321044a09343bf882b00f247040b38ec712322f8483484490af204fc5e74919846224625f0c225049a1f0c432867b0d3a19b49114bdd88d241a45f087c723d22f725f0c231044a093448cc9190382468c8024bdd9d8e21845edc49720bd2f3e94e8f868b5745642d58246978f1f7c3eb877f10e201dc5e1c3a30cf52f0611887c9227d2ef62149174976f08c42338bab0b412ed6119846518a22ebc15391db10ed2ec657e91b518452ebe232867c975b0f848cc8813054e42048e883c897571f7c3eb877f102e428c03b83dd007a07025d2c1c523321f1c276882b23f24c2a5d0c5690cc12e6e11582a713e92e5603280f5016212842e08b1b0166065c2d14b938cda149a5c8cfa31e7a3f040a18eea971b3fb42c28fe697173df479490250286419a5b1cb630ada068a1f8c4f307e243fa2c7c12d0b1d2e2691680e0868f0d1c27183a725c52a4e4b4869695070a2c02d4375801e0dd233fc4f3262518ce0f781f3210d141e31980111525026628381a280b3000c02f805901320a045414501a4ce11948a443c58d6a139c27583d30c86306c9b587030a0219fc1e2843d0cc1254e161895286730aec19c4b878eb24e0c1e44b7b924a2332088c1750a5204425bcc2af16410dd631a863322f90b76363837506060b7227ac4f508360f7a5bac7430e8a1b125b9c9e307ae2daa1fdc81710561d741ee83fb088d18663e387df0c311a9635284e896df119c6de8dba96db42940e24b4b8002428c5a54b6183e648f25afc7570ec21f6c5aec819254d2d662fc811503391ce62b5873896ab154c2ad4b53862e0baa5a8c06301652d3e1988e9e83d30c4c0f44b4d8ace1532105c20b03d92d2e28b91391b752d1e3238fba96873bb479f93171cfd2206010802d1c05127e24f81a28173161405c87df0fde22049774b2f885645d2595cb2f00522caa597cb2f1ca6007c6e44b2f804a008c5974b418052009472d4b3594d6066c2fe883e96670c7460f4b31966240bc2c590229663161c2c49028965f006c6f24b2b804600746e74b2986e24e82592c0231ce12c8e16891e6963311846404b158032193406f82c521e6451a494c92901e12c462c881a2961f152c3a784f9025a2c362fe815696171aac3314b078ada0f12085c10b1a0507a613f81e9043d2c0e17b812294f30cc438d8a78955b0054323878d857e288c65783a90f1a0752220c7030c86092c33384cf08812a8e00b850d194524fe009893e8b5b15442d649978c5e336a399c3870e65079e01281e68ac717842b140438c2a010a26dcaad1545109626d84248b6716cc4cb49538a3a254a0fbc5ff03ed29661e893ca90fb0e1c43e498f94b2263a01ac4bd006912c61c984b0915b0e4c45644db8c8a136a111c2cd044523361e888cc960317bc9844aff80222f9257ec64326f91e36189878c93971ad44e5498f8b82263a447c56d111d0dae38186af0c861b4c1b5937c817f0f3405f4af9a3aa0f4400692c500b51fee11987c70fbe07040e28227044a0c1413582af05660ddc3fd4ae98dee1bc48488a4f0bf22b562b481a293e313440664919847e4842489c4690b0a4262486c3970722046a47cc6350d12198225bcae911f224344898ad5123212dc487495593e2255404288ea95eb12144f84ae1836e2b823d8c6350f612b861c58ae094e308c45384af38c761a5c26988d295df10741d14aed865e4302574c1a5035223e2567cacf03451a060db86808f5b12543d68ad28d030e2c3404ae78ad615940754ae595a2016a107c63f0c6a06e40da86730c5605f4353820f055e119c8264aa988e21d3254fc00500ba2a7c063c0c715512b6e262832c90fb17a40c341c78e8a071a121c05d0486131c43e4ad98ace13440d14ad785b62e12569c0ad09520d62299c5330345234e469895911da020c4d1494d929a239c041899c95a3068c2b580cf019a0a2c1214a99836e2a62567c56501dd2b3631a8d831c85183631a81b7036a1c1c3064ac7834615a43334ac580b62b0e31a8e42958310f40d14abf8dca2ad255ec63b113a2eec0ce4abb8c6a3712062c39b0aee1b8c0624ab98c6a264a465c1ab1195264e3428660919706a446548fd800a15bc075479f935a277411089928e3f002431d825d250516b62d6871e807f00fc46b879f11f9) (ReplayFast.packedGroup 6 0x2c9c1a68f58964f18fc27485650256174a592c42d15c628a42e583ab0372025451389d90c3e12440dc83ab1452289c2168ae302562c942e5809513b2138430f4b258b9606e404a842d15c6276430f8b25011304ac0444b25885a2b8c51485cb075606e404a863f0bea13ac51389d915d3128c30f4ae3825617bc2d24a298b9604ac0dc9019145216542d28b3c8b9706dc0dc8b27085a04ac31f85cb092617d42d28b248b97169c5928a28885b172c2d38a291686193c2164a298b4e06e404a8f5b15d22cc44ec442d875606e404a812b144e276430f8411107e10b427045cb875606e404a863f145213a45718b3d0b96274c4ec858b088a3d644e88595111e10422e5c63f09d613a42b2812b0372187c2ca85cb08212d0e1d581b9012a06dc1a68f46967b06e41ed9018964f193c7ec4ae394522b8c5748b25875606e404a81b7069a255a574c3ab03720cd47ad4ae3945206e404a89d90c9e0eac0db81b91fb2162c7a34a29825616942f885ed0b2a0eac0dc8095145228444eb870d141e4dac5154a57837202544ef89ed07ee187a514c3ab037202549b58a2b149a295c51489de94af06e404a83ab149a100c80f871b203929364e98a070e1a2812515c12b0e5128a6201861e944f16142c58f5c943f193c30f49578c9e3d1a1d5c1b90756405c50f80050c6a0fbc0dc8957036e3f840da8fab065210ec7184a1f83720eac80b81b71fc206d47d58461144e408401687570ef6420450f8ea304a64d048184a1f836e06e47f08f630756405c513902112ae18fc0028635001201dc05a862b1b4220b450f80b1094242cc95c4a1f837240a45988448875706d40dc8fab12ae06dc7f08005065238c450f83ab0867000484182a714b90eae0db81b91fc204ac012802d00523a8c8108f0f08660eac6494a1f837211c481849f18d6a1036274840d14a5255e0da82311f5524ce4998331065e3e2a499d031066a3d7a451c5850852005c1f788619012210e23084ed089243a48bd4831a40e485440fc52109062f32288c51125791e8e2a58122899f133c0d1479d8d6a255c2cb84e88da30d94368449f86660a62247c48f093d1c4e26980ae85b30b4416c46e78cda116c22e848d1621012614584cd0092034a31cc81f1061187e30f832f066a408230fcf5906623de2272c50d09c9164604f805a8a6b08e41188fc88a6708cc2dd44e18a8a14ca24cc47514990a0619a863922024e9a025d17d00c62c6c05682810095115e29a81a288630b5c2a184ed1266294a1e3c82d16b90c663cd8ae8827b1ad431540899b2610c42094031943e04243368499006204f46a980672672148446e845708c2218418c80891cce3dac11c9157192637da18cceaf209e08e48ab8c931c7504f624c8c931452042426b93390bda168c2df85c51456126409e413f9daa008c733413d81e20c640754031945219b424c8109267200c420884170a4221841e8813d1a56461c2708841027e2d6c5928ede827f0f1c7288e61178204fa1e3c023004a3b3c5e08ed0827b1264336857908ae1264336810909ae4ce4690846100620024290886107a2039c09e8c93183637fc7a18e7126023e2209fc0230052398a09ec1092672148423080e7093200c4208841710c204fc09e92351ca23b7c012864b15fe3b4209fc4990822118420b8a2b10c20ecc2c8413d81ce48d401180291ce2398c3258afe8113162409e40318212126433693390822105c2908a2b10c200c404485790b12115c23080e7078e04fc33683d116b50f1e72f8ecd0286002c75140898062126433681092672104420b85211456218409e80891cbe050c7518d2b00163b3209fd31b1e65022608484990cda0f4420884171a562d6c7998143271640cc16882bf075100c608484d7093219b4430803108ae2ecc99c85ed0b4619b422b85790a4204f42e284e1048a21043b08089064204fc7658a7108e20f1a09fc023004a3bcc5e08f02811321043b0883b21021e8c0a48229044e0224538413d866a32ac602883b0e6242049d9869a8063042424c866d10c20fd41e88461027a04ac2089339082e14846498c1b00622cf419a8cab179e4942018c03126363bcc6f893011e6100c672f80311d963b3400e9372827b126409e84110ace4ce209ec3d5093219b4208933909922f72084c109093204fc50f813d0cda115c208841708c221846498591965648d209eca1f093204fc20884170cda115c23081090e2628ac43083b3027a187c1ee413f827e12642088a2b0cda164432e86470b5707441b385aa8b2304fc1bd93390932002433683d10d261b9c872453988e22b8a09fc37b00ce042438993390bda168c2df85c50932104420b8a2b0cda0fd42c8813f0d3a1a4c37686e70e7a0a942e78342827f0f9409f82310b9a3e0c3b587d72146228c07843e59f9214e411c83e48b9b11c41f24591943e0dec0338095048a1c4c99c85ed0b46171424c841108a215e443083f50b22324c4f885cc8b9f0a941af82a08b9b04fc118879d066a11fa2c8cfa51f9a0cc45a1453988e23f2220acf2d20e63b0c8008be520550f961f283dc827b3bb498d8e7e8213042452b8be111ba126409e8411093219b4264845b0a7e105209ec591093245fc33688431daa3c6c43084e508ae4c2c92d85390a5e29ac04a85c71e32068c78b871b0b9e17345c18b27027a)) (q (ReplayFast.packedGroup 6 0x16ce06f80090c76117c04284cf8be21a6a1abc12b0c7e168c14381a2833308ac41f80090c76116c0da84cd0992066455741b1836a1ce4266824511ce260c0ccc08714e1021631d800901be117c22d81b9012a274c04681b7036a25a46c38983010a1a4c0cc84cb0e71021600481b9012a00144f3894f036a0e6454c88e7010a29c20ccc63f0361037e095863f01be169448885f1033206c60d886f68333037c09585a50be21a8206fc199011a04ac267856b01be17dc0d18357025615ac3e581a286af41ec1cc86e1123e2a2a06fc08d037202544ec89d3001200140cc894f0bce04ac31f81b70c762784350838712d21a4c86f88c1118e43743de869f0dce13a43ba80df01b21cb44d9892706ae16ca34fc0f320f606e404a887d010a239c4858b9f00a247fa267c1990c7e13ac3738123099e06c435044cf8c7e13ac0cc86e7024618d40db86e3099e4c548b28b0a899f02340dc809513a6275c31f84eb13b220fc05183f7139e15d4095863b0d2e1cec2674199811a18fc34f86270f4e2cd40cc839306311e9e0468c0b0c7e045408986f68c4f18fc4e3811509d5023631d808d0ac6189c34d469f825617cc2d24627836e18ec486869e8ac7302c2abc11d0dda046a23ec69b036306dc31d896920f6103c349408d836206e404a812b000a002431d87a709ae271c23e8153129e02344ec85a5122217c44eb89e101f2155c34d891707b7158c4df408d837202544e98009138e00144a788e5133a023431f857909d623c431389bf01ee0f6c4a5c34d1cb5189e31f84eb0c76189a478c9d3133a023431d8e5f01ee189c4df48e58af200240dc8095138e00144a7829d036e093448b89bf01ee0f6c4728f031cbe009457643db9db2394424283db1dad239614e81b9012a06dc1a68efb16822bb223ec7a7138e06c423e877911e2245c388c63f0af213ac2748565053a04ac0db81b9065e0cc47c08e731eaa0b6c4e1894b088a121404289c10c3e23942668710922f06dc0dc89c891e315e414e81b703720cbc1988f811ce63d5412989a307b6121430f4779853a0cbc14e83311dc111f63d389c7036206e448b8ba908fa24445008961010a23c43bc808d13511de631d87790e6a2a623bcd07b036e25a414e81b9012a06d420787790eea0b3a488c12b13ed11f60dc87a709ae06c4095863f036e18ec275883f0b4a187c2f886a112d241ec349840f08fa193c550447d800a00244ff847d140e24442ab8562922f1e9c0d8812b0372245c2d285950bda28a430f49a7951a269a514c7a7138e06c414e81b703720cbc1988f811ce63d5412984850636268c4e4c5a92629245e3d389c70c7e06dc31d81b909d6245c4b080f7139216a4376844c938f18fc5d98a6b09d51e9e0d8863b0dce302c5dd81988dcf165c2d3829d0372025400280090b9627644a7868f0d96162c2c48f2717ca3aea365c6cb0b0e3b1c0ba8f2e8d973b040ba8f2a8d1f06e404a85a713b2165c14e868f1dc22b5c739468f8d1e39b45f28eda8d1f161476c8ad71cd5172e2cb829d065e0cc41588ee109de39ca2cbc5a7053a06e404a81b7261a27641979364836304ac31f80090c76117c0d885a31a4217c437b80090c7606c4690845f0256168c2f9811d0be206dc0dc85a9089b4c5434d431b81fa0b6c4838ac8836318ec004845f08b6165c18d81b1025600140d184cd00b606d426581b7132a200c3e5442d807e372218dc12b000a140c495429d8256002431d842d06360a74126844d0b96116c34b869b099617c40d1868f0b45172e226831b085a04ac00485ef1602168c34786e688a71a3c0d1444d885a0c6c229844d053a04ac2f685a309c6093431d869709961e72229c42d063604ac2f685a30c7e0a742e581a3050e002431d845b035e114c27180050d962b3407746cb885a0c6c09585ed0b46172c0d180f5001218ec22d81af0c7e00141438ae48b97002431d848d08b5114e00485690dce04ac2f685690346093431d844d15350a760dc8095036a0a7422942e385c6068a229c245130608c411c8fa6875709144c1429d8c7e172c14e84530dde0c6c1d587a70cb21b2c3818b968d9720fc0dc8095149a06e430f86cb0e1a295c50746cb94220fdc4f74453853a172c18d83ab025618fc2f785a309ce114c4d8870d135e271c3658b96938f0a742e589a58c7e1bba229c31b085a17bc31f812b0b46139c366848d034615bc47c429d863610b41d5812b0c7e001431a81b90bda168c2718453053a269458081af111e12340d1856911f1269621685cb001218ec22d89a50c6a04ac18d85ed0c7e168c00284e308a612024d2c0090c76116c4abc4cb0d25172e18d842d075604ac31f80050c6a002431d81b90be2168c2e584e308a60a744ab845b0f3a1b841a84957825617c42d184e316021a440d7888f934226941eb899e8b970c6c09585f10b4610b431f80090c7606e427389c70c3e172c22d8691134e1b341fe899e8d9b002431d84c316c5172e0dc831b0256168c31f84e7138e187c158842d036a113444785cb1266091411f86cc8b9706e40da8933048a33c218dc42d00120c6c1bd85ca863710b420683ab037202540db8957063606dc0dc85890c9e3f6a2e5c42d081a0eac0dc80951eb2187c80d858913b1103631f80090c761032216c3ab0372025431f842d0b9628a45718b250926) (q (ReplayFast.packedGroup 6 0x1ac095813b035e273c2b0819b14d6253c2fa80890dda245c37289e1133a27741c285e9061e123486f81a31186159489b89d50dfa0c2435d879101aa26ca0abc089053a00240dc832f07b6193c1bd861e82770224035849d0112023403581b9012a18fc0ab82870332139c366813b13ae06c44e7819b053a06dc1fe8e591e4a4e3477c413b811a055c0cd877901fa245c4d3829d065e04ea0d8c005001206c40a94199833601ac046812b011206640d182b10c7e18d40db81b9152e1bbc342873d05f20c9e1898662863712ec3b342b18c7e1c1437940fd81fa241c48a4287a67202220cdc08d00d60ac4044819b0a8606620cdc06b0bea04ac0c1c5370345042e29b811c8113023403580890216185495a8183033604720c1c06b15c6023408584c3000a131c02d8089036a06dc401803f030606e404a81b71c4637d41a68e1a8337046c3729118830701ac044810b0922130c2638ae3011a0a740dc8095122e066c16d8a1f137d042e044806b0d1204ac31a810b035e17d40a0cba10345042e03580890d22023431f810b0bfa047448b86f6821701ac044869103050226046806b0256042c0a0859701120a1c158cb0d02390a1e2fa845709550506035812b0c7e02142498a1b09550226044810b00d602340dc80950256050414382b10bea12ac0d1852f0b950ac60dc809500d60234085808902820a1c31f84930b950a1e002800902a6060c2fa85fd0363275c07c894e830704ac31f84ab09c229bc377414180d62b8c0dc80950ef226744ec82531cb639442c58e5e8113042c0358ae3011a06e404a812b0c7e001400481ad1816158c4f98c3b09d2165c0448779129e26744ec868f0d96094c4a540898c7e01ac571812b021606b44f98c3b09d2165c0468563053a06e404a82db01121bb42e589be811301ac2fd8088821701ac571808d053a18fc26384c3021605042b181830dc6066c37084930636165a0cdc00500b606e404a80090ef21c9c0a989cf0076239a0c1d11900d5050603584c50c761a5209dc1b107b5042e03584c50c76302c34a408d811a302c31f806b0bfa066c08a84b10ded0236085808d00d604ac31a848d0d1212740d185750aee1982085c08d027601ac14e812b0c7e06e40a0810b07b606c44a38183050e02140d1848b143d060e14e832705620f6c22180090c7606641ab845d046226a44be85dd0ebe26bc1bc88590e0213bc0c1410b8372025409581b7133a253412984c706ae127420689d903463d3c2b585710215050609d806b053a06e404a812b1ce60cc424e848d06ae068c20689d90ad615c4736810b93ae13644ea408d827601ac0dc8095025618fc002800915c6042c046894f13b226740d285dd07060f5c7358e73030a31fc2c2857b0f6a4ca40428493028210bc0d78e69095a131c26289cf100e239c4ed841f07450f5e08581b9012a02344ce806b129a094c2638597010a10ba046c63f00d604ec085808d085e130c26083d70926148426b83db15c6049414e8331064e06c473989a9128e268401285af24960b6c8f643d7837218d400283ef0b8e0f6c14e8853066206c4739899f13420094327876107ae4c4430f408d80d606e40468ae883630cc41298e72821704ec03581b9021605040d843db853a06dc9b2414189461244217410b836e01ac344869112d22b8c0dc809502560014004894f13b227844ed81a50bba0e1c2ca85af09720f6c22f88e702161c2c0a04595837202540358ae313b22744260842f010a128c2a3c7cf0b2d117e34889e1098e242c21789cf0bea2d544eb43db825619bc0a0c72f13bd04ee035829d0372025431f80050c6a0cbc22f814115c610bc4ec84c30982273c1f789d107b604ec49380d909d22da44ea43db80d6117c0a0842f098a18ec60592b50d29050622f806b025618fc0a08287091a068a0a0c45f053a0cbc0dc8095025618fc31a81b70b4606644ec81a30a9e15ac2b8857713ae27544ee84d907b604ec49380d702821b643608ec520ea4e3480143db88be0a7419781b9012a302c0cd84b113c203cc1ed445f80d612740dc8095053a0cbc03585ef13b202142fd85f50c7e165c22f834d0b123aec5898b8488bf01ac0428597001206e404a829d065e00142fe894f0bde27642fa86cb02460b445c28ec10b0e4ca2217c12b034612ac2b5857508250d5e2f78356833304ac004863b0c2a168c6c04141936625240a089bc810b18fc5ec406b833202140dc806b0363187c046c29d036e0cc447b406b811a01ac2ca883f0bf2151c373408d810a0a7419781b1025601ac2d28085011a0a7431f81b908be0a1c31381a3066239cc7c084850c3e10448bf842f15e641ec879445f853a021403581b103720cc42e58e731f0212143a7861e836304ac03585a5010a0a740da8a01033206c42cb911f0662149473941b1825601ac2d28a01011a18fc14381a30f660234095806b0b4a189c31f84eb010a1bb438885430ef10666042832f053901ae31d800908be116c046806b0e720d5c2f8847d10a9037e0028009131a2604081894480d718ec004845f08b60214046812b036e06e40da86150c46132c26684c90b460914208861f0e6e25a483d89e70d26457c1cc891f153e43c42a18aaf0d7e01ac4904085811a06e404a80090c7606d44e980df08b6117c042899d036216cc1ab81990755) (ReplayFast.packedGroup 6 0x1d4a0cbc12b000a002405480a100b615ac56940d3892a034a0c3c3af076e0cfa0c2c0a90b05034e09585f5034615a431a80d30c7e060e4c986f081a706e4372911901a60e2419f83b7056d034e09d81b7037216a437280d50bea04ac0d1854f01a623e44cf89ad1206237c18784bd00761fca09dc1b90dca0354376807b00d604e4002859100be016c8c587fd098e0f044d689031362251c2ae830f19fe228437f40d58bea04ac31a856b013b438c0d1408d8ad60d62035c0d5011a01ac09d809d01aa02340dc932f143d027606a808d025606e404e81a324ae287a04ec183013a061404681b901aa104450f41858c7e06d42b9843f0ace07a43794183813a0934046812b0372060c0d186a90faa4d6c20b85c70a7224ca0c1c09d0c6a060c3828666830718fc2b985670e921a1c37741538aea199a081c4d10fa9027631d809d02a61a5a04ec0d5011a06e40a9809d107e287a04ec06b011a040c3bc812b016a02740c1415786d22ada0a9c08d00d6035409dc1b9094e287a081c06b013a02340dc813b0206129c30f413b81e601ac0048abd0165040e32780d5811a0a7419783da813b01ac046812b001206e430980c50166123c25280850139031631d8bbe816b00242628712813b287c2cb408d80d606e404a812b0c7e0024046813b0e76027455281a3016a276c34280b3113a14dc06286f2816b06e404a863f011a04ac09d873b00d6027455281a312de27542a789bf133a0df403d829d000a002431d869d04de1a5c2508ae313b213a42cb82db03b225ac05a88e7013e0a2c4a785dd030e03543dc8707062e44dc4ee8309136502d60dc8095011a26fc14e806b013a18ec34e8697094218fc095813b0e762a940d1896f15c613a42cb82db13b21d1c4ea873d001202d40d584bf254a16b429b89d6813b0a740dc8095011a26fc035825d02761cf431f81530de61c1c07083490d0e276c3a381030332027447381ab00f6055c4b581b51892221c10082310755055e5539144820706e404a813b0d22274c0a989d70bbe1cec31f808d0de626fc035807b02560014004894f06fe040c0c387bb1066043c4e785731472068a0a9c1b9012a04ec34889d30d0e276c25987470e7602344df806b00f604ac00280090dc227741818153129e02b40d285e706fe2b644e7860f0abe225444f882f0f6a219c2438185088615f42d289d882a706e404a813b0d221cec035812b001218ec44e81f726ae168c690854713b104ee0dc8095011a26fc035863f000a002431d89e10dee1bc43a0813b07021c1c4ce825d04ca03841a48157013a2d6405488e702a6274c34990e10cb625ac4658301119209dc6384157837202544f0813b133a023431f86f10dee15a44df838100d601ec14e812b000a002431d894f15a61eb42f480a10346437c4e9853b118e34843de859705b62402046c06b00f606e404a8005036e00240cb839f02ae277404686ed0f6e27844a7813b0bd2267486f82651186231c3de887d01e60be418a92e502a5055e0dc80950dc6055c4f0408d832e06e404a863f0df21bbc04686910d0a267413789da811b18fc37c86ef0e7a065c03581b9012a06dc004819b011a0be405983130d0e25ac13c89da833706e404a89d30c7e1be4377873b13ae15540cb806b00f604ac00480f3050e273c0cd8199023a28e42ba81a2833718ec4ce869704d619744b5419980d606e404a8687013a276c13d88e6832f06e404a80050012065c4f086ed0dc6275c4ee8199115a22740a982e703360c3c0d4889d01e61d142aa873d0e7601ac03d81b9012a04ac4ce8aa5034606c44e9871f0bbe03841a48287139e18442b685a3172a27544ec859709b214ac1288c7110a10a1e2ef83f7021e213c29641b183522274079874500d606e404a84a10d0a027c57189db11ce276425f831b0b5a273c2b689d4833306e404a819713c21b8c4ee86ed13ae1554035873d0012066415b811d036202cc055868500a21d220d8c06b0372025400486910d0e274c05689db00a212cc4b5873f0619066600481b9012a00144a7819713c21b8c4ee86ed13ae01ac03d82fb062a054c0d88199070626740cdc6910d0e274c4ed84b30ecd06662f181870f721e643e0419780d601ec14e81b9012a18fc00281b700121cc43a0813b133a09940ab89dd0dde1edc4a781a50bd20e1c86f88c3118e448c89b87bd10fa03cc17c82fb062a0c4463d815313660ab42bf415780d606e404a813b133a099403d800500121c1c37282b713ae03cc2f08157032e253c1c3937a82af1cc4035812b0c7e002431d815709d6139c2d2856f091e116c4ab8b1082af01ac62781b9012a04ac0db85a313b202c42ac413b8e6201ac0dc8095025618ec1268385154a1a6c25084a915c6068c4ec85db21be230c89b870503720254035812b0952068c31f800500122774377856b0b62054a06ac1b9012a26fc4ce838300d601ec14e8005001206d40c387b90f761e643f2825705a607644b5805122421c740a9408d836e06e431f889d07261bbc38382f8811304ac00480b3153a17d40d1406b837202540ab813b00d604ac0d785f5011212340d18569011a23e44ce408d837202540ab813b025601ac2fa8089091a068c2b481af000a0024046815301aa273c4ee863f0de21a144ed826f0635035604681b9012a0014004815702a6)))) (q (q (ReplayFast.packedGroup 6 0x6dc0488e908153001431a9147133a223c0ee409f84a2094c49680a8813b001431a9147036e38dc70f8ddb04a6223a036c131000e027c002806d00be04ec035809d0312497204ec0070216027204fc13b025201b40038b9f013e046c55a814186262aea09dc09d00da001409d856b0aca016c0a08abb02a3360c077414180da2ad209dc1290c7e1a143774131813a01b40038635026104a6036832c816b09fc34a409d80da04ac04e818700762b6c0d1409d80da04ac31a80b50bea027206fc3b107720cfa05ac12b0c7e1bbc26d81ac80db04ac31f81af098601b40d686ee80db001c2ba87650ada18fc0028635037206d4036831102ae0b3c075874b237902360dc835f067d01b62b685752109001e095806d0c7e001c0d780d3007621143778395056e18d4342832680db04ac00381af0c7e1bdc37985fb1089001e046863f000e1bdc036808d000e18fc31d81b90ffa1bbc32d869480db2ad403680df0256001431a831f00ba199426392f7034612a4067408d80da023405a80df8aee2ad205ac00700da17ec04680b5075e04ac00281a314fe43c205ac63f016a1bcc068c315056d02d60958577063e2a7c0d1408d80da04ac04681ad0aee2ae2046c0b500da0c740f98691000e104c035863f036e00240dc81b50c46131426090f1011a0ec41ca839b150e05940ae857901b20544273874b014210540688f311e1624bc77740d1836e06d49a380df221e21fa046c635000a13041f7806d063a188c05a86910bf601ac0db800903720be4552848d0342023406c815c816b01b418e80510bf6001c095863f0372034c1c781cb0de60cfc2bb836303461304038406d800e034409d84c700da02d41c78128816b01b4069800710a9021611892a280db06dc068806d036a04ec145821f010a02d492e41298c7e06dc0dc82f902521bca09dc0d1010a01b4003841300d600140db80090372016c0c2914515760ec41dc85a9067e00ec0948aa5091a068430e816481a301b4003863f0e0e0c4c37940b5807601ac0958005001216440bf40858c6a02d48718007010a04ac22940b5816a01b40038413025600140db87070cb604ec26084c700b645140cf83b90e5e028470f864f1c8102d6003806d082604ac0db81b9005e061406887070cb604ec8a2819f09820ee42d4872f01422a9405a8f210c9e3bfa068c007010a04ac31a8661098a114a036c14101a201b400386350306199c383813b056e0e4454e418381a206dc0dc806d00d618d40c1414181a2034c0db81b900da01ac31a81412316060e0c782f90e0e199a0a0c06d01a2034c01d812b028105fe0b281418942167a068c00701a2131c31a81290ccd04ee095863f010a0b8a094c12b0c7e1bdc38281ac81a301b431a80090cce1994068868901550346262870700d604ac00281b9036a064407b406d800a017c036803f000e104c31a81b7132a13140688667025203f46f4864f1bc904a6383812b000a06e40da85fd01ef1c240d140d1932a1314003812b0c7e034c01d81a30d0a2bda05ac63f0dee1e6c07e408981a61bda036c007025606dc0dc84c701a20ec41dc85a9067e00ec15881a2807701ac00485ef0bfa0592003c12b0c6a17d40038ac70f62001e0038635000a126c2fa812b007601b42b581a3011202d404640d58dbe083c4bf408d863a43c426084c500d606d404680d702d6182418e8051037206d43a5821b01c20dcc05080a90dbe05f4353899112fe236c15582a9073902d609585f5034601ac004863b09160f2c2ce854c815327044db886f13f223ac17e8353073902863398670811b130418e8051000a03c488a8070811304ac2fa856b034601ac00480d9071a138c2a6848b0b3d01b601d80070c6a001424d85f500d604ac0db8009037206d403681a3098a131c02d88030cc21c1c89083b10772068419f81650112138c50540898c6a19843838005037206d4381893480db001c2fa812b000a188c2b4856501de2b4418b805b157500ee0038635000a17d409581b7037206d42d486e50626087c33084c5034615ac572400780d600140db81b9036a00ec126806d0b521bb437280d301aa0234189821f005e001c2c880892316153c2b28531131e24d435d84b7111a28744b289eb141221344fd408d957e01b62fa812b000a01b4121863f011a196c09d408d8bea04ac31a8495028101b62fa812b00da15a41ac406d95861c1c31a8667011a1c1c01d824d0bea04ac0028635062e198405a8ace807718fc31a80a1133e02a4036808d120603dc094803b0e0e060a09dc6850de104a62fa812b0c6a2ad42b48786807706dc0dc81b522420ec41dc828b067e237c4ce803b0e4a385207bc1b7037206d42d486e51b562ad2069c18707120ada036c0a1133e01ec0358139000a06dc0dc802f00da164402f8903128e1584069899b02760e2418982f881a70dfc07b817f025101b601780a100f617d4095856b0332068c4ce813b098a1304263899b1356268446f874704f6195c0d587690bca01b44cc80d7124502a632780d28143034c32780a90af2028424181b70372065c0468185007e385439290bd0942386a0c2c1b7036a09fc47c8707043d02a6054806b030a462a046c5f5025602320cdc231258d061e0dc8186833317d4035812b000a15ac0d180890982131c0c7814d00ba237c491831d0396) (ReplayFast.packedGroup 6 0x1ac5a880eb00f618fc0db81b90dee0e4421382f906920da4079809d0e86033c06f808d12a227bc4e7870d0e65033605a805f000e01ac095863f036e06e437986ef062a0e5417c8c4d0312315c2f881a3025e033205ac0b50c7e039406986f281cb02d40c3800700be01ac31f86351636315c37780510d0e199205ac089030e01ec02f806d000e01ac09c812b037215dc0d185d501d2064432d8b5107161a1c175833f06920d8442a80d301e602743a180cf01be02344da895113de25b405a898481bf001c0358139140e25644dc8971016a2622067c06b0272257c50889bb131a25d405ac1a503020e1c1828271241102760038a0513da283c046c553050d017e0958005037206d40468707016a017c32d809d01d203da04ec08d00be02d4003865b0c761a0434b40898372037a02fc08d025622d405a808d0e0e001c035812b0c7e04ec02f8b5101d2160c3438119023a022202fc08d0e0e04ec00280cf00be02d40728007013a2b845cf803f11a61c0c6ee40cf816a023409585730346196406780e9800e01ac004863b032202b45a885830be2206a067c08d016a196400381b70c7606e40678a93067d033e05a8007071e0e2c35040b580d6002405a8165011a1c1c09580cf0276068a067ca97011902d603580b5029e023409585f311fa068a05ac12b011a0464383811d016a0adc06785f110a9033e095808d0e0e2a3c0d140b580d6001c05a83b10256023408c811d000e001431d80e90be20e541cc81a301fa15cc34b865b019e017c469842c81d304ac046811901d20e4442a41198bda2b52074c0070d4103960468707025604642b781a30d7604ec035800501ca03a40b58007001206e40a081650b06046c19f41418256023408c856f03461c1c09d80070c7e06dc0dc83c10be2047437b82f907221a8209dc141000e2034035863f027503960728a7d024d05062cc806a827706340c98191056e0c6208cc6bb011a1c1c00281b9036a24d2077c3310b0a4b5c11484490e2e0e14257855a81d706d41b6816e811b01b4095863f000a18d40dc81b501d6023408c86d301de24d418886f3026317b44684119811a03ac1e08b071349023631a808d0ccd0336003806b019a4acc5a8408d80d60234075814f00da001c31f80050c6a06e40da81190516033c5a8813107821b4c0778317126904c631f81b9023a1ff4379411981d618fc002805b02822aec18b80ef07821bca075c0eb00d602340b5806d025618fc0028635001206e40da8165023217fc1cd81a30262068429b91bd023e24ec07089350ada04ec5418140827701ac075800902ca04641cd85ff0262068409581a30a6e023431a893b02d62c2c0704131823201ac075800902ca17fc1cd812b0346001c046816b0c7e001438f80e102621bcc4b7856702a104c6035808d02d6001c08c80eb001205942ff839b0e3e038409581a3000a18d41898311119e03ba08cc06b01d600240b2812b0c7e04c437786f10bf204640d183130ace2ad2098c06b011a01b40958005075e0ec40c9818f150a068c06780ef0ada2b12075c06b011a05ac003863b037205340aa833f0b060e3c34d408d8256001407480eb0346049c04682c1071e05fa093c06b0012300a075c00501d603a45738515037206d4498806b0c7e06dc00486ef12de0e541dd831102ba0be4167910b01e606244b48275024e1e7a036c06b02560014004806d0262055c0c1813b03461d2c0ae818501d2288407541858c7e06dc0dc856b0de60c5408982f8827717fc2f8813a8307060c03681848307060c098806d0c7e04640cb86ef0bf205e208cc63f056e04643774197825618fc31a83b706221b6439641838262055c036806b025618fc31a800902ba0dc43968183034626940bc86d9030a0c4429b82b6830b18fc3784183826204ec036817f8bda26920abc1b903e904ee03580090372057c0b28371067d04c609583ad0e5d04a603580090be20e3c0b2411b871e1a8205ac26516a102a6035800901ae05740af83bb0bda048a04ec007106901b63818a2a8077001c0358009032202b2003c6e90076001c094806d025622d201dc0070982131c0384007825602a403685690c6a00ec002849b000e0274072874b1a22150c28f409d80760274002812b015217d403685690346131438381b9036a0c1c49a40a980760274036800700d604ac004863b023a06340a780a91b0222d2054c06d00760274003806b023a047c371818d0c0a104c25584c5156500ee036812b035e00ec422409d80da001c04e812b0aee17d40d184c50c6a18ec096860d0dc202d4332403b807602a41b18128813b001c096809c821706e44c08983130e0a540be406f91c225fc03789b6813b01b42bb812b036a046c04e80d70252042c0d14129800e01ac0048128823701b42bb800700d604ac00480d90236068c094c18d0bde057a08dc1b502171304263824500e102a6003806b0372063401d812307120cfa04ec12b00d60014078816b0c6a18fc04e872f0db5027e4bb897311ae25e44ba81ab14290276036806b000a03c40b5863f09ce15dc003812b001206e404e812305ea0cfc01d816522e2068a04ec06d025601ac00280f102d61cb431f8635228e15dc0038483001218ec0da817303120634089814d029e068c37b83e3098a13042638691048a028404e80a9013e)) (q (ReplayFast.packedGroup 6 0x2b46db83210466079c87793351cd502b60fc801f2729029603584f30d6e0ea415381c30f8e1f14857886b0d8e1be497486f2811b3d6c7b3808d002a002a046cf5b144a0bbc76c82e11e9a37ec79e81f90d6e01ac0468c751ee20144525841701c60a9c6db809795fa1b44688408d89da0b0c57e4051800a0142035c09700d61e24046406b811a025c056808d012e02940358f711bf600849b8821481331ad416b82f714a61bdc2f892bc80a7005415f8052812f3cf40528f7b0132294c06480c51efe0abc35a806b1ee2025c76c802b018e3d345918be8812f001427385030b7e0f4c3b784f9025a025c2f98ac114a903266fd8f7b0d6a026427384ed014a3dec35a8f3d013201ac7b888bd148a3dfc7b382af160a027a063c06b00bd031600283c4816b217454a851125fd02967bd8f5b01322a5442e808d05da0d1c3ac40a18be613e204fc41d07bd02667bd808d013201ac3c48647237e1b9409e82090cc61b3c42440999e7a3dec35a8099148a3d9a04cc09f011a0bb47ad8f7b0a863b640358f7100560b94372853b0a6202940eb8521014200bc1098bd301323dfc1579153052e1e8413887e90fde1e3c40b810d09ea0c2c10191c70fa50266321824b0cce103c21e809906d502861ea809f011a0bb47ad8f7b0a863b640358f71005602940508a311efd02860468f7b0a6201ac220820d05e6143c1b5409f811a029404f8f5b01423dfc15791f30f4102867bd86b10c8602843158f66814b029404680ad85a246fa052c0a51ece3dec054c6450279029679e82d1013e3d6c04680a11efe0abc0358f7117d237ec0108632814302345f483d500d63dc47bd8531088207cc05082a726e902865f48dfb0042421a04fcf7b1492023204ec5c50b49023603593d51ee10226161937480e31ae4522406f803228da036c015076501ae4e58f7a80bf193c7b84053a51625ec1e440518c861fe201fc54b0e9e2c3c05284f8807700ac010802d1d9e37cc8938f34807312146ce8e6080131aec97640078346174c5b340058c76001c01d84ad000a00bc01c84c9001100e601c800700a218ec34b869307320014063803a8073001c0288005007610f426a4009899613341a8800900f61a4c370803f074623a4476803911dd00fe002803b087a00bc256800713d2280c5068039821e18e40a240098076132c0028053000e06dc31d8009000e00ec265873680131cd4133400580761aa400280070c7606e434b80390ffa09fc02f9145076e1c1c0c3831700da001401d863f0de6293c31a8661086e134400480070c760d4422d84ad025606d4120872f0142344403780d50216243c4fc88eb13f609cc3b340398076040c02f8071011201ac003863b0d2e001401d8615174600243498399037206dc4b4833f02ca180c095863f0c6a06d401f80390992116c2cf8a710e5e18ac4aa80a10dbd02260db80070c761a4c34b839900e2180c4b48005007604ac0dc899509921cbc0508ddb1c5a37b47268be51c3d01c6003803b019218ec34b8693073201ac31a81b5011200fc26486630e0e0384122816b00e1022601d89950992001409581b7037206d412582450e5202847168ded1c9a387c70782db033501b601d800724a9017e002803b0c4643c418f8ab0800b00ec35480050076001c03581b70c761a4c34b839900be0624133827f00da047c3708a8a807323fc46d803912cd01b601d86e31515017e2ab8005800a0146354803a800b017c002803b0c2a001c035812b001218ec34b854300da315c266845b0b3e0142036c0070c761a4c34b803b0dc241ec26d405f800a048c02f80070076002435684d3015a06dc98a803b000e1f2a02fc00502460c5401d80070c761a4c37184da800b03cc01d806b0312044c0c58115025a017c1dc80890d5a00ec003812b036e18ec0dc81b515561a5c4018603132a132439780a1000a3b2c5388b4f13050016038863b0c6a0024003845b00d620fc01d84ad000a06d406b80d9029e0fcc04f806f021606f443f86df15ea3f0a02fc00700d6062c0c4803b036e099c3e540538076032c002821b17f100ee036803b00be001c09581b70c7604cc09a81a3015225a402985ff072e1a4c14180e080a706dc01d80a912d204ac036805f026a068c04680530c7e027437b40a9825601b402f81350346001c03580090c7602a405a84cf02bd02d6095806d00be04d406281a2815304ac036805f026a068c099806b02d604ec003863b0d3602760358009037204a42f89188811b00ec003863b08fa017c18a806d00d604ac0db800903720e5417c812f0226068c2f8816502be02241a2406d80a6017c31f806d063e1bbc379839501a101b60038053007601ac09580090c7624ec036808d034604ec09181650be211f2046c05f0c6a15dc2ba828480db017c0958635036e06d4044890900da068c2bb815280db022403680531276017c002813b024602a41a280f080db014c49d80070076017c035812b036e002431d85710346036409d812702be048c04485f10899014e02f800700d604ac004863b0ad6068c2fc85ed0bee05942c1869a8077017c003806b0256002401d856b034617e42f68b5100a3160c0b2403b80be001c035812b00a215d40d1803b00a6010a028c05f00da01ac0958009016a033438385770346175409381910076059402885f1000e) (q (ReplayFast.packedGroup 6 0x4047ba809b08ca05c47bb827d1ef2187c9e8410180be012c0aa812e81ff03fc08091cc830316145e08157905a41820aac4fd02ae4d740aa802302ff119c8ae412f825e00ea0bcc259245505be00d880082cb006c0a04157a6863b720aad3431cdd00ee025803b1ed23cfc02f8f87026a3d747c18b7901d63e1209ac2ed01822fa476d8dfd003a0bb435b81ef03e207cc1269087053e430201dc03b1ede3ce409a8f571ed62c845bc82a726ea3db20a8c467190d04ee0108de08077012c02f8099007604ec09a86b502a200ac5af8f5f1f1624cc0a04153866205020a8cee11da60cc40a0802102a2378209dc9cb00be1a8c09d415185b22fa20a0d2632376430201dc9cb00be1ad479d803b16be3d0209ac6a30095038e01580271ca1033e0158b5e8133150c04c406b855e475a025c05f009601ac0678f5510623d2c0718f548267089c074d2eb18d5038e2c280e309da48344108df508c2008484c40e3a2f62fc49eb884081ab11842768820819f01ac02580a91e9d01ae0258f4900be3d54035858501aa3cd40678f4880d7012c7a7804b1e6a3d247aa80e31ea601ac7a38b791ea101ae02f806b1ea1038e0258f351e92017c067c0eb1ea1027635a80170a1a435c16b84e7125214ec04e404b8096038c327805f01d2033c04d8f791eea08cc1948df902634834421880e819f012c071864f00be03a4322898b1146033a07bc2310651033e70080cf065103a6322805f1e8a228c79d40e38096193c0548f3f1ee6262c2148dfd22ea07e47368f83046611640e040df887647fa06bc6b50c8a142c06b8c23086e225c27485c30261033e1198f8a8097037c02f804b1e723dbc0718f6b04660ca46fb8c93103e2d22025c0df009604bc02f81330282033c2c2813501ee054407441358e9e12d4241841726ae112c412882d21161efc9a58e70819f3d8c7c682af26923b842a58b49272e033a099c12f00be050402f805101d603a64998f5f268a3b72028c6af00a21d3c2a5868b26d5012e09786b700be04d402581330b0a054c2798157166e03a40aa910f1ee9055e35b866b01760bbc153835f074e1bdc37885210df20fc20a9c64f1eed04d60a281530b0a34146848f8b1dc204d47c680290eba1fea0a9c1450d6e012c0a981550052425c8d6876109061bec420881911a9055676e8edf0e362ed20a9cf8b1f1a05462328170826b03ac7c5412f89ae017c88f8f45025e04d43578f4302e211947a041359e6e3d0423281711e864bb41028449105242b49129358825f3d04232817100963d0a06fc0df1ed204bc07140df80be037c79f8f87026a3e0a0a6c23f188e07020a2c6b705de152c25a8655138904d611980e51f0a2de438d8f5d0d6e2ed206fc05f01be272c09a81418c9e04ee7bc8f751eb208cc5bc80e51eed04d602f864f00d63dd206fc0df00bd04ce3278f78825f1ad429f84931aad012e3fa82c3144a3444174828e800b0014025412b800a2be205fc005017d04a60028a72824f001452c411f800a23d208ec00522cd0136002804c823700141914119800a475208ac0050edd044e002929e821f001487b410b800a45f2081c00518350036002800c81fb001432040f79f12357c76f40eb84660392074c029005a3b5a05ac5430169037e7a080df08ca487a072c465176213b428091990e320a9c68840c58a860312071c64f1ec9037e3278f3a8007000c51b40d988c2208206bc50b07ce225c1f585ed260503565328f5281a7119447940d18bb21222035c23308ca01aa065c2a716c901ae53a8bad089213b42bc930a808b047c0f9804480bf01ac036805e80d73cf40358f7f1efa3e040658b791eb5032e02f82ed01a1030687e868d0cd602ec1068b5280d73cf4069805f00d6135c06080d51efa035c7ad8f8116420a9c06540d78e061abc17682bd215230d45a6899681ab1c0c3578645240e035461b862d0a8a0834071834106d5035690a81ed0d123512069cf3d00be3d9c7be80d71efe034c76c82f701a1034e0698f7100d613cc02f852918ea11dc6fd90931eb5034e06981f301a9035e7b380d71ee203643578f7d00be01ac38180df0422083469a87c916d613b41b580e281af3d9c06c805f0d5e3df403587030c5a035c10680e306d613b46d387c71a69038e17980e117de07c206cc1f301b23dc406fc05f21fa3b64035824b0e06190c333841716ee13b41b58afd058e1aac179826101c1036602f81f301af07b4357824b0d06014206ac05f00d6033c19b8f5a81a701ac02f81ef14da0bb43e387ef171e3d6a068ccc900bd033e27982af1b4e24da066c2cd0197147457e408d8d6e28fc511405f9e9a017c4ad808c814b14744108c2306d62942046cf4d011a029402f40c9a3261484519800f0192105c21e8c390a9213b461185d1218903268c985f90a6e04b4007830723fe016c146821d059502967b380cb1efe03247ad800500d6032c7bf8323007e3b6401493490ec20a9c0529310819700140358323007e19fc76c40c98d760b0c96f870316922bf46888c370a8a05e2046cf671e9a02347bf8dfb003e017c995806a811b02346fd8f4d003e017c38186af0192498c7c040c985a20b6c379854b1db1031e27680ad859a2bf2052c4ed15f902367b38dfb1e9a3d6c0468f7f014a2ab479e40a580d607e405282d105de3b648618f711efa) (ReplayFast.packedGroup 6 0x8ec09f819f0011076e23392450b42076c5b7419f939606a464984670906111c416934b26ce39fa09fc23b001209fc09f83cf001e042c9d4819f1dce149472b413f9f6a14949b38eae80130024334813f04fe0f3c1408c3308ce01448ae83d909da4cbc003800f021605b42c782108503272c8028331079e272c233924525de089c8ae822b04623e5c00881d5001a0a9c03182991d1e1fbc04592aa84ff00fc11d8038827f19a409bc9cb171a3fb41988d711fd101fe118822680a31614233827524da4b42004c03f00a219a403f813708d209fc09f8375001248e47a9413f87b213cc278813e84ff0dd47a4413780fe0dd47a8407f826e11a403f83d909e613c409f92450472089c1988f9d0c96402a09fc3f5248649143e38875046607141138baf05560cc43918651115d01fe744807f04763e4203fc46901e23bdc3a784830d7a2c248f2807f127104de7a88fe908ce30cc8ae83d909da3a44011932f000e05b42c78efe81e3008c9829333000220b43ef8777041901a6007816d01e10156999861880a310d420884830476272c3348643026d00fe4c58051007e01547ec81a904763e8a02ac05500a200fc09f8fa315fe141c09c8068827f014401f8139027e3c2498f8023033b1d748d3902480a301440ce823b007e04e44e5833d172109069b38e7c833b014401f819c830b07940f18c6480a306a40c28241078609fc01f80510cd23ff213fc185028600fc09c89cb1df6303c5c54241807e19a47f2419d84763eba0c2c9cb007e19a47fc81a904763f0201fc98b007d04de7cb900320020abc11f83e9161100fe9b389cb007e2cc43348dbf13963f6c0ce8e9c807f00fc3348dbf030a162c09b8241096904de19989cb026e3a3c9a28e5c826f162c4e581371dfa0676012819c830b272c7638185200909f68d88241882e09d201fc6691b7e04e44e5904b1d5240447f38241007e3c52120c2db048109e62c583351ae109de119876a831f119c2768ba526160a9c2bc818f079109d62338a4084e72ccc87842718b3a019c48e426f84ba3b02133c6b501f9098619a90c084bb08c48ad82d1258d096e0f9805903d90966034800c84a3449401c42438b160a02120c1750666162c8ee41d383a64e440ea421d854e087210fc2c50f150876012883c83e31ae43ba81f10672301a10ac71b175d082e070825b0415084674a80231e05083e35c81b4841b2c2423483bd010e49ca101c01d02a508063f787df0662089c14c822b11c507e6323805283ef119490d41df8d5e077a0adc46910ad02d60ad80b483eb11d428241f18c8623120f7c6471a7107a613f8b5283cf1adc15c40f98bc603e43ca87c082f7069c0bd41df8c8e0dba0eec00f02150766118832f0b75001651c80048397018c01d4005831200120e1c4f3233106f62338432837349fc0b141b7a2ea105c2339234836b1d844168467248e41820d8c25d01c106be153866a835b08fc2388432835306a40d5c75d0f8e145c0ed8dba8353078c0ef81a5923216820d0c17308c5067e08d8c93086a297c92e91fe824b0a9c092932c80770f3401d419d85aa324a0ccc4671739064640781912419065e2c38d668327258c27683f308c22d120c8c4ed1631063e190939c807f00fc08d418d83e6194a0abc76102ad062e3278fb88213042480d412b802e10ec096880f08e604aa0c3c06507a20452049c483012506169c9832f24e1060e0188fb882cb04547044141804a373209ac0311cf5040628e920c81ff007c0128dd281af007c6ea409b8462119c5d6404b846246b201dc013001900e601d804b00be00e404d80ff0202035c09a81410b0a458419888fb1bf2007458e80a51eed050647d81351c0246843e387ef014a2e3c7c641359dc23b5c09d88fb1bc1035e09a88fb02820cc406b802b01522c740528f84828302a47c340d79ee637e406b801d163a3dda09acee11db63b5c19888fb01ae378476f80211639040607f805f013600e4025810109ae04d419b8f631eb2289c8b041359da60bb46648edc820300ec08080a91eb9040604d804b0d4604d2060c33102c9026e01c803b0096017c76783371e6e3d1404d8f3f223e030479d8141020237ca0a0c0c11e76007440040c18a52473423c82d117be398204dc6b5148a00ea01cc03b0096017c3468099049a04fc01c80c10282060c04d818511f61a341268e01273612146ce8dca830b008428b409b9ef2187c04d92ef0fbe1f74857887322f63ddc27686492775060e7b9818311f637f20c1c13b1f0d050601c814101823d8c2c2813f1eb21a341268d9d1cca1214118869882830cdc7ae4039827e1a341268f451e7e3cec0a080392735050619b8f36827f1a3417b874f0f4617f495d413b866200840a041018856493440f841081ff256c01d40e38462071201dc0e301fe3d9401d81011eae3ce40258f6b04664a2476a802b142e420c27682a7055e2bf47b640ff8076038c0808f5700be135c02585a7264e3dbc04a85c709fa03fc09f880081ff13f476a825f266e06745be80ff1001040619b804a81c7040401d804b066e038c6ce826303062f4c015813a81c7061407181838c5a48b40c182f3182203820c2d0fd0d1a48cc178827f042603840c18021004e372a0c1c76116d613b4279836b1ec2054c7c64155804e04be2c29096820300ec025805f025e))))) (q (q (q (ReplayFast.packedGroup 6 0x98c5e98d9d050e0b9c07682ed1b3a0a1c167804905e71ad45af42ed82a63f42173c2e1009206fc04e42cf97be0b441708fc706620a6c3f5908105c20b3c11342e387a61ac432180fc85a7097c837415d8312057214bd03f00124042139c2330cf9081e5e0846723c106665e0819883b333648d341bf80c602fa0bcc4651829058e0158260815f23ec7134095987e46143b54049809202541708039015e0cdc8bb81f304e6076481740af80920254170803917be0b4419b8fcd066a3e9429a880a812b4d7419b804905c2058c04a80af0146187c1698296815f058c04a82e1009200e45ef82d102f236742c49161033602ba0bcc163012a0b84024803917be0b446ce8179040e43340574179840e40a204ac2e100922f7c168911f012a3efc0df8fb6812b0b84024911f17be0b4401c80950b4e0b8c6ce817885c7367417342d384ba4e7480c4297a73a4162141c4711829097e198807e82c70cdc9ae825f0092058c170803922ee07cc139c3350f55097e024816305c22f7c01c82d11b3a081c8109029219a3c3a103c32f05361fac840832f00fd058e9ae816283db3eac9aa8fc682c7012404a816304be2f7c6ce8a3d05a2169c88f8179807208140f681bf1ae205e424188bf235e14a47724179981a100c0bc41ed9f6e3e8c88d8eea837f0bac7d04179a1563e9a0b1cfbf1e8a3ed400b8bdf27c60bdc1734049866e01220afc2d31f4901269ae92dd009104ee1988822809301241708063017e04ec80d90231c5640447d2841d20222f0440c8bf28277012409d816304ba057a0b5c4671829058e0c4826303d904ee0248fb91f9a04ec706415fa0be053e1718b4a80934d7402440ed9f6a3b9c1018e0681b70cc414a4049a5ba0122057cf0f03023c22024c063017e012406d8fa11c4e367405740db84c62f7c6ce81ed05a2444c0b9814f02be3674889917703e62f7c16880ed1bce107411880db21de13b41768f0c82bf03b4782414f9dca03b62949380815f0a0c7834049a5ba057c2bc80431b3a098c5ef917703da0b440f98173029e012415382970fde1f9c85180af01da08c40df40ed9c12468477440af815e1e840b1404984c648ec56f80490b3e186c2df827301d9058e779828724c5057e0af816b05e6098c5ef917724760b440f987a1054e0abc103825f00c605e468880e106ca0dc40b142f39f7e38241018ee882d70bcc031825f02be05e431680e102d6058c190835f06ca34445ef917705a207cc14d87a10fde0abc6f7875c85e7018c0af828717be0b44930829b0642058c0b5922d05e5010e2f78042840f097483241ed80c62d44055820703d90bb612f81790c5a0dac07042eb866244f43f787eb105611240538fba85cf3eac7e38ef30a5242aa0afc18900c6057c62642e58b0a44f40a991cd0fde101444942e3804200ac6f842e180924f8a16ac33505290a0e00e8b4a809301942508263009203d2057c02b0a52209a024c0af009207b20afc15f06c60a0a0a0c2d502810b6600f80291bc50b5600d801f1ce90b4e0048fc0859f08e47e142cb803e200211ac01b04690b1600f801d1dc50b0686a913c857b16640d142bb87a60ab215cc59d13e10ade7e38b091fa10ac640e882d103228d208bca25117a045c52142ad80ca0032155c5430d1a0aa44f38b0281bb150c06e82d6808b1dcc29082f7008a43f2154c54314a50a7e01380211b990a7616889e4852b42fc540428d8a1a07d4523801711f60a3427f827312550a3e32486b10c550a3600b8aa309fe10dc0fa81a3162214f4272428b96521cac15d8ade850f00840158de2850b140c3ce418d8ec20632141cbcb067d09fe118924e831b21044168429240e4854290848309ba111c2768461242504fe279939e806f08c409f4033831a12d2004c9cb006600247d8827f0fa23bb2004c9cb08860a4c00480331c1a00dc00f846723ca120c13f874f1dd909fe4e58033006e110c14980091c1a007c16d92631f9900de4ad803683b7093430b4037939600cc7cb89cb00663ec42218293001238347e4846522ba006c9ae8e7e8067256c13f81db01ee272c7f3846704622dbc8ae8037006631da0edc443052600244e58e1d03b638d213fc95b04fe272c1419343234e1dfc52d935d1d510a0e4e59197208d09fe22182930012272c8cb895b1c69068600d80910342425a120c23b04fe090401f8fa3048200fc118936723223a6a13fc241007e19a47ec403f931608ec01f418da43a1d3a01fc03f048200e41418285031a119c5a483cf001e042c2a5827e831b324c2418467088e20943bb843504622dbc0c68076850b06a47cf4283931608ec01f80390506018c08d4283848200bc3348fd51a7e34ec7438f8f04622dbc23392430f8e1f7c0e285a1044e0c1412782550696201213fce7725423b92120c23b000d01a60968a5f0822131c96240079316002400380690482067e12993930fbe0ef47e140698352001e01f800900be067c3348fe51f2a08c413f8ffd18663ffc9978331000e3fec58b851b054e01a2140c331150109fe53690fa833f00244e586691ff100264c58008827f45cc4a0400984760022073c22b21361632004c03f001204fc0cf803908ce09fc5a48c930a42120c073844723ca20a484d90ad09ba13b40d483cf03ca0a5c153800f15fa042c741427f88ce00945ab91e4833f) (ReplayFast.packedGroup 6 0x3e4336804081f30974727409184be4142020c41d004e02dc14380010ec230540fe8771103a1184020845b0906024411a840b070603e20cbc2af004e4b220afc25d1d99049617c807281730cd409940af866a1624099408b92862b744ae4073815e01cc001815f1cc901ce057800300e63744010875721023a8c13b8e9e80e701cc0578003011602e48aa9181105a1f7c147819704661dac80b80eb205102e60cc8073815e000c0398dd10042075c3ab90810002428c7508c8d192207aa039c073015e000c10580b9024907de242841d03ed02e68aa881d105a206412d8273090a02e451a901684e7096c8c087df0f8e455443b8819004e35b4813900f182a027c14d902484b745544168e291c4a121442f8e2c84170494039809c832f409405c9030824b01cc057800304e640940cb902a80e702bc00181d7041602bc001812504b646043ef91551032009c118876b202e1074039425b9c5a08cc01392a3066a38c2092c28d04b501ce04f84ed00021ddc3b880b704624b24039812500810a6e1198d0b268211ac0e0830505661b0c12782550cf109ce01393d884b702bc00181d70116082e6488c8d1ba23a8401084970f8e1f7c0f5ce9f0466342c113822503820c14159832b04d64272045c0af0116000c8c087df205608cc3b5902e8117000c04580270eba1f7c118876b2061022e013875b0f261d743ef87c704664d040e0876b049a07cc34681eb05a2022c78740af8006058405780391b96081c738819987a20662103c0210db902be0b08003040e058400193a3004202bc6ec8625215e4f22103d3a3005600841558dc883370f440cd41ed87a206f6321819b8cda03f20ccc66d020505ee60a89cd22c105ce279809e82c3000c0afc0271695052e8c08624822318bc31b862a818300846e440b9890a3062057c0270042377a045c027022101d601181528007000c03a808b1f4204ec7df408f9502466c53d408b800601d47d08fbf1c1248c40a940758006272c03a8fab1cee3e9401882411f4638142c2816e80eb066c4e5800300ea00c40af808b018202e473e408b8172382a03ac9cb00063a147e68e1300361d740188fc703da46ac0b7803906420154110915700ea119c7da4075831a002202ac579003600043bb87550f0602dc11a808f088a05cc03a816702c1001e52d84690e361dfc43a82728007000c003820b20323a640578d6b204208c40cc813900aa389c0bd9157201a1184040c50d10410156118800f00aa40342338207037a022c040919d0b4101561e982b5051e14340a580551e0d082e0038003015e0f4c6b58e992042066409c8a4700ce403415a817b1c4d06660018007204208c474c8f590c3e1dac04287d70046006c8518f071c4e0bc4007812d1792082c1dc8b610381060600b8198815f000c003901b04b640640038003204202bc0c0900c815f3a64057858500361d84420882d22f61124276846110424034232901c84b7000c003901b0536003c02683d10006001c8108e991eb2187c54482b51e0e04b412d87aa85373a646b590211c4e006c14d900d059e04e40bdc01b00021ddc8f487c7016e08c428b8085259236ec8ab8073049e0954192830508de05ea167c61f01090a6e74c801b002e0214026861e81df1e9484d829a800f000c003825d1d71001e167813b0006001c07782cf05da00dc83282e70d622f041e3906285db04ec82c42e7a0ca0a3c81e42cf8006097417641998a1a435c31883f281df066409d80ee833303bc0018007001e416447d903d1696008c792812d046245bc436819881df0bd400180ef018238fa077c2f50006001c1738585059e006c8f487610eae425c8c387df11562104416917b089215442da833101de029c6cc42cf859e390217ac00305db0bd472242e7a0b2030471e427f866209fa14bc33104664a8a02cc23f08e201da003c25d0006001c47d821317d22f4c81e82d11282419402c905f034319b4171405987a20ad403380591ef204b40a18f24800f000c722801b0462455c23092c9055e4194617903d08e2418a001c00700063a8c0188e9b13963a748cb88311d2d000e018800700060f5417a824105da38a2001c007006209044e582e7204640bc715829700064854241801b010a0c8419a81a108fd0b9e17d82fd05f6006c8db82e685fb006c8149017000648542419097217202140488579177200e217dc2411c62389412088311c51001e12e82fb13963b1c01880071d82377c27e8e5f003a06348cb8eae85f700c412e800705fa0bec00d93d9232e41b217ec2fd23d2256c8d3904e85fb001c4ad8e3a85f7465c724429d80ce046a14dd0ad02930ccc2c48cab02920a6a143c01b050d052614e814885f3019c05f42f79f463e7c233915d1f450bd600d8b4a85db110c12091971c490b9e4ad900e859f08cc8d3915b23d24ccc17b8de8850f02dc211426380ce0f4415a419d841a3eca0cdc0310481053e011801d1ba9037635a8262819f012406e814f033a033c8bb81f30d6a098c80b819b2025098e0cc8bc109da20b435240cf833a053c024809901ba1ad47cf8fa7019e3b920cec0a90091066e8d3853308d220ac0a6870f0891053e02480dd05c23e8c17080991e1200ac0ce40ed88ce297206ec0dd01da2f7c168819a81bb098c5e9804901da053c04cc0dd0576026406e811281db)) (q (ReplayFast.packedGroup 6 0x5c42328fba808b011402081611f7e00940b141318b0a04c20b1c9131f75036606c844881d303a484a4161808a256c01281610b0a00949c987610eae1f7c416877b029611220b0cfd31f6a119c894415fa19241fa0a9c4e121a5052e233819c828716144309248808b009402080450286052c0188fc51f5e13cc9378fc282973ef47df8fb71f5a3e8412988cd168e1c6c0a4c3bd219225720a1c041008a050c018819e82873edc7d0810d8c8a2332022c041008a4e347e3404580621e5a020c0d30006473c32780031f3a0114001864f008206647ca40418082000c3278f9d0662009c14a8f988083034c0018041239e474c01386b70c9e3e447ce8f9b1f3213cc38d81431dc614a46158839107620dc3c7908110c64a4c36282a705460a8419082d10452089c0868255049e08dc0e341438e3619ac05d82a706421b24445908115010106001814b008219b40a44041a3a6193c0a18f9d1f2a3e642c284850e36112c41488a90e2a0c8405d80411dc5052e0698003239d05263278f8f021f1adc08741438c9e3e6a07ec01708e611d421088b90345034e05489cb0006034c7dd8f9309ae3efc07e8fa106622f9484a80a70fba150c15488a90af21c5c635873126d63ef207ec0d313963efc0018f93004a094c26b891b014e03f47db8b7b04c23cea07ec9cb1f7e094c1218f3b03e23ef407e887f23ed03f64e58fbb1f5a1f5c438887f0429034e01380030d6a0f4c3278f9d1f223e640698f950cda03f49a7871b02863b8c0a482d682870f4c35a866d01fa249479a83351f323e4401381430af213a40a4c4ed24dd050e0ba90e681a7000c3278f991f223e7424280d3104a21c40a18f8f066207620a1c0031f3202247cd871b20fd04ee5af8fba814f3bb44e58ee88137026c118818e80eb19b41e88526806f0a9c1908b1680070cdc01b8075029201d401b80031cee050c05380271f562f4c12686b500d6098479b40a7800600dc03a8e77028604ec7028fab083a19b4013875700023054845846107be286435a84ed040a13a47d38579014d04ee01b8075027605260018e771f46009c3ae87570ef61f6c3ef820d1f4d04ee01b807502763e7a0a1c075006e05247d181431f3e39dc00181eb1f49052601b80751f4a050c7cf8e770006052433683d1004e1d84420912702063b949408fa882933e94702841d0cda0f44013876110321efc0818fa8828700dc03a8e770006050c7d18fa5008a3eaa0a1c075006e04ee0018e77004e3eac7d3829505f2081203ac03700ea3a1409d8075006e000c742829f02a501d601b807502c2000c0a180271f6a3f1c24288a48287009c0a940758cda01d40488003006e009c0a5815e80eb082c01b800300ea009c0a182071f81050e01381eb030101d600180370416009c0b1866d07a2009c03a81030286019c08281531fa5050e013876123021d6c42087ef0f4a29a47a18ef102923f4a03ac66d07a2040c03a806704c619b4013810502f6384203ac14300ea3d12105c003006e058401381531f69081e3b0882d01a63f220ecc46906b505860548160832f1214530416182c207640018027006e1d5c3ed81971f9107660018485004e00dc097c7570fb6110c09782b682c3000c013803702c206060a98fc682c7054c7e64161800600dc013801702a63f4414a832f009a3d120afc1531e8905562948caa806f00dc001818102c205540af8e9702c6037474d41639d46075c0ec821317a6449c97e824d02c5076635a806b1cc9057e0aa8161030200dc001815f03b2037413741d99d5e082c12f87df19b2188472b415f82c229c48b782af02bd05560b08037000605540ec8e9d1d46098c74d858522c208d20ecc15503b2058401b8003040e04ec763420784c62fa4168826f05ca29a476680eb1d9505560b08003040e3a747328ea30b12055211ad1271ca9081e0ec8161006e000c11a8ec7040e39b211ac251046a057e0cc815e846b0abc2798b7116fe210440c875d07fe43fa0ecc1610302000c755823503b2395a11ad1411d55082e73382078666208a0f5c485004e1d845b98c86835b003c0d64197890a2c220c0c8fb006d05ce1578d0a82ab08c48b092891ca900de01b8161000637440108b4a8123019c15c408b8e36022a022c48502a901062948bcc806f01140b0803700060104039809102e63aa40758ec282e700843ae8173004210744f18c1508061e120b9d1a71d5502466e980eb1bb5011601b804500e7190c2878072808b058401b8003008206646eb8ebb1d4e01142768afd06d6304c1638b88808b10740108c7507be30e472d8045102101ce38186b10da60dac16f406b924a066a020c0a5006f01ac0488041000601cc01b8ddd00421ad47648b5f148a3ab2039cebf1d822de475e406b800601ac001809102e6009c242909723ca15e42308181004e12143b0875d00e60ac40a98e4e82e7000c8c087ef0fbe1f1c5c7804105a50246001804102c2024401b8ddd1d8a008476681258eb642b42c292d70806425a048cdd7040e3afa039c7df01210106039804101f3019c33682b880830494001804103ae057c0b980f904ba3b1a07cc4f301f2377c19890a10fe22daa0b9c25d1d5d01060018197008103e620e82af02e613cc8618daf1032205429187f110d6428416e91fc8083000c092807300ce04e48c087df0122) (q (ReplayFast.packedGroup 6 0x28e01880a301673094153860703a9028e198861f00ce4194336810481271d6c3ab8331222d010e021804f859a00540ef40438c8e071c0214047866a162c2a040438126010c32780472066407c81690270b0a09048308e2f1afa20b2023c64f0086024c023901b048238ac00f817f2045011e279804701b240640ec801f23f649bc0be40438126193c021804f015641d2027c04f002a119c05180b30662161446c854101ce20a2059c01520ca09040e88e4f26623e32051c0b31d9a028c9c982db26921f3410e40b3a71a236475b882d048235f46ee40a3a0ca3b34799802526ee4792027c01520ae41bc1208e47271a007c75f875d03a249dc02f40438126193c021804f014602ae19881850662498c0f090c08147119c82f824122ba007c725404fa0d2414c19893451e4e4e3497d40438086011e2798a6508ce0ed42c29325004a4e7c0518eb9009e3c92021c015008e00a400f80b300863c741208dea8087078c0f28c6506420cbc021805e808f13cc8fd87610eb61d74055846d08de210440c88910f26426c93b90ff09be1efc5ba85d70aa603fc16d913d020e011a07fccc5109502ce012814104823ac2055c0f309e647ec3b0846d08de210440c889121fe137c3df8b750a42175c20b85530826363c425409381b2193c049900d202e403c80882410b0a0b2c71240938c9e005406c8093015640ec12081d11c724cc47b640ab81b2005405590370482074471a93311ed102ae05583310166161443987dd25de078c3ad40b3802a036481a824103a238cc99381628157036400a903d0482074471d93311edd024e06c809320a24e3475640938c9e03640eb80ab209648fc754903725de00945f282410fb23c5471a87830e9e02dc04940ab81b202ac19880b30b0a21cc3ee90951d4a090407f875a81674e3475340ab81b24114757903d04a6090471d893d209d013e021818900c6063c027833f016602ac1d88389098e0bfa021cc4d00c606240ae816d0b3e17b427c8042840f29743eb41e9902e20ac0f442058ec60f1a0f8c579055107ae2878a6283d3119c92c41d9848238a20e9c29d048107461e7810a838f00543c641b3806240fa0cfca5d000104d60e682190491013e0248647002a0e2c09a81e9009e07420cecb8125b22bea0c7c3ad059204d20c1cba70c9a005c0ea8c8b213d0606326813c82f74da4459849e81b302a406c414b805a00a49ed4141804a007c6eb40d7804a035a06cc14b037603640a04175855e09fa068c0d10891052e0d4814a82830504046895b0c9e418c79093a9203905060a08017023204ac046895b02ea193c0bd40fd81fa1d448448437084105ee7208eb5203a007c9a9417592b605d20a0c17b011a256c0c08017037e05020c0c64f20b505ee4ad817500c202343278e411d6a40748f482008283193c82a8f75028240720bac64f20c5058e439801f0eb5052e06c895b0287193c7dd40d9829603640668163029e018406681630c9a193c046814301ae3ae406d8e9882e3086421d893e82c705c44ad8163030605ec327905320ba406c78f871b0662080416d882b227a202c3f387eb045e21c443188a711761c5422386770b0224120b1c95b02e2060c0c0864f002e05d40df80a30c3e063c80c905702c63c720c7c18f02823b5c0b18f76831f407c7ac8c6b23ea22aa0c5c82b215e112496c917a82eb01840ba418192b605c40c180490c9a005c3278f251d72416481081411ef2072c9a482a70301060e024864d002e0afc11e818183a62b7a0b8c17112b6005c1e6817b188a042c327905304f23dca0bdc64f20bd035e01680d682e3256c00b83cd01be05c4046864f02ea042c051861f1ae2054c71e41759d62375400f891282e3256c00b83cd011a05c4085864f20b23de40a0902082e3193c75c416385b60b046354153803e0a5206cc0d90082053e00b83cd05590366052895b01b2053c0c581530b0a193c7d08fbd066221cc17587dd03c24bba06cc95b01b2054e3278fb681b3256c0a781530072447c3278fb91f7a0cd438d8c6b1a9e22ac276882b01b1054e0208017079a144a0a7c64f1f7d018640781cd24f601820a5c2392321050e00b88090a3228ec0d981528283193493c40df8432037a09ac04906b904be015814e81a701147cb40cf819e000a01fc443007d012610b821e808b012400140418082000c73a80451cfe272c62140458006010473a8c4300820fd40698041008a04bc74280031cea110c2c281350482050440041358fea0c840208d711d0104be02083f501a6010473c8e8309e63a14078c5850741034e09a8e7c808b01047428031106239f2020c0d3008a03c47e08041030503c6069804501e23ec40208fb900063e5c1298467248a14d411240f181a60104022895b1f71025e3228192808b011400180411f26025c0788f9d1a1a110c2c2812f1f1e00fc1988e03003647a43ad92a321821d8493187ef115642b441682990e2a45ec3f08448825f1fd41908d711f31025e022800300823e4c04b80f180623e5204bc04500063e742c28f9b012e29947c84097802e010400180451f26050c7ce4045808203c402280970f2e3e82078c04501e200c47e38097271a3e8a04bc7f50586025a078c163004a4e4c3b08757025e1f7c416877b09061d3c0a584490b0a3f440788ef282c70114214886882c3) (ReplayFast.packedGroup 6 0xcc400a80bb1fca04b41538108825b0cc435a8a7909da13a42bc90d88177191453b8fff1fb206047ca81651641022e35b80371df64d7c90240378cd600dc05d4061804600a402dc05b1d12018474681d91d29016e02d86bb0259016e0db805b00c3022c74a80311d1619140308dcf119a008474380db1d21022e0ea8e8880c305cc4078461241a13b44c58e8b01163a3c7298061008206247468e91047e3a54615883b0332219459c81b68313022c74781311d2905ce74a808b1d1e04c40958e8c825b02940db405b92b6078c743805b01e606c40b9405b802e394c0c4812d101e10ec01d8a2d00b506260f18e8712b6373c0c481739d22077c0b9804083bf077c74641e392b61adc046804103c6394c05d866b06420a9c58b8e9083c703cc0d892051d21077e0458e8f03163a520ecc08b1d1e16140ab80511d1507560ea80311d1507560cc808b1d1e29a40db41c38d3a07ba0dec6a30379016611f8058837b068c04541b7836e063c74940ab8156007a0dbc06d0005031631082aa811706f40628dcf0d6a291474489cb1d163a540458e90818b02a47448e910d6a3a5411c80c51ca606dc74681e910ea08540dec0731d25031674a891b0552031474385791d260cc409941b79d2208e474a89cb1d1600ac85a80f91cc5030609780c11cb106260108188836300ac0c28e8a83470a4c00f418d893a019c2cd8d52831708042c2818a8313006c74540e583123be40c6844301c905862c2835481cb3be477d80e51dee3bfc4e58efd264213b427980ad1e01039677b8ef913963bf47718eff00623bec232823301ca058478041899df206240c6c0311df506265de898b1656272c0c68efc830b009c0118ef882db1e74142850903462c4443c4165855e0a3c7fe4161855e070a0abc2750802055a09dd1811d1d03fe08a8e22803f06a400f40d1a67e065200fc0ff0086010400f935700624d9c5de82d905ed007e07f8031008601049b380d1008601040b0801f027628943fa87f70ed904ee00f83f51396010c0209175082e04ec0b28fc502da1efa0b2c043036e01020b0c043008245d420b8e0b17e64d5c40c82d90ec104ee021813b1f810346021804100f60fd48ba816502c2007c06c8faf01a2433a0b2d367008105860208bbd1c0d04ee0218fc9008201ec2338275243617641f284890a7101662388bc300b103fe0d48043030a193c7d0813b1f7205841e880ff17263ef207fc04302c20104279806501fd05860218fb700863efc0b28ee902c217247de416580863efc2c2802902ad05862c2804302c104ee021864f1f7e0f4c7d08041027602d422180650362007c0b2413b808606143278fa109ae062409d81b180863edc35c83d300821d74455866d016206f413885791f7a3eec5098f3a8277010c35c813a832b1f7c3e382312349063e02181a9008106160d481848247173c152812317ee06541a1418581b2061208bc3d30a1e0b0c3218a43022e045418f86288313010c0168029014d0616021864f1f5905ee2c28a6482db35f440c4163854e11840bd40d1847211a4000875723ca21c484087db0cf603441de415f805a4ac2002c06300090576008811282b30ba419d82a480bb004410c81cd08760d9c458805c82a709940d8404f854e2c8a002c189079e45d425380048087010c0fc804e82132a0411c8471040d013e02189cb01b2013c3278109201a40f4094c1cd17364472084c6470c9e013c02180d7139604a4810901f0d6a04240e6866d203a08ac80c821503d221d2094c64f009e010c4e581530252187c0e692ad2239054e027804307a6005410c81cd06ce054c0ae815904b10576144824682b3199421e843f0d6a164c15e4153808605063368108826b19b405b411d854e1baa074c467008d02861e981150552150c050815909f1028615482d70a86028495e40b787a6099a027c0431396036432780b7201a40f4084866d009e40e481a903b01cf1c6c0af8280816f193c02189cb016e389c00f86b5021240743368b5f203102de02180b701ce0054074864f139604746f493a91c89047632789cb003e04741798f212752418a08ed05901b64152074c64f13960f4c085861f01d2054c6fc8e4504f238f2074c64f139603ec82a40e7816e010c1e98015055902de32380431396036405b864f1d4a40f4806833117ca035c788903b207203a415440d781ce047205bc043139602dc06b864f0c3e3a6435a81090cda425480e82052031047603e877503d60db46d440d7816e010c4e5864f0c3e193c02189cb01ae00549b08043139639a435a8109212a19b47ba8763078e017a084c3d30d6a1df205bc0a30086272c06b8105016d041e4e58f20820b1ad40da40b79396193c71e8eb104a602dc554905481f7119c21840e787a600543ba811d03d5028e00a804c80872ab4021844301b2028c073864f036640da073c0a30086193c084864f00620f4400a82ad20be3acc1298be51e3e04d40738e3e81d315e407440e79d6602dc554905a8147010c32780a30062005406c900d207a4e3408c8ea48147010c0518031002a046432780e71d322cfc0e640e7802a046407d80e7002a046409a40a3809e193c02180a3002a04640188e271d3202dc1298aa92039028e0218015014503fe33683a481cf193c0188e59271a3c92051c64f0232191c051803101ad)))) (q (q (ReplayFast.packedGroup 6 0x6e03d8027025e006c6f441299fe604ac7fa812d06420ccc094412d82563fd406b8ff1025a1f7c87a807c825b20ac857908f033a3f8a095c58b066a31ac455882b215e112423084651fc62e9c0ce8ff081e303c47fb41298fea3f5a076c23121461ffc076412181a6272c7c9405985de0162080c031027e001207cc017021503a60af802b2415031e00f8fd6816f007c002405f80c6379431e811480b31adc11883a9054a0a9c1908d8c80ab08e4099404f832a3e7201fc05f2006031c7ef80591f36191c00a80b7009e3fac0748ff5007e388407c805b23d249dc7a9801b01660c840b7805508ce08848ab40f980b23e6c00a864701d23fd402f9003018e3f7c05b8c4f03a214847a99275113103a680380c71fbe02dc0278feb00b23e6c2328c151c4204a480540c780b22ab47cd40b7a016001405b8fdf07a24e1c06383ec816f01647cd8647066200140188ff500b23e6c05b8e210042005405940b780b23e6c00881d480bf017c7a989cb1fea013c7f580591f36402c05b80270042016c7108011039a046411580e9000902de3b080c7009e3fac35a80b7200e0f1c9c340c780b2191c7cd405f93963fd40278feb00b23e6c02f8e210022044c026805b02a2001202fc3d300b23e6c02f81ff00b5017e02f80f90009017e4e58ff5009e3fac0fb9006809f01647cd83cd0032401c02f8f53018e272c0278ff5000a0404710810b032e016a080c05902e23e6a063c0591f3605c471080c71fea00848059003200e01647cd864d079a244c06d938707da3f7a063ce212016400c02f8f53200e01647cd8019079a00c4002818b1fbe144c02d801b1225017e06380050062013c7fa805f2006402c2c4876b012a051c3ef84ed02ce42bc24b81551c42163c78040c7a00e01647cd80190c9a031c801858723ea49dc3ef88ab1fbe402c19a876b0e2e1c5411587310cea048464092d109da148460e865f1879031e8058139009e001402c8f9b0c9a014c5d3818302c63f7a05dc3310109016602c8ff50062001480382331ab202ec7f58465018e2eac113933d02021f1c1a581c482032edc11984651756089c1bb933d16de21d40fe81fb0cf6436c25d84b32435031e02c8ff50062001480380bb1fd611941198d5d1ab24cf49228b6f0f8e089411381c504d60ddc1a5931c817701644ad8ff480b3031c7ef80bb200e08cc02c82f91ea64b9c8ca80211e0204ac7104059a00e02ec7f580591ea604b40808feb083a48ba096c021020301340078e2080b3031c7ef90070466450c97387df0fae009c010877f10e20162063d0070d6e00dc902802b1e0102ee002900b200e02ec0638f01019300ac04240c78466089c3ef882b08d235c446c85790552400a05dc32106623f7c35b82a3054e056a05cc4010ec1022e2309248809f013c523900b200e0b547a9405f8472401a027c9cb1fea009c010805b1c42004c15d400580be013c7f2800502ca3fe2027c0051ff202ec7fd4005800a3ff405c8f95009e03247ec400581723e5400281011fc9017e05c8f94809f00140458fe4800b001402780c703123ff2027c0b91f2a3fbc0638198800b3f6405c8f95018e3ff415781991fde06bc02f80051df6013c9af92c8818f02e47ca83d51ffe06dc0d88231038d02e60968fe50172078c0638ff8825b0f540968ffd1ff64c3c11c81eb002a0b340cf41eb83c63fe40968ffd018e3fbc11d8e1b1ff6006c02d8015059a07440058109220a017a0efc64703ab0864957412d837607540968ff883ab3fec35d81d503be3fba0eac4f3002a08ec0d78e1b00be074402d801b24dd031e0dd81d51fca031c10c927d03bd07560458fd9002a3ffc3238331255e08640ea4101846204043ef8227036e3ffa080c1eb00b6040470d8497177a3fba0f5c10123d2386a0b2c9cb1fde05940cc8089009d078e0f181f91fb1078e32389cb1fde078c7f281650022086495783311ffd078e3238fff13963fbc00c817103ab2a440494173855e038a002c9cb1ff2090470d800500b6006c9958172835f06242798fd91b4e1f7c9698ffa831306bc7ca8015031106be35b81d483131adc0458fe503120a8c19081091ff506260458fe5057e3e5415384f31fca08c49879198819305d47ff404f9fb206247fc82411fde06640278efb0056285c276845515f9013e0cc81af0ec22dac27680c9009e2bf20d7c2310332497c27680c915fa0b449c2418984823fbc7ec81af1df600ac0c441af8332150c45e41998332078c7ec81af0f92071415381eb0cd63bea0f5c1e31fb24f1c0d741e39ffa0abc0f141af90823ff40d78efb00564a047fc81e98d7246b20d7c1af03c707143e188651ffa3fec238867d0e363ffa0b2ce1b07aa0592063cf95018e3ff409681df1ff1031e0f18819018d078e5488760818f386c20e80c707bd04b67ca8fff025a3fea0efca691ff90766015804a83ab022c7f28a6d0329022e4a98fff01163fea0e3c2271fca3fec98781091756003c70d41b786420cc43fa8fd883630a9c161827f1fb102f611c932307c2204c3bd908124e647041128a81017a31241bb8c4a817301bc7f7408b9ffa023405d8f950466022c02f930d0171022e0d88f950396022a0d8cf950d6e00dc77d8061240906661198ffa83133ffc14b8ffa82e7256c7f24165a61e30520acc6b702b104b632381c71fb2) (q (ReplayFast.packedGroup 6 0x379420e922f1dfd039e07a80ed01cd03de05380f7231a03d407489cb00361d74080833104024a8c11880408203029c3278f0281ef03a40538293019e040478d8a4701ed040614980a701f6033a07bc01903ea14340c18b15125503d617080a70c9e068407a846102bd03b632780a78526029c06089cb01d2017c78e82e100363c8406d8f24814f03a44e58de909ae010c07b80a681d3272c02f80e91e3a068402f80e913963c8c78e84d71e4203b43238925014e369476b40ed9396017c07481351e3903a602f80e901da03ce0a0819e81db1e24074c293019e017c3278ee3000a061c073c05f000a19b44e58025026a02447688b1f2699017e02f80ed01e62bfc07480e7020237c40bc8f30820303b407d805e81e7191c02f40ed80be191c02f804301d2039c076801102d63792076c05f0086039c0768ed101e603fe049803a81db017c02180e901ce0cbc93b80b31056101c42f8efe81d303a402f804303023bda074c0e900be03ec78d40e9945e017e073864f01fe0a4c07380cf0886272c26b8165020a03a402f800f00720cbc07687d700fd03fe07f829301ce033c327813d1ded03fe14980e7019e03fc3228ef681ff193c07340fba37e076c93540e79396041c0398f2501ce3c8a07cc04103ba380a079c9cb01d20574012405f80560084016805f004903c681a900f1e264104822833100560a52050c01f01423bd2012c0250296016a075c9cb018d02be149801f1fd202bc77b40df83463e4205ac9cb09ae048404d8fe28143026c77b409d837a3a5a04bc9cb037a3a62045c1310009020640983dd00fb10043ab406f89e603c2034c1ed007d01762388ff28077013c4e58ff700ba3c0c01580131fda00ec082800480bb004c7f6804f007603ec002401380ba013c4e58ff70076001406f828f0026016c01f81131eaa01bc7ce822d00d23f8405a8f0280df05c402e4069809e017400989cb1fee00ec00280df00b6044c7aa802b051e00fc116823103d23f8202ec04f007600144e58ff71c4606747f680df00b60f4c07c803b000a013c4e58ff71c46067404e8fec809f013c0348f9d00ba01bc7fb405d80d23e74027803b000a193402e8e23200a00641e680df0042016c08581931ea901a6802804f00d23fdc01d800501be016c1e6801702163d5403e80971c4501f602783cd007600140348ff701be016c00b9005021603fa034c04f0076005c03e805b0116388c120811b08561b5403486310422012a03ecbbd009f3fb4802803b000a013c7ce801508ce02047fb8101033200fc02d800b00fa090411591571c4502060408e23043249f40d8408180760674002404fa00a06bc01f803b000a03ac804403b814200ec802804f1fda0204239816c807740240e08fed0142053c02d802700763d5411c92e7021a3f8201dc03b03823fb201dc0670076135c05083f501e63e740c680fc807706cc02d81c11fda30bc80484610076388c98080cd1f39070602780a0836702840a781b281e700ec07941b39fda013e02784712011013e02783dd082e107471181b31f3a073410c80110456046402d802700021ddc8f8404f90320fd460a87611c46009c02d81190022013c7ce41b788ce0fea0d9c3f5009d06c60d7803e833306647aa801503a104067fb89cb020106660cc8146835f135c5348100835b272c0d94185a632007a074c3f501d100960128184834b010c16c419f80860012080cff702024012079cff7200a03cc7818e230042067c01f419d883a00843b0881923864022045c08b1105025e010809681bf02a4052900501e63c0c242803f034a3e7406f819d1c450696013819f80b21b747f040f381e6388c294802b241e4832079c0f31f3a182c0158c2b09da402414a92c9092e0c8415387c71b6e2bf47f08173007d03ce804860b003230ac276908908c23074017802b01e610e411c87570ef649fc36b419d94c240220ccc5870272055c7fb41398b0e09f207fc1911ea902860188ff6809f3fdc1e880ff014200fc35781bb0eba4024118804f08e204e47f040a19fee4024238823f033230545348e23200a003c050843300563c0a0ccc3d1033203fe010802700b6019407f4199850606b47114189832200120b3c3bf076e091c5f341659dc6033c05341638c9e0012072c01f1de903060728ef48037006c060415f9e0600fc77f81558e3608e4863828082a30ecc022414780620012057c0af1fce1ae44e58fe301df08cc01591ac815f051c057814501dd02be7f180af007e190c093800513fa1f7c13b8fec81df03bc0a3c1471ded03be7ea914b0fba03bc7f64147846605447ea92e7232a00747f181471c2d054603d8e17015e00fc0a8802b00c24d9c7f140af846602bc7f641518d6648120a3c0311b7e001209fc01d240901ee01b8ef7003a04fa01ec8cd0c8e3e447f4823307a219b4081803f00f602c425080f508c2170412284810d52132434b824d1fda2e5c1de81a50e9a1c6c5e3803d178904fe35b9204815b110c14982411c0602b470b818b1c4502b61ea84430526090470b8e1f264213b427980ad007d04be2218293048211a41198139267a04bc70b41398f8e21d40e081c50cf607cc157869d049600fa097c3f510564684223937701c904b64e580091fb5023e234815b1136023a095c1590c6e18bc0f3800f0672038410d92f70cc9) (ReplayFast.packedGroup 6 0x193c006402b801a010c4e58143002306a4006c00300760194008800300563e644e58ff3001a3fa404d8fdd04be06dc3ef400d80ca110c001801100563e64118828f007e003403180390fda01c47ee400d87a6005c0064065800600ac00280b100ca167405f8018805702a4015405fa0fe21dc3e4876300cd00ae00882450006017c01482390056037c53a8069088611a4224847b011215e401f930b00d600e45c3803b0da24c1a035c00301be00dc05740698006017c014802b007a0012015c23900be00a40088003005602d405b803b016201945bd8579006a0cd40998117007d017e02f800300222a043eb90a30076000c04c817302aa11c47c840118006004400080d7007e00ec034805f03e20152034c0030076272c7f9806902e202cc1004069800601a47f4405f8006017a01ac00313963d240158f4a802300d4008811300d605c400c406b806a05c410c8caf0051006600189cb1fe63fa400c8f508053000c0148fd4806b060400180bb0006272c01a8fdd1fe6387c7f48021041d00d60018035155a3f5201ac0290d720f1c3b18a81005b0c845114029800600ac07540038d46000c8bb80290412033a014c02900021a8c4e5802d01524032016c9cb0d4600a4000800305c240648bb80dd04123e82001c0030052000403b8079005a027401480010d46404c35a89cb0c8e1e240cd8e25032e03c2016c07700f200a400080030d461ad40eb807d005a40c474f80851ebe01ac01a902502fa1074242921a80fb00ac03b4079945e000a03bc003030200a400086a313964074810800301ae407c38d8077201a4b2c126814880ef272c8108e27203e407404b900d08e21c6c53d878112b901a6323804300020b5c154813509da15e41d081e2806b010c7ee87891c5900b67ee80291e1500ae0158019005a13dc03483bd006a2a02034c23908e21f7c3eb877f10e249cc03c895d0cf631243908176806b11c403b8377005600b427b864f047211c400c927300f209b41a781690f521ebc3f187691596095c6248a7b006a1732016c64f047211c41f09323017a204c40c877b005a49ca015c471047200ac5ed80790ef601f2015c02b08e201a44ae8875102e2e641ee4069847211c403485bd116e30543b4808107ba17349178813004e1dec32b9272810316f445b8acb0ed211c460a8239083200d455492730efe21d4300867a806b08e401a87df0fae460443886570cf500d611c83bd006a1d7443a8c490cf501a611c8471010249cc03485cd0cf602e443b408188e201de3bd808080d311c403483dd00ee020c540407788e201a41ee807701072e643ef40778e1a1c3c238806907ba106c1de8aef097e1d0c2dc81a7010e020c624888510ce45541fe85ea80d309ec409881921020ef4540828106ee007c624887b0fc6455412b402b847211c41f09323102620643bd908110ca49cc03c895d04f612fc0158281003e02f4016d155074500ae2de88b70ed2455460a80c2803300b4014802d0d46000403480cf1e1e40c4015875d10ea0062016c06900ee010c016801f25ce08e41188fd080ef00ec034c0690b16055a034c06900ee1ae448d82ef0a86048a03bc4d7066a029c11c847115021f7c3eb877f102e21c403b807907ba0f844ae867b097a16e420d871b04f613ec8ef8846814f01a4053801f00523f72053c0a701f603ca05dc14103c502ce24b8e1e814f033c3278f99045a0266039803e80d301a40008335010a3c2c0728a81019e1f7c40b89430f12379a042c335003e00ac13090b5010a093411582391f4e02647ee40698d46058c351833503461ae40538a810fae21c44ae871b00d1029e19a81a30d723bfc015808504d23e6204cc647041222240e481ce80cf038c065807e80530264062402391e620ac100401b83023e3a000c2930052000403680ce803308e4238922f0cf6105c0e14001814e00a400d8293139602ec06d8fbf01ce008c000903d148e006430f80b28003272c00d80290176036c0538fbf0046418c0008777139608e423892e725463de419080670b3a06e2011c023003a3ae4722801127c5039e4e580db017600a400d8293124a418c30f82392546202c01182d117be3ae206dc9cb0052029c073801a8177029c014801b139602ec06d80e7866203ec41182031c11036e05380290036272c7df86b513961e245178e45207a00740da40bb939641644e580a71f6e03ec01440a780e600a44e5823104ba456c168915320c900a600d80a70176036c07380290355039e02189cb008202c42ce81851e75036e32780bb8036039c074802b01763e6406d803a817700ec01580ba81d3050405340e781ce272c074833101da4a8a074c9cb1fed039e4e580a700360f4c012801d00ca045470c40a78036272c05380e7000a03a47c980f51e9603dc012801d15e2044a07bc9cb0eba00ec10081051fc503d64e58129007503b611c8ff281d3272c05380e7046201cc01f82af13ea3fda073c01b00520b6c02180a713961d743f7913d01ce2cec7df40e78086272c0d480731f79029e039801b02c6029c01580150086191c07f40a78c9e00ac05386b51f321d841e38a451f21029e327803f00562c7402fc3310075006e02f80a70036058c02f801b014e0a4c06780fb1e55006e00d8293014e0504067401b81ea03a44e580f70036029c07380410086))) (q (ReplayFast.packedGroup 6 0x360058009000e3e3c0a3800101a602b40bf846700660b12005c00f000a0034004800b000e004400980d10081004e0008009001a003c002800722ea105c00c827480231acc01d817b007d003e0188006801b001c0a380010016034c00480070d6e0342005c007028e000400a800b007e0afc004803b02f6400401681088013003400180091e92003c7ea8007079e051435b8ef7155a3e440258061003a077470b4009801a004402d8003000e002401880050b0e36fc0b78e168023000c0068007001200c40028587189e148491b84691fd1003e001800d000e00c409b8004801b010c00180ab03523ed2004c0011fce010c00f80090359001e003800d0c9e010c0558fbe801b06a4003c001000e000c007800d1fce3f6c0088005036e00043ef801b0026089a00dc00104724002008c0011fb60f443368103007e0044069803b0662006c54090008037000400a87df023204ea008c00100410036000800f000e000c008801b1faa3e4400683d10cda040c01f802182ea013a006c0011f22013c002825f001a1f7c20493ac8037003c534803f0c860004093800502ae00662c2804e8023000c003800f002a00440008fd50c8e006470b80210126013a00cc0010026077a008ca69007e0b3457e84ed14cd003e0008007018e3fc40018fe300223e4c00c8005001e119c7fb803f0662058200cc0111f26005400380c700063f8c0518f4b1fe6005e1978239023a0422008c001000e031c00880138662013a008c0031fc6001c063823116da0a9c03f82311fe601740848bab15d5001e0008003000e068c0028011144a1fd4111832100263f8c7f88f930b6e3fda009c0110fea0c8451282230b92001c0d18003000a1adc00981b70fbe06545408f988027037c0648ef68023068c00380030d6e00fc0078aad0022037c02c81d91ded00460008aad0006001c0d1803f001e001435b801101a606dc0ca4011800e068c001803f14d2003e00080051fc601bc7f84007800e1adc0d1800f1c322ab47c98ff3006e04fc77c400f955a001c0d18011001e01d401f84f324be004c7018f9908e202f2009c01324de387a009c6b7013e205c0ca4011800600f470b8aad1fd201ec020400f8002068c35b8ff1155a400406980ef006e3bf2003c00f0232001c11e8040800f003c08c80590d6e0094025400381b2005c00188fb0022001c4c5843b10d200fc00c8013018d006611681731e961f1c3e181cb0efe20ac8408ff300b60134106800480270004003801101b2000c47d898b1fe210ec0dd8059021e1adc02580250256047c0c48038800f004400188fb01b2001c7c98b2f008100460018171000603640098041023e0042009c0d9000623ec21d8869003200fc157827f0025006600080d9000623ec118920d0a3210ec4348645048a005c009801920023f74466808a803300fc00987290e362f141fc83fd17aa10945eb4011800223ec002802f079a034c07c81910071001e0b880038002005c0a880d9002e000c003801111ba006407e80490c8a006c02d885b0cda1cec24e85ab0d261a6c32e865b12d2103c60e86f509da1484913401b802e0464008401982320102008c95b0002036402780d90032001c0088f93011a031a008c019000e000c06c80111c06023470a401181b2004200cc003000e0364002801303163e4c440800c80230084006c1250009001e4ad80d9001a001411881bb0006004c0038039012a0354023400781b200340028007037e016a003c0d9014a00fc009817510b6001c35b804a800f036470a80071fb900361188645002e03640528013007e05d40a7805b10b642d4466804d1e8d000e00080d900063d3c00680d3000203640468fdb019a004423090890ea210dc800842108d2063400240118002004c01f81552001003600080d900063d3c00080d9046206ec3228e1d002e0294009803f02ea3f6c0ac86b703ce0ce4466805901c20014145824520021aac234808f02b61c6c02d82a7029a2f440a98adf03e64ebc14840038002036470e800301a608c44ad8ff1239242d4009400381b2005c04680010c8a3f6c93b8497146e3fc2000c00d031e000c00c8005001a016c0548011139600047f98fe9004e1214011809b1fb900060018073007e1ad400c8005001a016c00880a9003611941e3843100024c14050401b80060064002800d00b602a44e58fe3090a009c008803b00461c6c02f8fd4803302a4008800d000619b4171803f012200ec00c8b7900363d247ea891b015d006e0088003007619b4171803f00322de438d8233015200a400d887712b900660548018804700040f89096803700443e48763038a032c1134011801a01040218003002a004432681110a1a2e9c60e801b000a291c0fa80bf02ce24ac228844f0aea13942d5849900ae14f4878401b800600340208043002200ec5d384610c9a014c06b803f00b6272c00d802302aa3fca008c0030086003402d89cb00223fcc0138aad1fba000415485790032018c00240198cda024400c4011955a000c02180d7007e004400082a90af200ac002866d012200d401d832f00a900ae00082a90af2010c001800d00b6272c0158d671fc5018e242909680570004154857905ae13b45964011808600a2006c011001a010c4e5802b00c63efa015c00d003e0cc40158239258e07840f290c080c7) (q (ReplayFast.packedGroup 2 0x3400881d3000a119c019800507ea03040bf801d1c2a04bc70f4011801a002c0048007006206ec0028039027204b2006c001001a00540058009000e003c00280130022016c0e880191fb63d3c00b900080330004028804e80270004003800b001e09040028e15015a3872008c009001e00142339299000d) (ReplayFast.packedGroup 1 0x800300da0112001c0070012000c00781a9034609040218041000a4d5c0d24005808245d420b817f245e3f0a001c0070062000c00380090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36938 : (runProg 6 (evenMask 217) (s36938,get4 s36938 0) p36938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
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
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6273 := (m.poolC false [10, 53] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h116 h118 h119 h123 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s36938 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3614,(R Z7613 u118 118),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z1011 u52 52),Z4630,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u51 Z1775 51),Z5693,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2457 48),(R Z6792 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z307,Z3829,Z307,Z307⟩,⟨(R u96 Z1235 96),Z4829,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z1976 u70 70) u118 118),Z6112,(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R u119 Z2816 119),(R Z7090 u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z530,Z4064,Z530,Z530⟩,⟨(R u32 Z1419 32),Z5094,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z6338,Z2165,Z2165⟩,⟨(R Z3078 u52 52),Z7329,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z746,Z4322,Z746,Z746⟩,⟨(R u32 Z1579 32),Z5265,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2309,Z6540,Z2309,Z2309⟩,⟨Z3380,(R Z7467 u125 125),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7704 u125 125),(R u1 Z92 1)⟩,⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z1843 u52 52),Z5797,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2480 112),Z6815,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z336,Z3864,Z336,Z336⟩,⟨(R Z1304 u73 73),Z4912,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u119 Z2019 119),Z6142,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2862 u52 52) u55 55),Z7125,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨(R Z563 u67 67),Z4130,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1466,Z5143,Z1466,Z1466⟩,⟨Z2189,Z6368,Z2189,Z2189⟩,⟨Z3176,(R Z7365 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z775,Z4386,Z775,Z775⟩,⟨(R u32 Z1630 32),Z5310,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2343,(R Z6600 u125 125),Z2343,Z2343⟩,⟨Z3443,Z7513,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3706,(R Z7743 u118 118),(R Z163 u2 2)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4761,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨Z1866,Z5859,Z1866,Z1866⟩,⟨(R (R u113 Z2521 113) u115 115),(R Z6851 u118 118),(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩⟩,⟨⟨Z372,Z3882,Z372,Z372⟩,⟨Z1342,Z4957,Z1342,Z1342⟩,⟨(R u112 Z2058 112),Z6257,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,(R Z7151 u125 125),Z2962,Z2962⟩⟩,⟨⟨Z634,Z4182,Z634,Z634⟩,⟨(R Z1515 u125 125),Z5192,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨Z2230,Z6409,Z2230,Z2230⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7406 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4478,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5462,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),(R Z6705 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3488,Z7539,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3759,(R Z7788 u118 118),(R Z192 u67 67)⟩,⟨(R u119 Z1192 119),Z4785,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1924,Z5986,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7068,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z502 74),Z3998,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u123 Z1390 123),Z5062,(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6298,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3031 123),(R Z7306 u125 125),(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨(R Z667 u73 73),Z4234,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1547 96),Z5228,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),(R Z6446 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3327,Z7441,Z3327,Z3327⟩⟩,⟨⟨(R u51 Z954 51),Z4550,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5536,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6764,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3525,(R Z7587 u125 125),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R (R Z7626 u118 118) u125 125),(R u65 Z29 65)⟩,⟨(R u116 Z1019 116),Z4662,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u51 Z1785 51),Z5712,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u48 Z2466 48),Z6797,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z317,Z3842,Z317,Z317⟩,⟨(R u96 Z1242 96),Z4854,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2002 u55 55),Z6118,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2823 119),Z7097,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z534 u9 9),Z4078,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1426 32),Z5101,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),(R Z6347 u125 125),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u116 Z3092 116),Z7345,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z761,Z4338,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5277,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,Z6560,Z2314,Z2314⟩,⟨Z3394,(R Z7480 u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3666,(R Z7711 u125 125),(R u1 Z102 1)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4736,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u116 Z1847 116),Z5809,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2484 112),Z6831,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z346,Z3870,Z346,Z346⟩,⟨Z1309,Z4921,Z1309,Z1309⟩,⟨(R u119 Z2023 119),Z6158,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7130,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,⟨Z1478,Z5147,Z1478,Z1478⟩,⟨Z2204,Z6374,Z2204,Z2204⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7372 u118 118),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4402,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1639 32),Z5368,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2347 u125 125),Z6620,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,Z7519,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z179,Z3715,Z7751,Z179⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z4767,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5866,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2556 113),(R Z6862 u125 125),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z389,Z3886,Z389,Z389⟩,⟨(R u74 Z1350 74),Z4996,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z6264,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7164 u118 118),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4202,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1519,Z5203,Z1519,Z1519⟩,⟨(R u123 Z2234 123),Z6414,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7413,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z923,Z4494,Z923,Z923⟩,⟨(R u96 Z1657 96),Z5474,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6732,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3496,(R Z7547 u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3763,(R Z7802 u125 125),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1203 32),Z4802,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u6 Z1934 6),Z5998,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7073,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4010,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u123 Z1399 123),Z5067,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨(R Z2134 u73 73),Z6308,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u123 Z3038 123),Z7311,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨(R Z694 u10 10),Z4262,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),Z5237,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6498,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3335,Z7446,Z3335,Z3335⟩⟩,⟨⟨Z967,Z4574,Z967,Z967⟩,⟨Z1758,Z5557,Z1758,Z1758⟩,⟨(R u48 Z2411 48),Z6770,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,(R Z7592 u118 118),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3633,Z7690,(R u65 Z64 65)⟩,⟨(R u116 Z1024 116),Z4690,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5738,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2472 112),Z6803,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3849,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨Z1250,Z4875,Z1250,Z1250⟩,⟨(R u119 Z2009 119),Z6127,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2833 119),(R Z7102 u118 118),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z538 u9 9),Z4090,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1440 96),Z5107,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z6352,Z2176,Z2176⟩,⟨Z3121,Z7353,Z3121,Z3121⟩⟩,⟨⟨Z765,Z4354,Z765,Z765⟩,⟨(R u96 Z1603 96),Z5293,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,Z6570,Z2326,Z2326⟩,⟨Z3425,Z7491,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z146,Z3683,(R (R Z7726 u118 118) u125 125),Z146⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4742,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨(R u116 Z1852 116),Z5814,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2508 113),(R Z6838 u125 125),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3874,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1322,Z4926,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z6234,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2927 113),Z7137,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z601,Z4160,Z601,Z601⟩,⟨(R u21 Z1484 21),Z5160,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u123 Z2218 123),(R Z6384 u118 118),(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨Z3211,(R (R Z7391 u118 118) u125 125),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4418,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1645 96),Z5432,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),(R Z6628 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,Z7524,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3724,(R Z7767 u125 125),Z184⟩,⟨(R u21 Z1159 21),Z4771,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1906,Z5883,Z1906,Z1906⟩,⟨(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),Z7053,(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59),(R (R (R (R u51 Z2600 51) u52 52) u55 55) u59 59)⟩⟩,⟨⟨Z404,Z3980,Z404,Z404⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨(R u112 Z2074 112),(R Z6276 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z7294,Z2991,Z2991⟩⟩,⟨⟨Z652,Z4214,Z652,Z652⟩,⟨(R u32 Z1523 32),Z5213,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),Z6422,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3317,(R Z7418 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z932,Z4518,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5479,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2390 112),Z6737,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3512,(R (R Z7560 u118 118) u125 125),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3810,(R Z7824 u118 118),(R u6 Z267 6)⟩,⟨(R u32 Z1212 32),Z4806,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u6 Z1943 6),(R Z6012 u118 118),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2749,Z7079,Z2749,Z2749⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4030,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1403,Z5071,Z1403,Z1403⟩,⟨Z2141,Z6315,Z2141,Z2141⟩,⟨(R u123 (R Z3047 u115 115) 123),Z7317,(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨(R Z721 u70 70),Z4282,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1561 96),Z5256,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),Z6504,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3351,Z7453,Z3351,Z3351⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4590,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1762,Z5624,Z1762,Z1762⟩,⟨(R u112 Z2430 112),(R Z6778 u125 125),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3561,Z7598,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3641,Z7697,(R u65 Z71 65)⟩,⟨(R u116 Z1031 116),Z4720,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,Z5746,Z1819,Z1819⟩,⟨(R u112 Z2476 112),Z6809,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z329,Z3860,Z329,Z329⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4906,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2015 119),Z6132,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z7119,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z557,Z4118,Z557,Z557⟩,⟨(R u96 Z1451 96),Z5138,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6361,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3158,Z7359,Z3158,Z3158⟩⟩,⟨⟨Z771,Z4370,Z771,Z771⟩,⟨(R u96 Z1607 96),Z5305,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2334,(R Z6581 u118 118),Z2334,Z2334⟩,⟨Z3434,(R Z7496 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3699,(R Z7736 u118 118),Z158⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4757,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u116 Z1858 116),Z5837,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2516 113),Z6845,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u6 Z356 6),Z3878,(R u6 Z356 6),(R u6 Z356 6)⟩,⟨(R u74 Z1336 74),Z4935,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),Z6250,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),(R Z7144 u125 125),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z618,Z4170,Z618,Z618⟩,⟨Z1498,Z5184,Z1498,Z1498⟩,⟨Z2226,(R Z6400 u125 125),Z2226,Z2226⟩,⟨(R (R Z3236 u55 55) u59 59),Z7401,(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4438,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1649 96),Z5457,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z6652 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3463,Z7532,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3741,(R Z7775 u125 125),(R Z188 u67 67)⟩,⟨Z1180,Z4777,Z1180,Z1180⟩,⟨Z1919,Z5966,Z1919,Z1919⟩,⟨(R u116 Z2671 116),Z7059,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3988,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1372,Z5057,Z1372,Z1372⟩,⟨Z2084,(R Z6290 u125 125),Z2084,Z2084⟩,⟨Z2996,Z7299,Z2996,Z2996⟩⟩,⟨⟨Z659,Z4222,Z659,Z659⟩,⟨(R u32 Z1533 32),Z5218,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6437,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3322,Z7435,Z3322,Z3322⟩⟩,⟨⟨Z941,Z4534,Z941,Z941⟩,⟨(R (R Z1733 u33 33) u50 50),Z5499,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6741,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3519,Z7580,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3823,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u32 Z1219 32),Z4812,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1972 u70 70),Z6106,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨(R (R Z2756 u50 50) u53 53),Z7085,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z519,Z4054,Z519,Z519⟩,⟨Z1407,Z5088,Z1407,Z1407⟩,⟨(R Z2158 u10 10),Z6320,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3052,Z7323,Z3052,Z3052⟩⟩,⟨⟨Z737,Z4298,Z737,Z737⟩,⟨(R u32 Z1575 32),Z5261,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,(R Z6529 u125 125),Z2295,Z2295⟩,⟨Z3373,(R Z7460 u125 125),Z3373,Z3373⟩⟩,⟨⟨Z992,Z4606,Z992,Z992⟩,⟨(R u51 Z1771 51),Z5658,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2434 112),Z6784,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3579,Z7605,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7615,(R u65 Z20 65)⟩,⟨(R Z1014 u52 52),Z4634,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u51 Z1782 51),Z5704,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2458 48),Z6793,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z308,Z3830,Z308,Z308⟩,⟨(R u96 Z1236 96),Z4848,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z6113,Z1977,Z1977⟩,⟨(R u119 Z2817 119),Z7092,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z531,Z4066,Z531,Z531⟩,⟨(R u32 Z1420 32),Z5096,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z6340,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z7331 u125 125),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z747,Z4326,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5266,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2311,Z6544,Z2311,Z2311⟩,⟨Z3384,(R Z7469 u118 118),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3658,Z7705,(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4733,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1844 u52 52),Z5798,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2481 112),(R Z6817 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨(R Z1305 u73 73),Z4913,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u119 Z2020 119),Z6144,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2864 u55 55),(R Z7127 u125 125),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4134,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1472,Z5144,Z1472,Z1472⟩,⟨Z2191,Z6370,Z2191,Z2191⟩,⟨Z3181,Z7367,Z3181,Z3181⟩⟩,⟨⟨Z777,Z4390,Z777,Z777⟩,⟨(R u32 Z1634 32),Z5312,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R Z2344 u125 125),Z6602,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,Z7514,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3708,Z7745,(R Z164 u2 2)⟩,⟨(R (R Z1143 u85 85) u118 118),Z4762,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6853,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z378,Z3883,Z378,Z378⟩,⟨(R u74 Z1343 74),Z4958,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2061 112),Z6258,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2965,(R Z7153 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4194,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5193,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u123 Z2231 123),Z6410,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7408,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4482,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5464,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),(R Z6706 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3491,(R Z7541 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3760,(R (R Z7790 u118 118) u125 125),(R u65 Z231 65)⟩,⟨(R u119 Z1193 119),Z4799,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1925,Z5990,Z1925,Z1925⟩,⟨(R u116 (R Z2676 u115 115) 116),Z7069,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z503 74),Z4000,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1394,Z5063,Z1394,Z1394⟩,⟨Z2110,Z6300,Z2110,Z2110⟩,⟨(R u123 Z3032 123),Z7307,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨(R Z669 u73 73),Z4236,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1548 96),Z5230,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),(R Z6448 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3328,(R Z7443 u125 125),Z3328,Z3328⟩⟩,⟨⟨(R u51 Z955 51),Z4554,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1749,Z5537,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6765,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3536,Z7588,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,(R Z7631 u125 125),(R u65 Z30 65)⟩,⟨Z1021,Z4666,Z1021,Z1021⟩,⟨(R Z1787 u33 33),Z5720,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2467 48),Z6798,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z319,Z3845,Z319,Z319⟩,⟨(R u96 Z1244 96),Z4859,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2004,Z6120,Z2004,Z2004⟩,⟨(R u119 Z2827 119),Z7098,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R Z535 u9 9),Z4080,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u32 Z1430 32),Z5104,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,(R Z6348 u125 125),Z2170,Z2170⟩,⟨Z3108,(R Z7348 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z762,Z4342,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5280,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,(R Z6566 u125 125),Z2315,Z2315⟩,⟨Z3395,(R (R Z7482 u118 118) u125 125),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3668,(R Z7713 u118 118),(R u1 Z103 1)⟩,⟨Z1095,Z4737,Z1095,Z1095⟩,⟨Z1848,Z5811,Z1848,Z1848⟩,⟨(R u112 Z2485 112),Z6832,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3871,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1312,Z4922,Z1312,Z1312⟩,⟨Z2025,Z6160,Z2025,Z2025⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7132 u118 118),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4152,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u21 Z1480 21),Z5148,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R Z2212 u59 59),Z6376,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7376 u125 125),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4406,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1642 32),Z5414,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,(R Z6625 u125 125),Z2348,Z2348⟩,⟨Z3452,(R Z7521 u125 125),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z180,Z3716,(R Z7753 u125 125),Z180⟩,⟨(R (R Z1147 u70 70) u118 118),Z4768,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5870,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2557 113),(R Z6868 u125 125),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z398,Z3974,Z398,Z398⟩,⟨(R u74 Z1352 74),Z5001,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),Z6266,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R (R Z7166 u118 118) u125 125),Z2984,Z2984⟩⟩,⟨⟨Z646,Z4206,Z646,Z646⟩,⟨(R u32 Z1520 32),Z5208,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2235 123),Z6415,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7414,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z927,Z4506,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5476,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z6733,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,Z7549,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3764,(R Z7809 u118 118),(R u6 Z261 6)⟩,⟨(R u32 Z1206 32),Z4803,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1936,Z6000,Z1936,Z1936⟩,⟨(R u116 Z2680 116),Z7074,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4014,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1400,Z5068,Z1400,Z1400⟩,⟨(R Z2135 u73 73),Z6310,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u123 Z3041 123),Z7312,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨(R u74 Z703 74),Z4270,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1558 96),Z5242,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z6499,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3337,(R Z7448 u118 118),Z3337,Z3337⟩⟩,⟨⟨(R Z984 u115 115),Z4578,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1759,Z5586,Z1759,Z1759⟩,⟨Z2427,Z6771,Z2427,Z2427⟩,⟨Z3557,Z7594,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3635,(R Z7692 u118 118),(R u65 Z65 65)⟩,⟨(R u116 Z1025 116),Z4702,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5743,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6805 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3854,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨Z1254,Z4900,Z1254,Z1254⟩,⟨Z2010,Z6128,Z2010,Z2010⟩,⟨(R u119 (R Z2834 u115 115) 119),Z7104,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z544,Z4094,Z544,Z544⟩,⟨(R u96 Z1444 96),Z5110,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6357,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3128 u57 57),Z7354,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z766,Z4358,Z766,Z766⟩,⟨(R u96 Z1604 96),Z5298,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z6572,Z2328,Z2328⟩,⟨Z3427,Z7492,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z147,Z3684,(R Z7731 u125 125),Z147⟩,⟨(R u21 Z1102 21),Z4751,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1853,Z5815,Z1853,Z1853⟩,⟨(R u113 Z2509 113),Z6840,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3875,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1325,Z4927,Z1325,Z1325⟩,⟨(R u48 Z2038 48),Z6237,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2928 113),Z7138,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4162,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1485,Z5161,Z1485,Z1485⟩,⟨(R u123 Z2223 123),Z6390,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R (R Z3233 u55 55) u59 59),(R Z7396 u125 125),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4426,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1646 96),Z5434,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),(R Z6634 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3458,(R Z7526 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z185,Z3733,Z7769,Z185⟩,⟨(R u21 Z1160 21),Z4773,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1907,(R Z5951 u125 125),Z1907,Z1907⟩,⟨(R u116 Z2666 116),Z7055,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R Z405 u70 70),Z3982,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1362,Z5053,Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z6281,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2993,Z7296,Z2993,Z2993⟩⟩,⟨⟨Z653,Z4216,Z653,Z653⟩,⟨(R u32 Z1530 32),Z5214,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),Z6424,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩,⟨⟨Z933,Z4522,Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5480,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2399,Z6738,Z2399,Z2399⟩,⟨Z3514,(R Z7565 u125 125),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z3813,(R (R Z7826 u118 118) u125 125),(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,⟨(R u32 Z1215 32),Z4807,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨Z2750,(R Z7081 u125 125),Z2750,Z2750⟩⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,⟨(R u123 Z1404 123),Z5072,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2144,Z6316,Z2144,Z2144⟩,⟨(R u123 (R Z3049 u115 115) 123),(R Z7319 u125 125),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z724,Z4286,Z724,Z724⟩,⟨Z1572,Z5258,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6506,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3352,Z7454,Z3352,Z3352⟩⟩,⟨⟨Z989,Z4594,Z989,Z989⟩,⟨Z1763,Z5645,Z1763,Z1763⟩,⟨(R u112 Z2431 112),Z6779,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3564,(R Z7600 u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3644,Z7698,(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),Z4722,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1820,Z5749,Z1820,Z1820⟩,⟨(R u112 Z2477 112),Z6810,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z330,Z3861,Z330,Z330⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4907,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2016,Z6133,Z2016,Z2016⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7120,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4122,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1452 96),Z5139,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2181 74),Z6362,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3163,(R Z7361 u125 125),Z3163,Z3163⟩⟩,⟨⟨Z772,Z4374,Z772,Z772⟩,⟨(R u96 Z1608 96),Z5306,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,(R Z6582 u118 118),Z2336,Z2336⟩,⟨Z3436,Z7498,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,Z3701,Z7738,Z159⟩,⟨Z1108,Z4758,Z1108,Z1108⟩,⟨(R u116 Z1860 116),Z5845,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2517 113),(R Z6847 u125 125),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u6 Z357 6),Z3879,(R u6 Z357 6),(R u6 Z357 6)⟩,⟨(R u74 Z1339 74),Z4936,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),Z6252,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7145,Z2946,Z2946⟩⟩,⟨⟨Z621,Z4174,Z621,Z621⟩,⟨Z1504,Z5185,Z1504,Z1504⟩,⟨(R u123 Z2227 123),Z6405,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u123 (R u119 Z3254 119) 123),Z7402,(R u123 (R u119 Z3254 119) 123),(R u123 (R u119 Z3254 119) 123)⟩⟩,⟨⟨Z883,Z4446,Z883,Z883⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),(R Z6680 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3464,(R Z7534 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3756,(R Z7777 u118 118),(R Z189 u67 67)⟩,⟨(R u119 Z1181 119),Z4779,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1920,Z5970,Z1920,Z1920⟩,⟨(R u116 Z2672 116),Z7060,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3990,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1374,Z5058,Z1374,Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6292 u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2997,Z7300,Z2997,Z2997⟩⟩,⟨⟨Z660,Z4226,Z660,Z660⟩,⟨(R u32 Z1534 32),Z5224,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6438,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3323,Z7436,Z3323,Z3323⟩⟩,⟨⟨(R u51 Z943 51),Z4538,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5501,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2404 48),(R Z6743 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,Z7581,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z300,Z3826,Z300,Z300⟩,⟨(R u32 Z1221 32),Z4816,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z1973 u70 70) u118 118),Z6108,(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7086,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z521,Z4056,Z521,Z521⟩,⟨Z1413,Z5091,Z1413,Z1413⟩,⟨(R Z2159 u10 10),(R Z6329 u118 118),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3073 u52 52) u59 59),Z7324,(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨Z738,Z4306,Z738,Z738⟩,⟨(R u32 Z1576 32),Z5262,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2303,(R Z6530 u125 125),Z2303,Z2303⟩,⟨Z3375,Z7461,Z3375,Z3375⟩⟩,⟨⟨Z1001,Z4610,Z1001,Z1001⟩,⟨Z1772,Z5671,Z1772,Z1772⟩,⟨(R u112 Z2435 112),Z6785,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3589,(R Z7607 u118 118),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R Z7617 u125 125),(R u65 Z22 65)⟩,⟨(R Z1015 u52 52),Z4642,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1783,Z5706,Z1783,Z1783⟩,⟨(R u48 Z2460 48),Z6795,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z309,Z3831,Z309,Z309⟩,⟨(R u96 Z1238 96),Z4850,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1990,Z6114,Z1990,Z1990⟩,⟨(R u119 Z2821 119),(R Z7094 u125 125),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z532,Z4068,Z532,Z532⟩,⟨(R u32 Z1424 32),Z5097,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2167,(R Z6345 u125 125),Z2167,Z2167⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7343,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z748,Z4330,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5267,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,(R Z6550 u118 118),Z2312,Z2312⟩,⟨Z3385,Z7471,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R Z7707 u118 118),(R u1 Z100 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4734,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1845,Z5801,Z1845,Z1845⟩,⟨(R u112 Z2482 112),Z6829,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨(R Z1306 u73 73),Z4915,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2021,(R Z6150 u118 118),Z2021,Z2021⟩,⟨(R (R Z2865 u52 52) u55 55),Z7128,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z565,Z4138,Z565,Z565⟩,⟨(R u21 Z1475 21),Z5145,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨Z2193,Z6372,Z2193,Z2193⟩,⟨Z3182,(R Z7369 u125 125),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4394,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1636 32),Z5318,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2345 u125 125),Z6604,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,Z7515,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3710,(R Z7747 u125 125),(R Z165 u2 2)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z4763,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨Z1873,Z5864,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6855 u125 125),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z385,Z3884,Z385,Z385⟩,⟨(R u74 Z1347 74),Z4960,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2064 112),Z6261,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2967 u50 50) u57 57),Z7155,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4196,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R (R Z1517 u85 85) u125 125),Z5197,(R (R Z1517 u85 85) u125 125),(R (R Z1517 u85 85) u125 125)⟩,⟨(R u123 Z2232 123),Z6412,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7410 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4484,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5471,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),(R Z6707 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3493,Z7543,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,(R Z7795 u125 125),(R u65 Z233 65)⟩,⟨(R u119 Z1194 119),Z4800,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1930,Z5992,Z1930,Z1930⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7071,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z4002,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u123 Z1395 123),Z5064,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2131 u73 73),Z6306,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u123 Z3035 123),Z7309,(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨(R Z670 u73 73),Z4242,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1549 96),Z5233,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6494,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨(R u51 Z956 51),Z4556,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1755,Z5540,Z1755,Z1755⟩,⟨(R u48 Z2409 48),Z6766,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3540,Z7589,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3620,Z7688,(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u116 Z1022 116),Z4678,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1796,Z5727,Z1796,Z1796⟩,⟨(R u48 Z2469 48),Z6799,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z320,Z3847,Z320,Z320⟩,⟨(R u96 Z1245 96),Z4868,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2006 119),Z6125,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2828 119),Z7099,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R Z536 u9 9),Z4082,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1431 32),Z5105,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z6349,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3109,Z7350,Z3109,Z3109⟩⟩,⟨⟨Z763,Z4346,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5287,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2318,(R Z6568 u125 125),Z2318,Z2318⟩,⟨Z3397,(R Z7487 u125 125),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,Z7715,(R u1 Z104 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4738,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u116 Z1850 116),Z5812,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2487 112),(R Z6834 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3872,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1314,Z4923,Z1314,Z1314⟩,⟨Z2030,(R Z6166 u125 125),Z2030,Z2030⟩,⟨(R u119 Z2876 119),Z7134,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u74 Z593 74),Z4154,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u21 Z1481 21),Z5152,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R Z2214 u59 59),(R Z6381 u118 118),(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R Z3207 u125 125),(R Z7378 u118 118),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4410,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1643 96),Z5417,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z6626 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,Z7522,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z181,Z3719,(R Z7760 u118 118),Z181⟩,⟨Z1148,Z4769,Z1148,Z1148⟩,⟨Z1899,Z5871,Z1899,Z1899⟩,⟨(R u113 Z2558 113),(R (R Z6877 u118 118) u125 125),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z401 u70 70),Z3976,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u74 Z1353 74),Z5003,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),(R Z6273 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z7171 u125 125),Z2985,Z2985⟩⟩,⟨⟨Z647,Z4210,Z647,Z647⟩,⟨(R u32 Z1521 32),Z5211,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2237,Z6418,Z2237,Z2237⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7415,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z930,Z4512,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5477,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z6734,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3505,(R Z7551 u125 125),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3784,(R (R Z7811 u118 118) u125 125),(R u6 Z262 6)⟩,⟨(R u32 Z1209 32),Z4804,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u6 Z1937 6),Z6002,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7075,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4018,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u123 Z1401 123),Z5069,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨Z2136,Z6313,Z2136,Z2136⟩,⟨(R u123 Z3044 123),Z7313,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨(R u74 Z704 74),Z4274,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1559 96),Z5247,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),Z6501,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3339,Z7450,Z3339,Z3339⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4582,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1760,Z5597,Z1760,Z1760⟩,⟨(R u112 Z2428 112),(R Z6774 u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3559,(R Z7596 u125 125),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3637,Z7694,(R u74 (R u65 Z69 65) 74)⟩,⟨Z1027,Z4714,Z1027,Z1027⟩,⟨(R (R Z1817 u67 67) u115 115),Z5744,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2474 112),Z6807,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3858,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1255,Z4903,Z1255,Z1255⟩,⟨(R u119 Z2013 119),Z6129,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7106 u125 125),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z545,Z4098,Z545,Z545⟩,⟨(R u96 Z1445 96),Z5111,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6358,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7355,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z767,Z4362,Z767,Z767⟩,⟨(R u96 Z1605 96),Z5303,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6573,Z2330,Z2330⟩,⟨Z3432,Z7493,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z148,Z3688,Z7733,Z148⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4752,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u116 Z1854 116),Z5816,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2510 113),Z6841,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z353,Z3876,Z353,Z353⟩,⟨(R Z1330 u10 10),Z4932,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2039 48),Z6238,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z7140 u118 118),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R u74 Z606 74),Z4166,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u21 Z1486 21),Z5164,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2224,Z6392,Z2224,Z2224⟩,⟨(R Z3234 u59 59),Z7398,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4430,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1647 96),Z5453,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),(R Z6636 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,(R Z7530 u125 125),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z186,Z3735,(R Z7771 u118 118),Z186⟩,⟨(R u21 Z1162 21),Z4774,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1912,Z5958,Z1912,Z1912⟩,⟨(R u116 Z2668 116),Z7057,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3984,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1363,Z5055,Z1363,Z1363⟩,⟨Z2079,Z6282,Z2079,Z2079⟩,⟨Z2994,Z7297,Z2994,Z2994⟩⟩,⟨⟨Z654,Z4218,Z654,Z654⟩,⟨(R u32 Z1531 32),Z5215,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6430 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3319,(R Z7422 u125 125),Z3319,Z3319⟩⟩,⟨⟨Z934,Z4526,Z934,Z934⟩,⟨Z1712,Z5486,Z1712,Z1712⟩,⟨Z2401,Z6739,Z2401,Z2401⟩,⟨Z3515,Z7578,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z3816,(R Z7831 u125 125),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,⟨(R u32 Z1216 32),Z4808,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1955,(R Z6026 u125 125),Z1955,Z1955⟩,⟨Z2754,Z7082,Z2754,Z2754⟩⟩,⟨⟨Z517,Z4050,Z517,Z517⟩,⟨(R u123 Z1405 123),Z5077,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨Z2150,Z6317,Z2150,Z2150⟩,⟨(R u123 (R Z3050 u115 115) 123),Z7321,(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z735,Z4290,Z735,Z735⟩,⟨(R u32 Z1573 32),Z5259,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),(R Z6514 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3359,(R Z7456 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z990,Z4598,Z990,Z990⟩,⟨Z1765,Z5649,Z1765,Z1765⟩,⟨(R u112 Z2432 112),Z6780,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3566,Z7602,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3651,(R Z7700 u118 118),(R u1 Z90 1)⟩,⟨(R u116 Z1035 116),Z4726,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1822,Z5785,Z1822,Z1822⟩,⟨(R u112 Z2478 112),Z6811,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1281,Z4910,Z1281,Z1281⟩,⟨(R u119 Z2017 119),Z6134,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2840,Z7121,Z2840,Z2840⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4124,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1456 96),Z5140,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u74 Z2182 74),Z6364,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3165,Z7362,Z3165,Z3165⟩⟩,⟨⟨Z773,Z4378,Z773,Z773⟩,⟨(R u32 Z1628 32),Z5308,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,(R Z6584 u118 118),Z2339,Z2339⟩,⟨Z3437,(R Z7500 u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,Z3703,(R Z7740 u125 125),Z160⟩,⟨Z1113,Z4759,Z1113,Z1113⟩,⟨(R u116 Z1863 116),Z5849,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2518 113),Z6848,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u6 Z365 6),Z3880,(R u6 Z365 6),(R u6 Z365 6)⟩,⟨Z1340,Z4955,Z1340,Z1340⟩,⟨(R u48 Z2048 48),Z6253,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,(R Z7147 u118 118),Z2958,Z2958⟩⟩,⟨⟨Z622,Z4176,Z622,Z622⟩,⟨(R Z1513 u85 85),Z5186,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2228,Z6406,Z2228,Z2228⟩,⟨(R u123 (R u119 Z3255 119) 123),Z7403,(R u123 (R u119 Z3255 119) 123),(R u123 (R u119 Z3255 119) 123)⟩⟩,⟨⟨Z894,Z4450,Z894,Z894⟩,⟨(R u96 Z1651 96),Z5460,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),(R (R Z6686 u118 118) u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3465,Z7536,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3757,Z7779,(R Z190 u67 67)⟩,⟨(R u119 Z1184 119),Z4782,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1922,Z5974,Z1922,Z1922⟩,⟨(R u116 Z2673 116),Z7061,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z500 74),Z3992,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R Z1385 u59 59),Z5059,(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6293,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2998,(R Z7302 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R Z665 u73 73),Z4228,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1535 32),Z5225,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6439,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3325,Z7437,Z3325,Z3325⟩⟩,⟨⟨Z944,Z4542,Z944,Z944⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5505,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6745,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3522,(R Z7583 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z305,Z3827,Z305,Z305⟩,⟨(R u96 Z1229 96),Z4817,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z1974 u70 70) u118 118),Z6110,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7087,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,⟨(R u32 Z1414 32),Z5092,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2162 u10 10),(R Z6330 u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z3075 u59 59),Z7325,(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨Z740,Z4314,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5263,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2304,(R Z6532 u125 125),Z2304,Z2304⟩,⟨Z3376,(R Z7463 u118 118),Z3376,Z3376⟩⟩,⟨⟨Z1003,Z4614,Z1003,Z1003⟩,⟨(R u51 Z1773 51),Z5679,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2436 112),Z6786,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3595,Z7609,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R Z7624 u118 118),(R u65 Z23 65)⟩,⟨Z1018,Z4646,Z1018,Z1018⟩,⟨(R u51 Z1784 51),Z5707,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u48 Z2464 48),Z6796,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z310,Z3832,Z310,Z310⟩,⟨(R u96 Z1241 96),Z4853,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2001 u55 55),Z6116,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 Z2822 119),Z7096,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z533 u9 9),Z4074,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1425 32),Z5098,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,(R Z6346 u125 125),Z2168,Z2168⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7344,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z749,Z4334,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5272,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,(R Z6552 u118 118),Z2313,Z2313⟩,⟨Z3386,(R Z7473 u125 125),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,Z7709,(R u1 Z101 1)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4735,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1846,Z5807,Z1846,Z1846⟩,⟨(R u112 Z2483 112),Z6830,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z342,Z3869,Z342,Z342⟩,⟨Z1307,Z4916,Z1307,Z1307⟩,⟨(R u119 Z2022 119),(R Z6152 u118 118),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2866 u52 52),Z7129,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z588 u10 10),Z4146,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u21 Z1477 21),Z5146,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2202,Z6373,Z2202,Z2202⟩,⟨Z3184,Z7370,Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4398,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1637 32),Z5362,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2346 u125 125),(R Z6612 u118 118),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,(R Z7517 u118 118),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z178,Z3712,(R Z7749 u118 118),Z178⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z4764,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5865,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6860,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨(R u74 Z1349 74),Z4961,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2065 112),Z6262,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7157 u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4198,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1518 u85 85) u125 125),Z5198,(R (R Z1518 u85 85) u125 125),(R (R Z1518 u85 85) u125 125)⟩,⟨Z2233,Z6413,Z2233,Z2233⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7412,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z920,Z4490,Z920,Z920⟩,⟨(R u96 Z1656 96),Z5473,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),(R Z6708 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3495,(R Z7545 u125 125),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3762,(R Z7798 u118 118),(R u65 Z238 65)⟩,⟨(R Z1195 u85 85),Z4801,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u6 Z1931 6),Z5994,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7072,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z505 74),Z4006,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u123 Z1396 123),Z5065,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2133 u73 73),Z6307,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u123 Z3037 123),Z7310,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z671,Z4254,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5236,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6496,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3333,Z7445,Z3333,Z3333⟩⟩,⟨⟨(R Z957 u17 17),Z4562,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1756,Z5541,Z1756,Z1756⟩,⟨(R u48 Z2410 48),Z6768,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3553,Z7590,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3632,Z7689,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R Z1812 u115 115),Z5733,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2471 48),(R Z6801 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3848,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1247 96),Z4870,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z6126,Z2007,Z2007⟩,⟨(R u119 Z2829 119),Z7100,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z537,Z4086,Z537,Z537⟩,⟨(R u32 Z1432 32),Z5106,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),Z6350,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3115,(R Z7352 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z764,Z4350,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5290,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2319,Z6569,Z2319,Z2319⟩,⟨Z3424,Z7490,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R Z7717 u125 125),Z141⟩,⟨(R u21 Z1099 21),Z4740,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1851,Z5813,Z1851,Z1851⟩,⟨(R u113 Z2507 113),Z6836,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3873,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1316,Z4924,Z1316,Z1316⟩,⟨(R u48 Z2032 48),(R Z6168 u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z7136 u125 125),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨Z600,Z4158,Z600,Z600⟩,⟨(R u21 Z1483 21),Z5157,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2217,(R Z6382 u118 118),Z2217,Z2217⟩,⟨(R (R Z3208 u118 118) u125 125),(R Z7382 u125 125),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1644 96),Z5422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z6627 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7523,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z183,Z3721,(R (R Z7762 u118 118) u125 125),Z183⟩,⟨(R u21 Z1151 21),Z4770,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1901,Z5872,Z1901,Z1901⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6882 u125 125),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R Z403 u70 70),Z3978,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1355,Z5007,Z1355,Z1355⟩,⟨(R u112 Z2073 112),(R Z6274 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,Z7293,Z2988,Z2988⟩⟩,⟨⟨Z648,Z4212,Z648,Z648⟩,⟨(R u32 Z1522 32),Z5212,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,Z6420,Z2242,Z2242⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7416,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z931,Z4514,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5478,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2389 112),Z6735,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3510,(R Z7558 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3787,(R Z7816 u125 125),(R u6 Z263 6)⟩,⟨(R u32 Z1210 32),Z4805,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u6 Z1942 6),Z6004,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨Z2748,(R Z7077 u118 118),Z2748,Z2748⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4026,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u123 Z1402 123),Z5070,(R u123 Z1402 123),(R u123 Z1402 123)⟩,⟨Z2138,Z6314,Z2138,Z2138⟩,⟨(R u123 (R Z3046 u115 115) 123),(R Z7315 u118 118),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨(R u74 Z716 74),Z4278,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),Z5253,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),Z6502,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3341,(R Z7452 u125 125),Z3341,Z3341⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4586,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1761,Z5603,Z1761,Z1761⟩,⟨(R u112 Z2429 112),Z6776,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3560,Z7597,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3639,(R Z7696 u125 125),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1030 116),Z4718,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨(R u112 Z2475 112),Z6808,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z328,Z3859,Z328,Z328⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4904,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2014,Z6130,Z2014,Z2014⟩,⟨(R u119 (R Z2836 u115 115) 119),Z7118,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z548,Z4102,Z548,Z548⟩,⟨(R u96 Z1450 96),Z5127,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,Z6360,Z2179,Z2179⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7357 u118 118),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z768,Z4366,Z768,Z768⟩,⟨(R u96 Z1606 96),Z5304,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2332,Z6574,Z2332,Z2332⟩,⟨Z3433,Z7494,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z151,Z3697,Z7734,Z151⟩,⟨(R u21 Z1104 21),Z4754,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u116 Z1856 116),Z5834,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2515 113),(R Z6843 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u6 Z354 6),Z3877,(R u6 Z354 6),(R u6 Z354 6)⟩,⟨(R Z1333 u10 10),Z4933,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2041 48),Z6242,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 (R u113 Z2934 113) 123),Z7142,(R u123 (R u113 Z2934 113) 123),(R u123 (R u113 Z2934 113) 123)⟩⟩,⟨⟨Z616,Z4168,Z616,Z616⟩,⟨Z1489,Z5183,Z1489,Z1489⟩,⟨(R u123 Z2225 123),(R Z6398 u125 125),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R Z3235 u55 55),Z7400,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4434,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1648 96),Z5455,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),Z6644,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,Z7531,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z187,Z3739,Z7773,Z187⟩,⟨(R Z1173 u55 55),Z4775,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1918,Z5960,Z1918,Z1918⟩,⟨(R u116 Z2670 116),Z7058,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3986,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1371,Z5056,Z1371,Z1371⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨Z2995,Z7298,Z2995,Z2995⟩⟩,⟨⟨Z658,Z4220,Z658,Z658⟩,⟨(R u32 Z1532 32),Z5217,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z6432 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3321,Z7434,Z3321,Z3321⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨Z1723,Z5497,Z1723,Z1723⟩,⟨(R u48 Z2402 48),Z6740,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3517,Z7579,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z3817,(R (R Z7847 u118 118) u125 125),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨(R u32 Z1218 32),Z4811,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z1971 u118 118),(R Z6028 u125 125),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2755 u50 50) u53 53),Z7084,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z518,Z4052,Z518,Z518⟩,⟨(R u123 Z1406 123),Z5083,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2153,Z6318,Z2153,Z2153⟩,⟨(R u123 (R Z3051 u115 115) 123),Z7322,(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z736,Z4294,Z736,Z736⟩,⟨(R u32 Z1574 32),Z5260,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z6516 u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3372,Z7458,Z3372,Z3372⟩⟩,⟨⟨Z991,Z4602,Z991,Z991⟩,⟨Z1770,Z5652,Z1770,Z1770⟩,⟨(R u112 Z2433 112),Z6783,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3568,(R Z7604 u125 125),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3654,Z7702,(R u1 Z91 1)⟩,⟨Z1036,Z4730,Z1036,Z1036⟩,⟨Z1827,Z5788,Z1827,Z1827⟩,⟨(R u112 Z2479 112),(R Z6813 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,⟨Z1302,Z4911,Z1302,Z1302⟩,⟨Z2018,Z6138,Z2018,Z2018⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z7123 u118 118),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4126,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1458 96),Z5142,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2183,Z6366,Z2183,Z2183⟩,⟨Z3167,Z7363,Z3167,Z3167⟩⟩,⟨⟨Z774,Z4382,Z774,Z774⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u125 125),(R Z6598 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3439,Z7512,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,Z3704,Z7741,Z161⟩,⟨(R u6 Z1114 6),Z4760,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨(R u116 Z1864 116),Z5852,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2519 113),Z6849,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u6 Z366 6),Z3881,(R u6 Z366 6),(R u6 Z366 6)⟩,⟨(R u74 Z1341 74),Z4956,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2050 48),Z6254,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7149,Z2959,Z2959⟩⟩,⟨⟨Z628,Z4178,Z628,Z628⟩,⟨(R (R Z1514 u85 85) u125 125),Z5189,(R (R Z1514 u85 85) u125 125),(R (R Z1514 u85 85) u125 125)⟩,⟨(R u123 Z2229 123),Z6407,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3264,Z7404,Z3264,Z3264⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4470,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1652 96),Z5461,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),(R (R Z6688 u118 118) u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3467,(R Z7538 u125 125),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3758,(R Z7781 u125 125),(R Z191 u67 67)⟩,⟨Z1191,Z4784,Z1191,Z1191⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R u116 Z2674 116),(R Z7067 u125 125),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3994,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1388,Z5060,Z1388,Z1388⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6294,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3028 123),Z7304,(R u123 Z3028 123),(R u123 Z3028 123)⟩⟩,⟨⟨(R Z666 u73 73),Z4230,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1546 96),Z5226,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6440,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3326,(R Z7439 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u51 Z946 51),Z4546,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5508,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),(R Z6747 u125 125),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3524,Z7585,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z306,Z3828,Z306,Z306⟩,⟨(R u96 Z1232 96),Z4818,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6111,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u119 Z2815 119),Z7088,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,⟨(R u32 Z1418 32),Z5093,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,(R Z6332 u118 118),Z2164,Z2164⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z7327 u118 118),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z745,Z4318,Z745,Z745⟩,⟨(R u32 Z1578 32),Z5264,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z6538,Z2305,Z2305⟩,⟨Z3378,Z7465,Z3378,Z3378⟩⟩,⟨⟨Z1010,Z4626,Z1010,Z1010⟩,⟨Z1774,Z5692,Z1774,Z1774⟩,⟨(R u112 Z2437 112),Z6790,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3613,(R Z7611 u125 125),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36938 ok36938)
