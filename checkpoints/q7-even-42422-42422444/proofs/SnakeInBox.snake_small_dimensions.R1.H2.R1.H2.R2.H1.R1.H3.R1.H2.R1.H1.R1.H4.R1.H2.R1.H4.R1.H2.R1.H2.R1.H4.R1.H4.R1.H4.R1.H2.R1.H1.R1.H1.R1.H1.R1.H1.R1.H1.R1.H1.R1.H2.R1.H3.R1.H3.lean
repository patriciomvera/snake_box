import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s34317 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3440925) (lf 10066739222) (lf 286731)) (node (lf 12081004712) (lf 9150269686876188377104) (lf 12081004712) (lf 12081004712)) (node (lf 1044949476249747592) (lf 6862999537914772619308) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 876579) (lf 1157516374034399258) (lf 876579) (lf 876579))) (node (node (lf 86321394720901) (lf 3391821) (lf 16509747250) (lf 86321394720901)) (node (lf 3288719405) (lf 7600842268271616311320) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9297978767246163886132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175145169) (lf 945864784204152902) (lf 16175145169) (lf 16175145169))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 9371702679952213475356) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 9371927876426256826426) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302006923448) (lf 78074720927756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407194820747) (lf 927848736225869854) (lf 120407194820747) (lf 120407194820747)) (node (lf 17114325175) (lf 9297942726354516951070) (lf 17114325175) (lf 17114325175)) (node (lf 9224362949183415074970) (lf 891801246301208588) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 9076689875064563744782) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926082057) (lf 3506473) (lf 9224416954439885979670) (lf 40134926082057)) (node (lf 26940786663433) (lf 8043555114444149587984) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519691929477130) (lf 8043681230626878980140) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 132506789159081) (lf 11140382753) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 3359063) (lf 130855977467986) (lf 43432789811215)) (node (lf 11879653521) (lf 9150404799263056248856) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 9371873829932193398836) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 1157560358258262098) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118207768879251) (lf 3473791) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665754) (lf 7379517370382741323804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 9298140910026889052236) (lf 1777753) (lf 1777753)) (node (lf 139105067229403) (lf 130851279847436) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 85837127537679366701088780) (lf 1135014320159031342) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 7896044219945569435678) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 88520215904270) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 1107967979624251412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294115631236) (lf 3506485) (lf 8560235090792355086362) (lf 900812294115631236)) (node (lf 15637881001) (lf 8043681215233716191248) (lf 15637881001) (lf 15637881001)) (node (lf 14027432139) (lf 7600878309163263246382) (lf 14027432139) (lf 14027432139)) (node (lf 16107798700) (lf 13557309514) (lf 16107798700) (lf 16107798700))) (node (node (lf 113811198828687) (lf 3228003) (lf 1071965570347876402) (lf 113811198828687)) (node (lf 31339772796951) (lf 8043699234030272217112) (lf 31339772796951) (lf 31339772796951)) (node (lf 133605361344659) (lf 9150485880549023481910) (lf 133605361344659) (lf 133605361344659)) (node (lf 1684412239320891446) (lf 5534662808028219293704) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 84628054252200188107210772) (lf 927820693310300176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 8043681221830785957916) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 88519813898248) (lf 16711884953) (lf 16711884953)) (node (lf 16980599029) (lf 82472901722126) (lf 16980599029) (lf 16980599029))) (node (node (lf 52231030431771) (lf 1135014320964337722) (lf 52231030431771) (lf 52231030431771)) (node (lf 1630403) (lf 9298122870339612098590) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 1056788) (lf 14967070879) (lf 14967070879)) (node (lf 3162383) (lf 16509747220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 909811796654784651) (lf 3195205) (lf 9076689888258703278118) (lf 909811796654784651)) (node (lf 11142328850567662002214) (lf 9371648634557661675544) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 100948774286038799349235726) (lf 9371873826633658515502) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 17248993398) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072140) (lf 3506545) (lf 9224416987425234813010) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 6420178592157042720796) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426915254343) (lf 7896107285733515526202) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280234678) (lf 9127215112) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 50029859659787) (lf 1144021517937393688) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228341815) (lf 9372026939125384740892) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 909815644542287880) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578889967) (lf 108861181181966) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843072142) (lf 1135020368882270286) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5436416071) (lf 8043618178033072422952) (lf 5436416071) (lf 5436416071)) (node (lf 106390194915959185433296928) (lf 1157509776696098838) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277079) (lf 1044950569250865172) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 127553416003606) (lf 1597573)) (node (lf 1368103) (lf 7379400270195359711248) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7896017206044386557996) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 17248239642) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3359055) (lf 127556637229126) (lf 112711552868493)) (node (lf 3288702993) (lf 6715425574329711493144) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092016033906830) (lf 8043618184630142189620) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 1157562556476244038) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243022086335823893) (lf 3342715) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12416622761) (lf 9297933718055750565916) (lf 12416622761) (lf 12416622761)) (node (lf 118211661586583) (lf 9298077857433082495048) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979483) (lf 82472767504396) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043492070650799079562) (lf 878297596123529256) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371806279240076607646) (lf 7896017198347805163550) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369947) (lf 1157555955514064908) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 9076707889463073259534) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1188989886728962057) (lf 3506477) (lf 9224119719063502241818) (lf 1188989886728962057)) (node (lf 10920940896786848227366) (lf 7527055287578597376016) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410282221707) (lf 8043708252224643252268) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957033337000) (lf 1157552658723962918) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 9961448981879765196810) (lf 3490139) (lf 130857453863016) (lf 9961448981879765196810)) (node (lf 1378131176279400482) (lf 7527109335172172431384) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 14027432137) (lf 9298140896832749518900) (lf 14027432137) (lf 14027432137)) (node (lf 138555110105330) (lf 1157555961688080488) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 100615985488019) (lf 684626310546522128) (lf 100615985488019) (lf 100615985488019)) (node (lf 104466222637210) (lf 9371765730346996776988) (lf 104466222637210) (lf 104466222637210)) (node (lf 5973401625) (lf 9372026966613175435342) (lf 5973401625) (lf 5973401625)) (node (lf 1144052860663513306) (lf 909804095509250060) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 121506572230797) (lf 918841538447507508) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105535) (lf 9297996769550045495326) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 1071945231530573838) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 1107970178647539732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 11140481062) (lf 1006739467)) (node (lf 1351112876781576204) (lf 9372026932528314974224) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 13758980237) (lf 8043618181331607306286) (lf 13758980237) (lf 13758980237)) (node (lf 69826572574827) (lf 15570108449) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837191354318991) (lf 3178857) (lf 1098993765584617522) (lf 927837191354318991)) (node (lf 65424633258007) (lf 9298086838244058185752) (lf 65424633258007) (lf 65424633258007)) (node (lf 1089990970752647314) (lf 7896125297933001785398) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775538359) (lf 7305550239107557474312) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 119307280507017) (lf 756688302966595608) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 8043699236229295472668) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905947) (lf 725156514947497992) (lf 52232909905947) (lf 52232909905947)) (node (lf 16980549821) (lf 7748308128972945932302) (lf 16980549821) (lf 16980549821))) (node (node (lf 86441664369572614550798358) (lf 1080973869248479267) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 21743894600) (lf 9371927861033094037534) (lf 21743894600) (lf 21743894600)) (node (lf 17114587343) (lf 111061479538708) (lf 17114587343) (lf 17114587343)) (node (lf 3408145) (lf 127550328553492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 42333143932939) (lf 3211591) (lf 9076707902657212792870) (lf 42333143932939)) (node (lf 97318524477583) (lf 7379409281792660979736) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 9298140893534214635566) (lf 114912858300559) (lf 114912858300559)) (node (lf 131957436039342) (lf 108862456250418) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 97316511015053) (lf 3252619) (lf 97316511015053) (lf 97316511015053)) (node (lf 1107989974220062870) (lf 7379409283991684235292) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 47834326425623) (lf 7896125300132025040954) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295481) (lf 127552476479496) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10404368998033204142090) (lf 900827138327379996) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4228309039) (lf 7379454321087469649950) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066955) (lf 1071945231127920648) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 130851414065166) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270361) (lf 1144031966183538774) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 8855337967672552390696) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105567) (lf 17248206870) (lf 2105567) (lf 2105567)) (node (lf 3408153) (lf 1099005860212703252) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 106662426919044) (lf 3522847) (lf 137449020801046) (lf 106662426919044)) (node (lf 1324087980348203042) (lf 7379409277394614468624) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 50032947060747) (lf 9297969755648862617644) (lf 50032947060747) (lf 50032947060747)) (node (lf 66527500509225) (lf 1157536165243994138) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 3227987) (lf 137452242026566) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 8043591147639215128600) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 9298059832039456702516) (lf 7583965263) (lf 7583965263)) (node (lf 16846315731) (lf 1157562556744679498) (lf 16846315731) (lf 16846315731))) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 9371729701549977747484) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068439) (lf 9298140907827865796680) (lf 135804653068439) (lf 135804653068439)) (node (lf 69827243630683) (lf 9076491715581447454732) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 8043618172539877081226) (lf 1135014319756378152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 516129) (lf 7527091324072197799966) (lf 516129) (lf 516129)) (node (lf 761885) (lf 88520215658510) (lf 761885) (lf 761885)) (node (lf 3227907) (lf 8781695092272004923406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 110511187370117) (lf 3457327) (lf 115459056353306) (lf 110511187370117)) (node (lf 11342766217) (lf 7527091316375616405520) (lf 11342766217) (lf 11342766217)) (node (lf 981896882577490058) (lf 9372026947921477763116) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7449960523) (lf 409633) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961593105864873598986) (lf 3408225) (lf 134156391448686) (lf 9961593105864873598986)) (node (lf 64324987412501) (lf 9371783742546483036184) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027399313) (lf 7379535399074901999670) (lf 14027399313) (lf 14027399313)) (node (lf 138555110105268) (lf 1157560360137310318) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 819742003801809042) (lf 878288798419763216) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 137451571470490) (lf 7896044218846057807900) (lf 137451571470490) (lf 137451571470490)) (node (lf 8120901705) (lf 9372026971011221946454) (lf 8120901705) (lf 8120901705)) (node (lf 1135045111048782010) (lf 891790796242714638) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8117414157133615939724) (lf 963877534855512118) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 8043681222930297585694) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 88520752545812) (lf 8523604055) (lf 8523604055)) (node (lf 3227913) (lf 1098969576328445972) (lf 3227913) (lf 3227913)))) (node (node (node (lf 5033287691) (lf 3375425) (lf 127554489745446) (lf 5033287691)) (node (lf 12684992653) (lf 6715317487938654404632) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 9371783754641110941742) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 15973228654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 3211631) (lf 8560235114981610897478) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 9371909843336049639448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 958547) (lf 9150512902146787754038) (lf 958547) (lf 958547)) (node (lf 140204310421719) (lf 675614712372822024) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 7969822190145161576584) (lf 900827138058944536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 9371873816738053865500) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 74775447896072) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243729007) (lf 6125012664882062114830) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 105014032031895) (lf 1144024264971190307) (lf 105014032031895) (lf 105014032031895)) (node (lf 179226167279687) (lf 8855211866882985787432) (lf 179226167279687) (lf 179226167279687)) (node (lf 778329) (lf 141301337702420) (lf 778329) (lf 778329)) (node (lf 3522833) (lf 945864778902454292) (lf 3522833) (lf 3522833)))) (node (node (node (lf 42334217805837) (lf 3342663) (lf 9224317884044176670758) (lf 42334217805837)) (node (lf 131403384938639) (lf 9297870665461944008728) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717255) (lf 9372026949020989390894) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913457) (lf 141302814277682) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7674566190327676371080) (lf 3375481) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 8043492070646436053020) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 8043708259921224646714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775554793) (lf 137448081276936) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 120407194837147) (lf 1135014318951071772) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 6862963501421172195358) (lf 8523341871) (lf 8523341871)) (node (lf 138003407855819) (lf 1125988426656464904) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 891790796242960398) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319065) (lf 1144052856904466556) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 9371909852132142661672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105565) (lf 945844442500841494) (lf 2105565) (lf 2105565)) (node (lf 3522841) (lf 1126035154961088532) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1122313) (lf 3309863) (lf 9076707893861119770646) (lf 1122313)) (node (lf 11678318759) (lf 7379454313390888255504) (lf 11678318759) (lf 11678318759)) (node (lf 58829174300683) (lf 7379535393577343860780) (lf 58829174300683) (lf 58829174300683)) (node (lf 1621361843598065704) (lf 1107974029354909722) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7527046286980976582788) (lf 3391829) (lf 134153975529546) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 7527091320773662916632) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 9298077846437966217268) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 1098993765584617505) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1252047979033067543) (lf 3359103) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232283) (lf 8043591149838238384156) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061571222) (lf 9372062992111659581512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13946297033705294348346) (lf 108861046964236) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069845) (lf 927837185984806947) (lf 51129237069845) (lf 51129237069845)) (node (lf 466977) (lf 9297978755151535980574) (lf 466977) (lf 466977)) (node (lf 14832853197) (lf 747686058359308302) (lf 14832853197) (lf 14832853197)) (node (lf 3293443) (lf 82466727706644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110512261177481) (lf 3309875) (lf 135250265948186) (lf 110512261177481)) (node (lf 128104447402121) (lf 8043618164838932889616) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132458688525) (lf 8043591159733843034158) (lf 51132458688525) (lf 51132458688525)) (node (lf 16174915757) (lf 13288128545) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198713999) (lf 3514795) (lf 137455329034356) (lf 113811198713999)) (node (lf 16443187381) (lf 9298059816646293913624) (lf 16443187381) (lf 16443187381)) (node (lf 185823505596499) (lf 9371783759039157452854) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 630578715964833800) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851410) (lf 810727101253836816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124077) (lf 9297996768450533867548) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 9372081016405773746266) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619388) (lf 1107963581577723918) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 34636696870935) (lf 918841538850160698) (lf 34636696870935) (lf 34636696870935)) (node (lf 1450145) (lf 9371864810638310735902) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 91270269943828) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 14093533204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624254603) (lf 3506497) (lf 137450094542886) (lf 13624254603)) (node (lf 61026184060967) (lf 7895909108658213191704) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 9371846805035894243374) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503521126143666798638) (lf 17248977012) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 44531361882121) (lf 3408241) (lf 8781695123058330501190) (lf 44531361882121)) (node (lf 135802505322663) (lf 9372062965723380514840) (lf 135802505322663) (lf 135802505322663)) (node (lf 958485) (lf 9150666024534118629430) (lf 958485) (lf 958485)) (node (lf 1144050661371822294) (lf 84671522357256) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50029859676187) (lf 1080947480969109528) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 8855419025868775440412) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 10805641224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138711704186634747966) (lf 91268994875406) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122606218043535) (lf 1144026468625399884) (lf 122606218043535) (lf 122606218043535)) (node (lf 113263121064130) (lf 7379517376979811090472) (lf 113263121064130) (lf 113263121064130)) (node (lf 761937) (lf 141303619682324) (lf 761937) (lf 761937)) (node (lf 3326229) (lf 1071967769371164692) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9887797121271134789642) (lf 3195211) (lf 14093533234) (lf 9887797121271134789642)) (node (lf 1071953480082833550) (lf 7379472332187444281368) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131406606491847) (lf 7379517383576880857140) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577380161131920359472) (lf 141303753916466) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 9371657643955939688476) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 9371909862027747311674) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641107641) (lf 8781695088973470040072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 120409073885339) (lf 900806791724818462) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 6862972508620426952734) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956933029675210) (lf 1157507577001721868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056895) (lf 1071934784022134798) (lf 1056895) (lf 1056895))) (node (node (lf 12148121769) (lf 6715299469142098378768) (lf 12148121769) (lf 12148121769)) (node (lf 119310502125705) (lf 9372080988917983051816) (lf 119310502125705) (lf 119310502125705)) (node (lf 1777825) (lf 1157560354231730198) (lf 1777825) (lf 1777825)) (node (lf 3293467) (lf 91269531746326) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 17314365450) (lf 3473693) (lf 108861718052886) (lf 17314365450)) (node (lf 11544100996) (lf 9371630615761105649680) (lf 11544100996) (lf 11544100996)) (node (lf 1044953874296258696) (lf 7379508371979579588652) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 23757406242) (lf 10335035418) (lf 23757406242) (lf 23757406242))) (node (node (lf 112709673787525) (lf 3457357) (lf 16778215474) (lf 112709673787525)) (node (lf 3288719401) (lf 7895990173451506008088) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 9371765743541136310324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175145137) (lf 1044943976006484038) (lf 16175145137) (lf 16175145137))) (node (node (lf 1946361877) (lf 3244411) (lf 1946361877) (lf 1946361877)) (node (lf 12416639145) (lf 6641602571436743295004) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 9372026955618059157562) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854496202495295672) (lf 639588116256112652) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120409073901723) (lf 963877533244899358) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819226783) (lf 6715425577628246376478) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956382669815962) (lf 945844441829752844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105597) (lf 9224263827654508593166) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1188972293469110281) (lf 3522857) (lf 91269800181786) (lf 1188972293469110281)) (node (lf 31338833174537) (lf 8855211853688846254096) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063694858) (lf 8855337969871575646252) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136904835670185) (lf 11141390374) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 43433863553039) (lf 3424599) (lf 134154512400466) (lf 43433863553039)) (node (lf 16174686377) (lf 9297978751853001097240) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 8043744285419708792884) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320629) (lf 1126015363751493665) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104751533025091610) (lf 7527091322972686172188) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 729175) (lf 9372081008709192351820) (lf 729175) (lf 729175)) (node (lf 139105067229371) (lf 134149814779916) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 85837127663781805736280084) (lf 1144009971319816227) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 8043618172535514284062) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 891801246435426318) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 10334978068) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294652502148) (lf 3359031) (lf 9076843004048964386842) (lf 900812294652502148)) (node (lf 15637749897) (lf 9298059812248247402512) (lf 15637749897) (lf 15637749897)) (node (lf 114912724082829) (lf 7896026214343152943150) (lf 114912724082829) (lf 114912724082829)) (node (lf 16913105068) (lf 14093533217) (lf 16913105068) (lf 16913105068))) (node (node (lf 783713206245908618) (lf 3260771) (lf 1098987168514752562) (lf 783713206245908618)) (node (lf 34638307680279) (lf 9298077831044803428376) (lf 34638307680279) (lf 34638307680279)) (node (lf 1089990970954113218) (lf 9298059833138968330294) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1684415537855774774) (lf 5682236760618164142088) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 84628054252200188107210760) (lf 963877532305375248) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 9298059818845317169180) (lf 8389107765) (lf 8389107765)) (node (lf 1117012018962432152) (lf 88520082333708) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 139105067245789) (lf 675618012786769934) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52228882882575) (lf 927851479636181027) (lf 52228882882575) (lf 52228882882575)) (node (lf 1663171) (lf 8855419026968287068190) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 2105364) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 16778215444) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1155085) (lf 3293509) (lf 7748542329347709157414) (lf 1155085)) (node (lf 11142328842871013425166) (lf 6420178589958019465240) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 100949364644900102929432590) (lf 9150548926545760272430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773255855) (lf 16778215457) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849072136) (lf 3539313) (lf 9224480053213180903534) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 6641539521041959993372) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48934106488855) (lf 8043681238323460374586) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 108860778528776) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 878288799225069596) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341807) (lf 9372062967922403770396) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 945844441561317384) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889951) (lf 111060204470286) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1318945) (lf 1144027563506122787) (lf 1318945) (lf 1318945)) (node (lf 7047028807) (lf 9371783751342576058408) (lf 7047028807) (lf 7047028807)) (node (lf 1827037) (lf 1157516373765963798) (lf 1827037) (lf 1827037)) (node (lf 3293463) (lf 1108000964973576212) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 130851950936086) (lf 1204363)) (node (lf 30239724216359) (lf 8043483056850111528976) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081294923) (lf 8043591158634331406380) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 891801247240732698) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112710479093893) (lf 3457359) (lf 130855172161606) (lf 112710479093893)) (node (lf 7583703085) (lf 7379508360984463310872) (lf 7583703085) (lf 7583703085)) (node (lf 1712209) (lf 9297996781644673400884) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 1044946175029739594) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 6862972507520915324956) (lf 12416622745) (lf 12416622745)) (node (lf 135804116164759) (lf 8855365006862502707272) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979451) (lf 84671790792716) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618172539944263826) (lf 900812289282998307) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516157) (lf 8043591150937750011934) (lf 516157) (lf 516157)) (node (lf 6241869853) (lf 1098966829160628236) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 8560235084195285319694) (lf 3187075) (lf 3187075)))) (node (node (node (lf 84122371432581) (lf 3522861) (lf 10335174682) (lf 84122371432581)) (node (lf 10920940896786848227336) (lf 7600842263873569800208) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 981897982156300482) (lf 9298122878036193493036) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136355079848104) (lf 1157559255793827878) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 9961593097067841052682) (lf 3539291) (lf 134155988795496) (lf 9961593097067841052682)) (node (lf 1378133375302656034) (lf 7896044216647034552344) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 16174948557) (lf 9371927873127721943092) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863540) (lf 1157559260223012968) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 118208171532435) (lf 878285499884830736) (lf 118208171532435) (lf 118208171532435)) (node (lf 137451705696443) (lf 7379535384781250838556) (lf 137451705696443) (lf 137451705696443)) (node (lf 729161) (lf 9372081009808703979598) (lf 729161) (lf 729161)) (node (lf 1144052860663513274) (lf 9076707888363561631756) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 121508719730843) (lf 1144021519816441908) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548473) (lf 9371783745845017919518) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 1157559254183215118) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 1125984577425457172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1812045835) (lf 3506491) (lf 108862791794726) (lf 1812045835)) (node (lf 1351112876781576204) (lf 9372080975723843518480) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432077) (lf 8855274920576303972398) (lf 14027432077) (lf 14027432077)) (node (lf 62129856929839) (lf 15570575464) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837191354310794) (lf 3211625) (lf 1099005860212703282) (lf 927837191354310794)) (node (lf 65424633159703) (lf 9371873814539030609944) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056095482002) (lf 9298077847537477845046) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204444672215) (lf 7748272096877392019464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 828750302635278472) (lf 810731499300347928) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 9298077833243826683932) (lf 12685107381) (lf 12685107381)) (node (lf 52232909840411) (lf 1157502079175065608) (lf 52232909840411) (lf 52232909840411)) (node (lf 16980353213) (lf 8559964868217642598414) (lf 16980353213) (lf 16980353213))) (node (node (lf 86441664369572614550798350) (lf 1080973874818842696) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9372026940224896368670) (lf 1630279) (lf 1630279)) (node (lf 14966972575) (lf 115454224113684) (lf 14966972575) (lf 14966972575)) (node (lf 3440913) (lf 134148203626516) (lf 3440913) (lf 3440913)))) (node (node (node (lf 24740957921293) (lf 3227975) (lf 9224281855247157641254) (lf 24740957921293)) (node (lf 131403519221927) (lf 7600770210677578252312) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967751) (lf 9371927869829187059758) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144046262788145326) (lf 111061479538738) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 114908697059469) (lf 3277175) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 7526983236581629083676) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 8043699252721969889338) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955258445950812216) (lf 130851011411976) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10404369013426366930954) (lf 927848736091652124) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4228309023) (lf 8043537107742221467678) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 1098966828892192776) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 134149948997646) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 270353) (lf 1144034165206794330) (lf 270353) (lf 270353)) (node (lf 7047094345) (lf 9150485872852442087464) (lf 7047094345) (lf 7047094345)) (node (lf 1826977) (lf 88520752775190) (lf 1826977) (lf 1826977)) (node (lf 3424537) (lf 1108013059601661972) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 9463472261) (lf 3162407) (lf 891795194289471510) (lf 9463472261)) (node (lf 100617059377319) (lf 7526983229984559317008) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829040082955) (lf 9371756731943835041836) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621361844068098120) (lf 1157540563290570778) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7527046280383705464964) (lf 3277139) (lf 115462277578826) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 9297969744653746339864) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 9371846808334429126708) (lf 5436465169) (lf 5436465169)) (node (lf 1126035163149394130) (lf 1044950569250865185) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 47832447049751) (lf 3473789) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622809) (lf 6862999529118679597084) (lf 16711622809) (lf 16711622809)) (node (lf 135804116066455) (lf 9371927884122838220872) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827243630651) (lf 91268860657676) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1286173) (lf 878300894926897196) (lf 1286173) (lf 1286173)) (node (lf 499769) (lf 7600878300367170224158) (lf 499769) (lf 499769)) (node (lf 8389369933) (lf 693632410155433998) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 9076842997451894620174) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110512261111941) (lf 3162419) (lf 127553684439066) (lf 110512261111941)) (node (lf 15637749927) (lf 7600878292670588829712) (lf 15637749927) (lf 15637749927)) (node (lf 981897982089117834) (lf 9372080991117006307372) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266891) (lf 1318962) (lf 8255266891) (lf 8255266891))) (node (node (lf 113809185431691) (lf 3440993) (lf 135255903092846) (lf 113809185431691)) (node (lf 93091568025198314593337364) (lf 7527172385566955733016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 7527109351664846848054) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 1157562559160598638) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664914) (lf 756683904920084496) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 137451705688218) (lf 8043618171436002656284) (lf 137451705688218) (lf 137451705688218)) (node (lf 5973286937) (lf 9372062999808240975958) (lf 5973286937) (lf 5973286937)) (node (lf 1144052310303523002) (lf 945833992576466958) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 990895282853224588) (lf 1135014320695902262) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1515697) (lf 7600977379558972555294) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 141297310679060) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 409620) (lf 3260681) (lf 3260681)))) (node (node (node (lf 5033385995) (lf 3408193) (lf 130853024677926) (lf 5033385995)) (node (lf 1548461) (lf 6862891440528599253016) (lf 1548461) (lf 1548461)) (node (lf 61028197556295) (lf 7600959373956556062766) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324303) (lf 17248927854) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898509) (lf 3244399) (lf 9002956972751445442630) (lf 44531361898509)) (node (lf 101717107859607) (lf 9298140881439586730008) (lf 101717107859607) (lf 101717107859607)) (node (lf 679957) (lf 9298086854736732602422) (lf 679957) (lf 679957)) (node (lf 140204310421687) (lf 9126969352) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 972878685320454280) (lf 918817891967852568) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 8043744272225569259548) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 725162012505718792) (lf 67626072694811) (lf 67626072694811)) (node (lf 69827243728991) (lf 84671925010446) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 122606218076311) (lf 1144024269602144328) (lf 122606218076311) (lf 122606218076311)) (node (lf 179226167328839) (lf 7379481348182792060968) (lf 179226167328839) (lf 179226167328839)) (node (lf 778321) (lf 141302814277652) (lf 778321) (lf 778321)) (node (lf 3178773) (lf 1044943972181000212) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9887652997286160605194) (lf 3490121) (lf 9224443984833743274022) (lf 9887652997286160605194)) (node (lf 131404458745999) (lf 9371657641756916432920) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 9372062977818008420398) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 134151224066098) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 8855148809891132719132) (lf 8120639543) (lf 8120639543)) (node (lf 103366625961301253300994070) (lf 9371873833230728282170) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775554777) (lf 891787497708077064) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102814874558611) (lf 878294296917508126) (lf 102814874558611) (lf 102814874558611)) (node (lf 8523341855) (lf 7600833264370896437278) (lf 8523341855) (lf 8523341855)) (node (lf 120410684874907) (lf 725157614727577612) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099197104318) (lf 909805195020877838) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 5756068777307456864272) (lf 1319057) (lf 1319057)) (node (lf 128107132035271) (lf 9150566937645734903848) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 1157552657650221078) (lf 1810593) (lf 1810593)) (node (lf 3162395) (lf 6125012669280108625942) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 22541666230281) (lf 3326247) (lf 8560235088593331830806) (lf 22541666230281)) (node (lf 12215189671) (lf 9371702673355143708688) (lf 12215189671) (lf 12215189671)) (node (lf 58829979607051) (lf 8043618180232095678508) (lf 58829979607051) (lf 58829979607051)) (node (lf 13282196226605859799080) (lf 1107970179386490906) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1171471) (lf 3424597) (lf 135253487173706) (lf 1171471)) (node (lf 11879686313) (lf 7600878297068635340824) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 9371864822732938641460) (lf 7583965257) (lf 7583965257)) (node (lf 8121131061) (lf 1098993768604794962) (lf 8121131061) (lf 8121131061))) (node (node (lf 1252047979033116695) (lf 3383707) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450035) (lf 9297969746852769595420) (lf 67624193450035) (lf 67624193450035)) (node (lf 9076770979996205891734) (lf 9372081006510169096264) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306040904549089338) (lf 111060070252556) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 33537051025421) (lf 927848737299611694) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056825) (lf 7379535385880762466334) (lf 1056825) (lf 1056825)) (node (lf 16980353243) (lf 9529729038) (lf 16980353243) (lf 16980353243)) (node (lf 3318163) (lf 891795194289242132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261243017) (lf 3326259) (lf 137449289236506) (lf 110512261243017)) (node (lf 11879653513) (lf 9371783738148436525072) (lf 11879653513) (lf 11879653513)) (node (lf 5436448781) (lf 8855247898978539700270) (lf 5436448781) (lf 5436448781)) (node (lf 16980222125) (lf 13288874054) (lf 16980222125) (lf 16980222125))) (node (node (lf 96217938911371) (lf 3539297) (lf 137455463252086) (lf 96217938911371)) (node (lf 16443220149) (lf 9371846792941266337816) (lf 16443220149) (lf 16443220149)) (node (lf 133605361377491) (lf 7527172402059630149686) (lf 133605361377491) (lf 133605361377491)) (node (lf 69826975031351) (lf 76974940848136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 878301992559493136) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 9371783744745506291740) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 9372063014101892137072) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 1125977980355641358) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882915351) (lf 927848738104918074) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105521) (lf 7896134291938117009438) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 141298384551956) (lf 14967070935) (lf 14967070935)) (node (lf 3195149) (lf 15570108436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10403045515) (lf 3522881) (lf 7453376409769309945894) (lf 10403045515)) (node (lf 61027123585063) (lf 8043483061248158040088) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197523471) (lf 7600977388355065577518) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503584176538449985582) (lf 16509747233) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 44533509398537) (lf 3441009) (lf 9224471024023693590598) (lf 44533509398537)) (node (lf 135802505322647) (lf 9372080980121890029592) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544308438262711205908) (lf 9372026953419035902006) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1144050661371822262) (lf 8559982879317617229832) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 32437539397643) (lf 1116976278524944408) (lf 32437539397643) (lf 32437539397643)) (node (lf 16980091053) (lf 9150566931048665137180) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 88519813251080) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634616894) (lf 747675606824828942) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191075032088930599054) (lf 963883583041880142) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117661167575234) (lf 8855256902879259574312) (lf 117661167575234) (lf 117661167575234)) (node (lf 729169) (lf 141303753916436) (lf 729169) (lf 729169)) (node (lf 3162391) (lf 1098989367538040852) (lf 3162391) (lf 3162391)))) (node (node (node (lf 95117487743115) (lf 3244363) (lf 15570108466) (lf 95117487743115)) (node (lf 1071961176731410574) (lf 7527046284777389129752) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439662223) (lf 7527091336166825705524) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175194345) (lf 141304022384690) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 6862945485923151052828) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415315) (lf 8855419042361449857082) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812360920) (lf 9076842994153359736840) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 102815008776339) (lf 900827138461597726) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 7379481342685233922078) (lf 17114325179) (lf 17114325179)) (node (lf 8191345281055680184474) (lf 9395511308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056893) (lf 1125977980355887118) (lf 1056893) (lf 1056893))) (node (node (lf 11611218053) (lf 7526956208386795044880) (lf 11611218053) (lf 11611218053)) (node (lf 128106595147913) (lf 6641611587432091074604) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105553) (lf 1125988427595989014) (lf 2105553) (lf 2105553)) (node (lf 3326235) (lf 7305658333195195957270) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 1138821) (lf 3490077) (lf 111060741341206) (lf 1138821)) (node (lf 12080971908) (lf 5829873768000938803216) (lf 12080971908) (lf 12080971908)) (node (lf 8560262142083443769480) (lf 7527082324569524437036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990851) (lf 10805788698) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 3490125) (lf 111063962566726) (lf 95118293082253)) (node (lf 3288719377) (lf 8043564126041450856472) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 7527109350565335220276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818464106941382832) (lf 1157552660871446598) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3556974613) (lf 3277179) (lf 3556974613) (lf 3556974613)) (node (lf 12416639129) (lf 6862963500321660567580) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631447) (lf 9372062984415078187066) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 693631310173995020) (lf 2056315) (lf 2056315))) (node (node (lf 120409073868947) (lf 981891931754414110) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325167) (lf 6862999530218191224862) (lf 17114325167) (lf 17114325167)) (node (lf 761947) (lf 1157540562351046668) (lf 761947) (lf 761947)) (node (lf 2105593) (lf 7748542316153569624078) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1188989885655154697) (lf 3391789) (lf 7453232287984164061210) (lf 1188989885655154697)) (node (lf 57727112241161) (lf 9297933711458680799248) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 9298059827641410191404) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355549880520) (lf 17248337958) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 25840603750411) (lf 3359067) (lf 135254024044626) (lf 25840603750411)) (node (lf 16174686353) (lf 9371765728147973521432) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 9298122882434240004148) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576181) (lf 1126015366369067090) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171548823) (lf 3539327) (lf 118208171548823) (lf 118208171548823)) (node (lf 138001394393243) (lf 7896026204447548293148) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973401673) (lf 9298122896727891165262) (lf 5973401673) (lf 5973401673)) (node (lf 140204578857179) (lf 135249326424076) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 85837127663781805736280076) (lf 900818886352863267) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 8855274911780210950174) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 945844441963970574) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 945840589646282772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652559497) (lf 3424567) (lf 9224443978236673507354) (lf 900812294652559497)) (node (lf 8560118009301034123400) (lf 7600977371862391160848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14832738507) (lf 9150404811357684154414) (lf 14832738507) (lf 14832738507)) (node (lf 138554572898476) (lf 14094180434) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 927828394321764490) (lf 3309923) (lf 1071967769371164722) (lf 927828394321764490)) (node (lf 30239992635415) (lf 9371864807339775852568) (lf 30239992635415) (lf 30239992635415)) (node (lf 981902380672499858) (lf 9371846809433940754486) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 140204444672243) (lf 78074452492296) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 84628054252200188107194376) (lf 981891930814890000) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 9371846795140289593372) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 134151224172660) (lf 1794139) (lf 1794139)) (node (lf 16980598973) (lf 7305586271203111387150) (lf 16980598973) (lf 16980598973))) (node (node (lf 86440483642843358226989070) (lf 927851487487967304) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1728707) (lf 9150566932148176764958) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 10804936724) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 108856349179924) (lf 3244303) (lf 3244303)))) (node (node (node (lf 15944059559947) (lf 3342661) (lf 8560199068592405823526) (lf 15944059559947)) (node (lf 11142328850567662002190) (lf 6641539518842936737816) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114912858300615) (lf 9298122879135705120814) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654084813006) (lf 16778535034) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 82209907429036952849055752) (lf 3277173) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107986675685179542) (lf 6715326497336932417564) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 65426915254295) (lf 9298059835337991585850) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440393833) (lf 111059801817096) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50031738707979) (lf 878304192388087836) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228341791) (lf 9372080982320913285148) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 1044923633363648520) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578889919) (lf 115458251046926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270367) (lf 981902379597906006) (lf 270367) (lf 270367)) (node (lf 4899528713) (lf 7600959370658021179432) (lf 4899528713) (lf 4899528713)) (node (lf 1827033) (lf 10066599958) (lf 1827033) (lf 1827033)) (node (lf 3326231) (lf 1126015363751493652) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 134150485868566) (lf 1597579)) (node (lf 1324083581899038754) (lf 6715326490739862650896) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 58829174317131) (lf 8855247897879028072492) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 891797397272313882) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552966797) (lf 3162451) (lf 134153707094086) (lf 112711552966797)) (node (lf 3288670225) (lf 7527082313574408159256) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 7896107282434980642868) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 1098989370558283850) (lf 16846348531) (lf 16846348531))) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 7600842270470639566876) (lf 16711622837) (lf 16711622837)) (node (lf 135804653068487) (lf 9371873840927309676616) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732002875) (lf 693631311784656908) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 8043618172539944263818) (lf 900827139132686376) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516153) (lf 6863008537417445982238) (lf 516153) (lf 516153)) (node (lf 761933) (lf 1157559254048997388) (lf 761933) (lf 761933)) (node (lf 3195139) (lf 9002956941965119864846) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454789) (lf 3359023) (lf 108861986488346) (lf 92918464454789)) (node (lf 11879653543) (lf 7379508356586416799760) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 8855419034664868462636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621220008) (lf 1157560355305472038) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 9961593105863934074890) (lf 3318163) (lf 135255500439656) (lf 9961593105863934074890)) (node (lf 1378133375436873762) (lf 8043618169236979400728) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14027432081) (lf 9372026952319524274228) (lf 14027432081) (lf 14027432081)) (node (lf 136355885498548) (lf 1157560359734657128) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 118209782145171) (lf 878287698908119056) (lf 118209782145171) (lf 118209782145171)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 991321) (lf 9298140915524447191126) (lf 991321) (lf 991321)) (node (lf 9372081034555501002938) (lf 693632409685622798) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 846764701413228684) (lf 900819985864507427) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1548465) (lf 7600959365160463040542) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 1107974028549603342) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 11140382740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 5033271307) (lf 3522875) (lf 111061815083046) (lf 5033271307)) (node (lf 11879686285) (lf 5829873772398985314328) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 9150422825756193669166) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 17248878696) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 3309929) (lf 1126030756914511922) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 8043744270026546003992) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729171) (lf 9371864823832450269238) (lf 729171) (lf 729171)) (node (lf 140204444672183) (lf 8559928836122088685576) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 972865490711134344) (lf 878304192119652376) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 9371864809538799108124) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 725157614459142152) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 8781325797102559870990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86441664369572614550765582) (lf 1117002666804314147) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9372080983420424912926) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 115459526115348) (lf 17114587295) (lf 17114587295)) (node (lf 3457297) (lf 135247849472020) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42333143965709) (lf 3260743) (lf 9002956955159259398182) (lf 42333143965709)) (node (lf 105015105872015) (lf 7895918115857467949080) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 9150666020136072118318) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654017433774) (lf 115459526115378) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 114908697043081) (lf 3309943) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655861) (lf 7600770212876601507868) (lf 3825655861) (lf 3825655861)) (node (lf 52232641372183) (lf 9298077849736501100602) (lf 52232641372183) (lf 52232641372183)) (node (lf 113643749955258445145505848) (lf 134149546344456) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10404369013426501148682) (lf 963877533110681628) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8523341879) (lf 6420241643651337650206) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356811) (lf 1157559253780561928) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 135249460641806) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1319071) (lf 1144046255204073507) (lf 1319071) (lf 1319071)) (node (lf 5436416009) (lf 9298059825442386935848) (lf 5436416009) (lf 5436416009)) (node (lf 1810649) (lf 141297310908438) (lf 1810649) (lf 1810649)) (node (lf 3473689) (lf 1126027458379579412) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1122437) (lf 3211559) (lf 945838390623223830) (lf 1122437)) (node (lf 100067236446375) (lf 7895918111459421437968) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829979639883) (lf 7379517379178834346028) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621361844068098088) (lf 1157552657918656538) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7527046286980976582794) (lf 3293523) (lf 127556905664586) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 9371756720948718764056) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 7896125296833490157620) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1044950573076250706) (lf 2007157) (lf 2007157))) (node (node (lf 1252030385236410391) (lf 3506557) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1531963) (lf 7379508363183486566428) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9372026963314640552008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 7453232280287582666764) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 900815587817930787) (lf 15944730714125) (lf 15944730714125)) (node (lf 499761) (lf 7896026205547059920926) (lf 499761) (lf 499761)) (node (lf 6241755165) (lf 693632416597884942) (lf 6241755165) (lf 6241755165)) (node (lf 3260675) (lf 9224416950041839468558) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92919001391241) (lf 3195187) (lf 130852219371546) (lf 92919001391241)) (node (lf 128104984289447) (lf 7896026197850478526480) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 6862999539014284247086) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 1056818) (lf 16980517069) (lf 16980517069))) (node (node (lf 96217938927759) (lf 3473761) (lf 137454926381166) (lf 96217938927759)) (node (lf 11363716797751741530132) (lf 7896107267041817853976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728595) (lf 8043618185729653817398) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 1126035157578367094) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386017198226) (lf 878294295977984016) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 8120901657) (lf 9372081014206750490710) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 1044913185855012878) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1144021519950659638) (lf 1302559) (lf 1302559)) (node (lf 1515681) (lf 7896125284738862252062) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 84671052595220) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 13288128532) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597722763) (lf 3440961) (lf 134151559610406) (lf 9597722763)) (node (lf 1417357) (lf 7379400274593406222360) (lf 1417357) (lf 1417357)) (node (lf 43435743043599) (lf 8855337970971087274030) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 16375513121) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 3285391) (lf 9076743949046417866822) (lf 26939175854089)) (node (lf 135802102669479) (lf 9371927857734559154200) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852417045) (lf 9298122883533751631926) (lf 7852417045) (lf 7852417045)) (node (lf 135805995245751) (lf 74770146295816) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 918841536568459288) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9298122869240100470812) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 747686057956655112) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243663455) (lf 8559982882616152113166) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 105014032031887) (lf 963882483530252364) (lf 105014032031887) (lf 105014032031887)) (node (lf 118211393167559) (lf 8855220874082240544808) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056863) (lf 141303216979988) (lf 1056863) (lf 1056863)) (node (lf 3195157) (lf 1098987168514752532) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9887797112474236461066) (lf 3539273) (lf 13288128562) (lf 9887797112474236461066)) (node (lf 855780697969049742) (lf 7379454317788934766616) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 9372080992216517935150) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132323012656) (lf 141303619682354) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850312) (lf 3424633) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 9150296715071022415900) (lf 3825639465) (lf 3825639465)) (node (lf 103367511432038939215151126) (lf 8043744288718243676218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456473) (lf 7748524298456525225992) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 120407060603027) (lf 783713199668355102) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 8043555122140730982430) (lf 12819325111) (lf 12819325111)) (node (lf 138003407855771) (lf 88520081440780) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881518900173848766) (lf 945833992576712718) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 9371927866530652176424) (lf 114912455614601) (lf 114912455614601)) (node (lf 1777873) (lf 1157559254720086038) (lf 1777873) (lf 1777873)) (node (lf 3244315) (lf 84672461881366) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 40133852274697) (lf 3408169) (lf 8781695096670051434518) (lf 40133852274697)) (node (lf 12215238823) (lf 6641602564839673528336) (lf 12215238823) (lf 12215238823)) (node (lf 12175256455500821782538) (lf 8855274919476792344620) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 136905372803273) (lf 1157560354500165658) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 43431850270731) (lf 3490133) (lf 137452510462026) (lf 43431850270731)) (node (lf 11879686289) (lf 7896026202248525037592) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 7896134304032744914996) (lf 5436416017) (lf 5436416017)) (node (lf 8389566517) (lf 1157559258746617938) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421443301523) (lf 3408255) (lf 87421443301523) (lf 87421443301523)) (node (lf 67624193450011) (lf 9371756723147742019612) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061472918) (lf 9298122895628379537484) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204713140467) (lf 115458116829196) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 51129237069837) (lf 963877534318641198) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056817) (lf 7527109338470707314718) (lf 1056817) (lf 1056817)) (node (lf 14832853149) (lf 10805690382) (lf 14832853149) (lf 14832853149)) (node (lf 3326211) (lf 945838390622994452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 756688309946753156) (lf 3391797) (lf 1125984577425653786) (lf 756688309946753156)) (node (lf 15637815465) (lf 7527172381168909221904) (lf 15637815465) (lf 15637815465)) (node (lf 6241755149) (lf 9371756733043346669614) (lf 6241755149) (lf 6241755149)) (node (lf 16913400012) (lf 17248600134) (lf 16913400012) (lf 16913400012))) (node (node (lf 113810124955787) (lf 3162467) (lf 909835981346619442) (lf 113810124955787)) (node (lf 134153036562613) (lf 7600977376260437671960) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953375891) (lf 7896107283534492270646) (lf 120410953375891) (lf 120410953375891)) (node (lf 1684415537923154006) (lf 7453115184498247565320) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 13745439023113) (lf 900799095143424016) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 7527172387765978988572) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9372081028500401651824) (lf 16711885001) (lf 16711885001)) (node (lf 14020102025499227422780) (lf 5682272792713718054926) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696870927) (lf 963877535123947578) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105505) (lf 8043708244528061857822) (lf 2105505) (lf 2105505)) (node (lf 14967070927) (lf 270356) (lf 14967070927) (lf 14967070927)) (node (lf 3244301) (lf 15972810772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13624270987) (lf 3547567) (lf 7748524314949199642662) (lf 13624270987)) (node (lf 61026049777679) (lf 9150287705672744402968) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330831) (lf 8043699246124900122670) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 16510099574) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82208726765350394861289480) (lf 3457393) (lf 8781695125257353756746) (lf 82208726765350394861289480)) (node (lf 135801968320663) (lf 6198817663272125448220) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9372062982216054931510) (lf 1761367) (lf 1761367)) (node (lf 1117028513516011702) (lf 9076491713382424199176) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 50031738724379) (lf 1134990677302861848) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 9298140883638609985564) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 891801246032773128) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711704186097745982) (lf 7453232281387094294542) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843104918) (lf 981897981551394894) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117661570228418) (lf 9150404808059149271080) (lf 117661570228418) (lf 117661570228418)) (node (lf 1056857) (lf 137449758998548) (lf 1056857) (lf 1056857)) (node (lf 3211543) (lf 1107996566926999572) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112709673787531) (lf 3293515) (lf 15972810802) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 9297933715856727310360) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 7600878312461798129716) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194321) (lf 909835987185123398) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 3539321) (lf 14161240211) (lf 14161240211)) (node (lf 8120639529) (lf 7379454319987958022172) (lf 8120639529) (lf 8120639529)) (node (lf 119311441748119) (lf 9150566947541339553850) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360888) (lf 9224416946743304585224) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120407194820755) (lf 918841536971112478) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 7600842271570151194654) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956933029675162) (lf 10805673996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056889) (lf 7748524301755060109326) (lf 1056889) (lf 1056889))) (node (node (lf 12148088965) (lf 7600743184681767469072) (lf 12148088965) (lf 12148088965)) (node (lf 1044953874766045382) (lf 7600842279266732589100) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1712289) (lf 1157562553255018518) (lf 1712289) (lf 1712289)) (node (lf 3375389) (lf 7748380190965030502422) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 1204357) (lf 3522845) (lf 115458787917846) (lf 1204357)) (node (lf 12081004676) (lf 6862891436130552741904) (lf 12081004676) (lf 12081004676)) (node (lf 1044953874766045320) (lf 7600869300864496861228) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1982658) (lf 10335821850) (lf 1982658) (lf 1982658))) (node (node (lf 112710479126669) (lf 3539277) (lf 115462009143366) (lf 112710479126669)) (node (lf 7583703087) (lf 9297942723055982067736) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 7896044232040197341236) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 1098987168514752545) (lf 16577896691) (lf 16577896691))) (node (node (lf 3557007381) (lf 3309947) (lf 3557007381) (lf 3557007381)) (node (lf 16711622839) (lf 8043555121041219354652) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 9372080998813587701818) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979499) (lf 9395404812) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 6862900449933387776138) (lf 1144021518340046878) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 7527082316872943042590) (lf 17114325151) (lf 17114325151)) (node (lf 6241869901) (lf 1157552656979132428) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 8560199055398266290190) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1188989886728896521) (lf 3457325) (lf 7748380193164053757978) (lf 1188989886728896521)) (node (lf 57727649128457) (lf 7379481334988652527632) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813212455051) (lf 9371846803936382615596) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549880488) (lf 141298384650278) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 43433863667727) (lf 3391835) (lf 137453047332946) (lf 43433863667727)) (node (lf 32439284441139) (lf 7379535382582227583000) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448465) (lf 9371909858729212428340) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 1157562557281550418) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782161559) (lf 109964249595939) (lf 118209782161559) (lf 118209782161559)) (node (lf 138001528610971) (lf 8043600157037493141532) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120901719) (lf 9371927887421373104206) (lf 8120901719) (lf 8120901719)) (node (lf 138005018534075) (lf 137448349712396) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 85837127663781805736230924) (lf 900827139937992756) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 9150422816960100646942) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 1044923633766301710) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1098962979258581012) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3522871) (lf 9224470999834437779482) (lf 1138699)) (node (lf 1417261) (lf 9298122862643030704144) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 7600896323561772761134) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 17248698450) (lf 1957999) (lf 1957999))) (node (node (lf 927837190414786698) (lf 3342691) (lf 1126010965704917042) (lf 927837190414786698)) (node (lf 65424633258023) (lf 7896134288639582126104) (lf 65424633258023) (lf 65424633258023)) (node (lf 1089988771729391762) (lf 7600977392753112088630) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775538391) (lf 639585917232857096) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 101715094462601) (lf 1080943082922598416) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 7896125283639350624284) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 137449759055994) (lf 67626206978075) (lf 67626206978075)) (node (lf 139105067049149) (lf 7453160223793056235534) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664234464075638292494) (lf 963880284506996808) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 630857) (lf 9298140884738121613342) (lf 630857) (lf 630857)) (node (lf 14967038111) (lf 17247387668) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 115454224252948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 42332338626571) (lf 3162439) (lf 8781559997477323096102) (lf 42332338626571)) (node (lf 91277957943850287122137102) (lf 6862900447727854010392) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967755) (lf 9371909855430677545006) (lf 131405666967755) (lf 131405666967755)) (node (lf 139654084812974) (lf 17249026170) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 79724190736521) (lf 3211639) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 6862900449926877265948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 9371846811632964010042) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295513) (lf 115457848393736) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10404224882845128286218) (lf 900805692213190684) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341883) (lf 6862945487022662680606) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 1157552656710696968) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578824415) (lf 127552879132686) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270365) (lf 1135024766928781398) (lf 270365) (lf 270365)) (node (lf 57729796874311) (lf 8043681228427855724584) (lf 57729796874311) (lf 57729796874311)) (node (lf 1827025) (lf 10805755926) (lf 1827025) (lf 1827025)) (node (lf 3375385) (lf 1071984262045827092) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 135249997512726) (lf 1597587)) (node (lf 1324087979945549858) (lf 6862900443329807499280) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 43435877294091) (lf 9150395803058917769260) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129453998121) (lf 909811795781828634) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6346382602072256233604) (lf 3195219) (lf 135253218738246) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 7896017195049270280216) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 8043681235024925491252) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 1107996569813041226) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 8043564128240474112028) (lf 12416524441) (lf 12416524441)) (node (lf 122609976533143) (lf 9298122893429356281928) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727731871803) (lf 9002704739286475030540) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618171440365453450) (lf 1080956277062172707) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516145) (lf 7379517371482252951582) (lf 516145) (lf 516145)) (node (lf 1024093) (lf 1107974028415385612) (lf 1024093) (lf 1024093)) (node (lf 3219847) (lf 9076743918260092289038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92919001325701) (lf 3440943) (lf 111061009776666) (lf 92919001325701)) (node (lf 12416524455) (lf 8043591143241168617488) (lf 12416524455) (lf 12416524455)) (node (lf 927853687049044106) (lf 9298140892434703007788) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8255299691) (lf 1157562554328760358) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593105864873607183) (lf 3375457) (lf 137454523727976) (lf 9961593105864873607183)) (node (lf 1482805) (lf 9297996766251510611992) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 9372080995515052818484) (lf 16174948553) (lf 16174948553)) (node (lf 138554908754100) (lf 1157562558757945448) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 118209782210711) (lf 711647908310794256) (lf 118209782210711) (lf 118209782210711)) (node (lf 1126004373065261210) (lf 7600896313666168111132) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 729113) (lf 9371927891819419615318) (lf 729113) (lf 729113)) (node (lf 1144052860663316666) (lf 9529622542) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 990895282853224602) (lf 900827140072210486) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1548449) (lf 7896107270340352737310) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 1157562552718147598) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 945847186716147732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1812062219) (lf 3350935) (lf 115459861659686) (lf 1812062219)) (node (lf 1450157) (lf 6641530511643681980440) (lf 1450157) (lf 1450157)) (node (lf 990906280989769868) (lf 9297996778346138517550) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826572574767) (lf 15972810785) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 3342697) (lf 8560199086184591867974) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9298122867041077215256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 7896134305132256542774) (lf 761939) (lf 761939)) (node (lf 136905775308983) (lf 9076437670186895654920) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454294) (lf 900803493189935128) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 8043708243428550230044) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 88519813005320) (lf 67626072694859) (lf 67626072694859)) (node (lf 2089087) (lf 9076473702282449567758) (lf 2089087) (lf 2089087))) (node (node (lf 87421577519247) (lf 1135017070347386952) (lf 87421577519247) (lf 87421577519247)) (node (lf 179225630408775) (lf 6641602578033813061672) (lf 179225630408775) (lf 179225630408775)) (node (lf 778333) (lf 115457378631700) (lf 778333) (lf 778333)) (node (lf 3490065) (lf 137447141163028) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217707533) (lf 3293511) (lf 9076743931454231822374) (lf 42334217707533)) (node (lf 131404458746023) (lf 8043492068447412797464) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439695047) (lf 9298239972726016966702) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 127554154201138) (lf 1974385) (lf 1974385))) (node (node (lf 6493974569610265067656) (lf 3342711) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825655849) (lf 7895918118056491204636) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 9371864826031473524794) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955257345633878072) (lf 135249057988616) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 87421711769747) (lf 981891931620196380) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228243487) (lf 6641602572536254922782) (lf 4228243487) (lf 4228243487)) (node (lf 138003676356763) (lf 1107974028146950152) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099734106334) (lf 137448483930126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1319069) (lf 1144046259834699888) (lf 1319069) (lf 1319069)) (node (lf 7047028745) (lf 9371846801737359360040) (lf 7047028745) (lf 7047028745)) (node (lf 1810641) (lf 909815645481811990) (lf 1810641) (lf 1810641)) (node (lf 3490073) (lf 1108019656671526932) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1155205) (lf 3260711) (lf 7748542320551616135190) (lf 1155205)) (node (lf 100067236446375) (lf 8043492064049366286352) (lf 100067236446375) (lf 100067236446375)) (node (lf 50033081278475) (lf 7527091331768779194412) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621357445551554600) (lf 1157555956453589018) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7527046286980775231620) (lf 3342675) (lf 130855440597066) (lf 7527046286980775231620)) (node (lf 11879702673) (lf 7379517368183718068248) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 8043699249423435006004) (lf 7583965261) (lf 7583965261)) (node (lf 8389599349) (lf 1157552661676752978) (lf 8389599349) (lf 8389599349))) (node (node (lf 1252047977422454807) (lf 3539325) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624059232307) (lf 7527082315773431414812) (lf 67624059232307) (lf 67624059232307)) (node (lf 8191327264458147414166) (lf 9298276015816687157320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 67627146502203) (lf 9395650572) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 33537051025429) (lf 900827139535339566) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 8043600158137004769310) (lf 466993) (lf 466993)) (node (lf 8389369885) (lf 1157509776159227918) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 10066509844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 110511187435657) (lf 3277107) (lf 134150754304026) (lf 110511187435657)) (node (lf 128105521160359) (lf 7379535378184181071888) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996941) (lf 7896017207143898185774) (lf 5167996941) (lf 5167996941)) (node (lf 16980517037) (lf 2105394) (lf 16980517037) (lf 16980517037))) (node (node (lf 113810124972175) (lf 3490145) (lf 135256305746036) (lf 113810124972175)) (node (lf 11363716799950966136852) (lf 8043681219631762702360) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107619411) (lf 9297996782744185028662) (lf 6107619411) (lf 6107619411)) (node (lf 69827109511223) (lf 1157562559697469558) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386419859607) (lf 783705503086960656) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 9150422815860589019164) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 9372026973210245202010) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 1098956382188765198) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 17044242358287) (lf 900827140340645946) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105529) (lf 8043699237328807100446) (lf 2105529) (lf 2105529)) (node (lf 6375989279) (lf 141297579147284) (lf 6375989279) (lf 6375989279)) (node (lf 3326217) (lf 13556596756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10403029131) (lf 3473729) (lf 135251071254566) (lf 10403029131)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 52232104534031) (lf 9150485876150976970798) (lf 52232104534031) (lf 52232104534031)) (node (lf 13503584177088541573166) (lf 16375881844) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 26939175837705) (lf 3375473) (lf 9224317901636362715206) (lf 26939175837705)) (node (lf 105015642742935) (lf 9372026936926361485336) (lf 105015642742935) (lf 105015642742935)) (node (lf 761877) (lf 9298140897932261146678) (lf 761877) (lf 761877)) (node (lf 140204310192311) (lf 82472499068936) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 963877532842246168) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 9371909845535072895004) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961290) (lf 9127075848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826975227999) (lf 9224065669270903930894) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 105014031999119) (lf 1135019269370642508) (lf 105014031999119) (lf 105014031999119)) (node (lf 963883583378350274) (lf 9150368779262130241576) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 761945) (lf 134148203487252) (lf 761945) (lf 761945)) (node (lf 3277077) (lf 1107994367903711252) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9887797121270329483274) (lf 3162443) (lf 13556596786) (lf 9887797121270329483274)) (node (lf 1071961176731410598) (lf 6641602569237720039448) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532717199) (lf 6863008549512073887796) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 135250735710258) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825639449) (lf 9297870667660967264284) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 9298122885732774887482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641238745) (lf 8560235080896750436360) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 102814874558603) (lf 878304192522305566) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325103) (lf 9297933719155262193694) (lf 12819325103) (lf 12819325103)) (node (lf 138003407790235) (lf 725162012774154252) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105473) (lf 1044913185855258638) (lf 2105473) (lf 2105473))) (node (node (lf 417827) (lf 6420151563962208682000) (lf 417827) (lf 417827)) (node (lf 128107668906183) (lf 9372026945722454507560) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105561) (lf 1107974029086474262) (lf 2105561) (lf 2105561)) (node (lf 3277083) (lf 8559982887014198624278) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 40134926016521) (lf 3457321) (lf 9076843001849941131286) (lf 40134926016521)) (node (lf 1384489) (lf 6862963493724590800912) (lf 1384489) (lf 1384489)) (node (lf 12175328513094859710474) (lf 9297996777246626889772) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136905372803241) (lf 1157562553523453978) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 25840603766799) (lf 3539285) (lf 127557442535506) (lf 25840603766799)) (node (lf 16174686381) (lf 8043600154838469885976) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 9298086853637220974644) (lf 7583965201) (lf 7583965201)) (node (lf 1675407239156768820) (lf 1108000967859552338) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 3441023) (lf 100615582834835) (lf 100615582834835)) (node (lf 67623924949019) (lf 6863008536317934354460) (lf 67623924949019) (lf 67623924949019)) (node (lf 9076798001593970114710) (lf 9371909871923351961676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204713140443) (lf 127552744914956) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85835946946058649289785356) (lf 1080959575597105187) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788214909369626001440) (lf 7600896314765679738910) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 17248141326) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 1044917583901540372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900803498022609028) (lf 3424565) (lf 9224281848650087874586) (lf 900803498022609028)) (node (lf 12416524425) (lf 7600959357463881646096) (lf 12416524425) (lf 12416524425)) (node (lf 12249052440094493458444) (lf 6863008546213539004462) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16913399980) (lf 13556596769) (lf 16913399980) (lf 16913399980))) (node (node (lf 113811198697611) (lf 3195235) (lf 945864778902454322) (lf 113811198697611)) (node (lf 1499191) (lf 7896125281440327368728) (lf 1499191) (lf 1499191)) (node (lf 133605092909203) (lf 8855337975369133785142) (lf 133605092909203) (lf 133605092909203)) (node (lf 1684415537923153974) (lf 639585915219591176) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 84628054144109948558278664) (lf 900827137522073616) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094074925) (lf 7896107269240841109532) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9372081032898448162936) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498824769596) (lf 6124994650483552600078) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882915343) (lf 981891933633462330) (lf 52228882915343) (lf 52228882915343)) (node (lf 9445588753034933305504) (lf 8043744273325080887326) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587355) (lf 1318932) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 16375513108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13624369291) (lf 3178821) (lf 8781541983078813581350) (lf 13624369291)) (node (lf 11142112670088899641358) (lf 9297861658262689251352) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 100949364644900102929465414) (lf 9298086850338686091310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 16509837430) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907356971112272592904) (lf 3482023) (lf 9224471026222716846154) (lf 82209907356971112272592904)) (node (lf 855785096552431766) (lf 6346391615862070296604) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426915254355) (lf 9372080996614564446262) (lf 65426915254355) (lf 65426915254355)) (node (lf 1144050661371592886) (lf 91268592222216) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 32437673615371) (lf 1135014318682636312) (lf 32437673615371) (lf 32437673615371)) (node (lf 1564735) (lf 9371927859933582409756) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 1157533965012746248) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138711701987074490430) (lf 9529868302) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104910) (lf 1080977167783411747) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 9371765736944066543656) (lf 1646665) (lf 1646665)) (node (lf 1056849) (lf 141304022384660) (lf 1056849) (lf 1056849)) (node (lf 3227927) (lf 1126010965704917012) (lf 3227927) (lf 3227927)))) (node (node (node (lf 95118293049483) (lf 3342667) (lf 16375513138) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 7527055291976643887128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 7896026217641687826484) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194289) (lf 945864778902454305) (lf 16175194289) (lf 16175194289))) (node (node (lf 115459056910483) (lf 3187075) (lf 115459056910483) (lf 115459056910483)) (node (lf 8120639513) (lf 8043537106642709839900) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 9298140900131284402234) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 6124958620587021942796) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102815008776331) (lf 927828389891694622) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292319) (lf 8043564129339985739806) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029609626) (lf 17248124940) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056881) (lf 8560181040999756775438) (lf 1056881) (lf 1056881))) (node (node (lf 12148121733) (lf 7895891089861657165840) (lf 12148121733) (lf 12148121733)) (node (lf 972891882211819656) (lf 6715425585324827770924) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9445732885817342951584) (lf 747686059164614682) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391773) (lf 9076545764274534137878) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38ae73a8e2b076e0ea46fa82df23e547ee3c387830c7d2fbe3c3878117de182c8fd4bef8f0e1e045f78d14a41f1784906c7eb11ee22ca3d2c7a50f99482e48d8808a41305148f081a6a40f1b0c902c83511cf2404473520384620812900c2c9011947fe02b8176a3fb1e143c083b707520b7c17086870a261b62154c1f505513a1603d80109abf357c1f78e84a3f718445fb4bef8c1a2fba8fccad90d722b428fbc7830f021e1469f87871a7a17ec2fb84071a36182c00e8d66a3eb1e143c187811a7e1ae469a4e8587ca3a1288bc7870f0a18b43c08d3b15ae2fdc68a86110042359a716ce79222e38b288cc699223147ce162808ca3e31ea43e850f5a1ea180a8f7c7850f061ac28f6c057035d47ae2fd83bd077600e407b51e98f0a1e1c31351e78f0e1e148f2c2330c4d22f645e8602a3c7149c37751e18ffe243c3f448dd8f4a23728efc535239147763c387850c4e00ec31251db848618b26afcd5f07c6359a8ecc0fd0021475e12a863ea3ab04140818b1ca3a7005c00851d1802600428e7c015002147363d48822a397182420351bd81f2004266ec05f0021336e881886697bf0a4424f80e4811b1e043c28cdd0a5a0232594c291093e19e24dac3430e7d02363c387830c7a18fc3c085f1077a0ec48de89b5165202340d949b5936a1e043c28cdd0f0e336c3c18cdf0eee17dc1de83b70b2e0d2439f91c9121a0e5c17e82ff0f422f7c55288d902a619e401d849b198947261a485970dde1cfc8e3c8f3238b243c48651bd8f061e043c28cdd0d2e337a74ec5fb077a0eec04480f690c722b443149b58f0226d474e91bd23871a2c30351bd8f021e1466e878319be1e1c66d860d17be18fc0fc91bd19053a768e187810f0a33743c18cdf0d2e471474e47f18f521fc28e2c4d31bb1470e3c387830c7e1e043c28cdd0f0e336c3068bdf0f0607e435851c1806600428dfcddb0dca374a8dec6991cb146ee3058e4ca37305743878e1ea36f4504479485f8792180c42f88ff117946d62f883bd076206ca8d9c691065546c6028841ea35f016c0c851ad8f0e1e0c31e489389721e56001889311aa1e528d5c1cf031146a601391a790261eb647f87aca34b14241ee51a381fa468602d8010a33f1e042e485fea33b187c381519b8b16169c8ca4b09a3360cf419c8b08a3372c141a38b38a3331df429385a70bc1465e293877d05e60da435c839f0dda1e8c42a43dd87820f728cad153034d05de1d485e903bd05ce0bb81730021464e02b8092a3230d548c7c1ef035d462e2f0918b0eb546362f0914323174594457518986aa07bc0ba81aea30f0f1428b49199232246c485518583de0d3c1ba83bea30745e42bd4a6381460284531418d8d12181a0c5c18d0016062a8c0c5e90bd60efa8bfc68d05c545f6535809f150145ee429839ea2f3131426386910afd2eb6006805f07b612025bdcbad014602845bd4bad975a027c6295167a2ce0e7a8bbc6870db545d61e08010a2e7015c0475171a2ca1ff28b7c7a91175447610982de8fbb44743ee47a38f4623d28a9c5e10ffe243c458419fa2a6067a8b6c90f104922664878898916f1e9c45b85e0a2d717942404885917222128b4c2ed0d760e7c8a1916790a2459648d8918a2c710942bd516192021f728afc2b7107b0e7c41e890f10a5457629e8700912305b444887f591d21fd28adc6230e0545660f889070bee0efa41fc8f7107d455e3468606829707c40a551558952101a8a9c805073e1e9c42c4dbb9b7236ec1df51519c6e38cc1df514f9c4638941df514d86ea0ca26e1cdbf1b860efa0a8c1f10a7e0542483c1f102a11fe63fc88ad120d452e435914991d21f123afc7790b621d7a8a3c7610dc1212648d884887af0f041eb51458ef216d43af51438ef21d7a8a0c90f0ffd44fe3bf8677227b0e7c46e88df10ad44ee00683dc9143246c45051399236222245fc8bf0c0544de40b87e191aa1f826cfc25d1b3d44d62f885e9077a0ea40be857d01f60772437c8ad10dd206e3c887f48f3f1e7c40d483790360f4c3cf88708f8724043e1478f8a1204e2108c1f50f1e08423cbc8370f2e44ce3ca800299b31e1c3c2860f0c223362898c7870f021992897c3d3225b12e44348901111d21ee474887a8f17217c3c587898f12000a88ac1f5222901e602580788fa723fc3e9416b809606540b5512583ea4492895c2c709ce449a44ac8ad1129230e30188c3224723544495121a246448434491299c8e134472c48158c06205448088bea2431e0c3c09120a24f12e41568895115a20e2892c25d0421448e3c187810d224486884872aa23f0b1c88b511d920220d288dc1f5058e4446301911105591e3e40a878f106a0ab288cc1051bb10aa615488350f1e20541075117858a37e288ac2c70559444e46186028f7323fc3dc51119186443e46a88368f2323a43c8510d81ce0154063510b8d7631ca882d105084544261d883a9065121f6456887c8f27108443d8793220f1e440015105a1e221ea43bc877220723fc42f51018f0a1e0428386d8a1ff084487bd0f710291e6e30188c50f331e6c3cc800280f3065403c50fd80aa004287dc3d321f321a487bc78f0f1b1e3400150f5917e43ce4808868a1e31e4c460c8c10c0543be28484caa1db23a446050eb92022052874c1f50421439e0fb82a8a1cb17ec2fb83d507f9) (ReplayFast.packedGroup 6 0xedc0a98015076e1e043c287871a76149c4f787770762445c008811f057a1a54375402f877a0edc2fb815300321e043c287871a76149c45887c90f0634f42cb81e713de1ddc01d802f1a2a12742f0919901c616cc69b809b179604740bb8181002107163c0878710a61e0c69e834903ce1e1469d8777024a049c5e5808d05e60dac1cf87810f0e207c656880b03ce01f43c28d3b0bf617dc1de83bb076e054c44e8907149200d40798bef0c5a026c6e98d87032a0712483c7870f020a341448bf703f230c244ec7870f0200dc01d8a49051a2fda40fc85310161fa43c187810f0e34f41a481e700fa1e1469d87770bf60ef41dd82f9103e2b5c44e85d10a4e14c46988d15243a04940938bcb011a0dac1cf81cd013603cc5248d4b0f0e1e042fb83b7071e0a340688bf7039a00ec5e58125120d352e3c087870f0a34ec44e85311a2a149c69885d10fd2207c56b82f910a6202c3c18d3d0692079c03e87771af204940938bcb011a0dac1cf81cd051a03545fb803b1a9522763c087870f0a34ec3f4881f15ae0be43c18d3d0d3223cc4f787770bee0ef41db86eb0dde054c0a7889d023e004488bc07d243646b25f7c035006e2fba70ec8b110161e0c3c087871a7a165c0f3807d0f0a34ec3bb85fb077a0eec35c808d02462f2c2d985e1038e026c06980f31491047e3c087850f0e34ec090811f1a621ae4046489d806200bc5f7481f85f2079c29a8101028101f63c0878700fa47b444e8ad6810b46fc6ec407d80fa479c042412b91be207a042c12b1c3a1e043c380170f0a34ec8f68ad705fe14d403187831a7a17ec2fb8407003200f4101808516c2165c1a48e79820638ae0f492089c3b005c8f68043222d37a628382e2825701f48f3823103f204aa6d7c7850f0245da638c0f911e3015c008412b8f061e043c38d3d18620d1c0958bcb00fa1e1469d91ed15ae0bfc0f4806313de1ddc2fd85f7080e34546af83d911e2084c638836f05020e7c42988258f42209412548f18f061e043c38d3d068e04ac5e5807d0f0a34ec8f68ad705fe14d40f48777011a0874086836b11e22924144801d10ab0e7c0a188550fd723dc3f548f18bf60ef41dd80b901e904ae42187870f0227bc1db83a9025623c4171812923a523c642187810f0e27bc47891d2913b1e143c186b1113923c63c08787075217a41de812b00fa0b740ee81550d661e1469d91ed15ae0bfc29a81e900c61e0c69e877702de2d8444e859706921a540d291b70dd504ae3c0878723da2b5c3c2812b0db61a1c44ec7830f021e1c69e87851a760edc1d882bd223104ae04688430f021e1c4f7812b23a51ffe42a839e82571e043c287871a7617dc2f483bd07521ffc35c8d310256146407e81dc90870ef402a91fe8fff1e043c391ed15ae17dc2f487ff01f203f46fc851924491ffe2f483bd07521ffc0ee416f8be20ef41d8816f035d1ffe085807d04121e043c287871a7647b456b82ff0a6a1e0c69e87770be20ef41d883a91bd206bc34a8b610dd6165c1a488f111e61eac3d08843121a0b4439d8361246101f63c3878113de1e1469d8017113a01f400880f90ffe2f2c094812b011a34c436f86b91c3a39e489091091d6e0c7c68147ff8f061e043c38d3d0762227400b89ef00fa004407c85f1077a06bc5b0834923da2b5c6f4869502161e1469d82ff0a6a07a43bb83bb076e0ea43ff87a10fd2214c47981430dde1bac00c86090d6609141708bf7011a089c8f947ff8f061e043c38d3d0762227400b89ef00fa004407c85f1077a06bc5b083490b2e47b456b8de90d2a03ec0f480630eee17a43ff890d034a1cec0ac87050afa34da03ec7870f061e041de83bb0752015402b8daf04ea05dc6388bcb013e292403e807b0c8937a63c187810f0e34f43c28d3b0be20ef41db83b101f20af40d78cad23aa1a646ec489d8f021e1c8f68ad7076e0ec46f48e2b057a1e143c1889d0d5138ae3c387850f061e046568e2b113a1aaa715c7830f021e1c69e87851a761a64715489d8f0e1e042fb85e9076e0ea4343868b05ce146444e5225822234c288cd119195936be3c187810f0e34f42f885e907620ea402a805700b24484197857f1b5e340c3878d36a44307a40a280e5243f1fac47b87ca913b34c4088808c8f4f136c3d3889ca3db48748f687870f021e1469d811d243e048408f80f917962d84698808d0dbe1ae49158e1c908f1ea442351eda442487408580630f0e1e044f783bd07620ea4008805500ae01648f6817716c22f2c912922d011a049c69885b324521e0c3c087871a7a0d242cb81e70eee0ec41d481a50ffa20143d587a7101224540e4873b06ca48c6382922f865e340a916c7830f021e1c69e83490b2e079c3bb85f10bd20dac91681a50ffa20143d587a7101224540e4873b0b5a1c142bf8d36a45b1e043c3922b87620ea4914c1570652340a913c91b108548963c087870f0634f43c28d3b24470edc1d886950d320af465652218bee0ef41db801302a5487e2f883bd0762487407c81aea3db17c41de83b123d948761de83b70bee053a8a9d1530349486e3c387810bf617c41de83bb0762113c214805d00be109c69b80f3036205dc6948a4916c22f2c05081591b2d486647d921791721fba90ac2870cf1484e71e83e31c99484602e8010a3e70dac1cf4e758692069a4dac6991369)) (q (ReplayFast.packedGroup 6 0x1f45258bf900c60a4424f860d05fa03943d087cf0a1222e469a88fb23c51eae3c087830f0a34fc3d5802e921b0bf417f8bf900762b6a483c2af23dd05de171817690a7015c8ec47aba376346a3d0cdd309a63a5a0bbc17719bd18b63c187810f0a34fc2fb85e9076e0ea428c82e31a6a023435c81131bf1149e2cb8e7510221cfa230c509026501f603e91fa82ef1e0c3c091f508c234d203ec17700fa1a541e087850f061e043bb85f70be217a41de83b7076206cc0ff801101f203f4429814f0f56298456c8adb0b2e0d2439f890d0f4223cc483808d1b5e0bcc28c8ad10c5a149c3754907878201f40bb81ff002203e450d485382ee01f41e081ff002203e43c28783076e0ea451d8ded057e36bc88f8de310a6086a3d5c3b1078201f40bb81ff002203e407e89070be20ef40d98695005e1e143c187810eee17dc2f48a1b011a36bc08885191a6a34cc5ab87ab0202183465381f917e1286e3c28783076e0ea450d49078f0a1e0c1db83a91b8e36cc4838a3b811a286e17189ef8d0e1aa2483c2bf059236bc6ed489d83d20bfc29a814124321bba444c59706921cfc0d18811922a201645c88048f570bfc8ef472d8d0e181a316c7850f0247e20ffc1ff23dd11860888df882ef44240bb4215842a2d7c59d816315f108564f78bab02b234020bbc5f10f0a1e0c2f48177042a15f434586a8842b1e0c3c086890e5505de0bb87830f021a2439641778be20ec41de81b10f0217ec1dd83a9042a19ac680846101e605dc51d8bab02b2365c050809f235a33cc40f827b08e218b2230c7810cd634042f883b1077a06c410a807d0bee17a41db83a908c2387c2a48e110a9e384c408814f03ba37845588bab021a043c0468de919f115261e084730865118604d87810f06341c1a485971a021a541e5802f0eee17a41de83a902b22eac0ee8811113a3a9c39d85510a92242c74887ab08e62224679849108c122762a98d85032a3742408c3c101f61a2c877466b9c12399c18f8e36842b1e0c3c08b6516be2cec3878e6680fb1a543c085f1077a0ec41d4807d0362085402e91fb06522c045888811120e19ac40f80bb113a2d7c59d8af902c6382244ec3b107520ca4580878115ae34045d581591c2a214c50d466b87620ea419485f1077a06c401787870f02095c335889d16c233cc3288d8916a2385a5b0c5f107620ef40d883a9065222743c3878104ae19ac0178e0902ba349c3288d8916a306546ea489d8f0e1e0412b866b005e1e0c5b28b5116be2cec328889c90230ec41d4832900ba2c04588809b0f061e0405e80bf103e20445b28af916be2cec38781631c3d2c463c187810e5d2c063c187810be217a42bf857b0d221caa408c3b107520ca456b81e70f061e043bb8d071a022eac2cb83490e7e16b41b78159122e072c3d4c7a910212b5e3c089ef1c1108563c38783042a18fa524d13d0cf1286e01787850f0234143068be293df05740ab8bc8920f1e1c3c2862710a707e48f7421580fa0f043c387830bf617dc1dd83a900c218f4213913104f608548f383d9043208c4203421580fa17c41d883bd03620ea41dd832900c21e1c3c1863d08521e043978427226209ec40f91fd011a08541058e24842b47bc2fd83bb077a03cc3c081f9042a286a40fc78110a62c4210ac3bb07520ec403e80610f0e1e0c31e8427226209ec3c0842906521cbc0fc8215043247f210ac08d005e0a4424f81eb0be20ec41de81b107760edc1d4827b042a207c6bf8853120e38040ca8dba920f1e0c3c0820b1b3e2fd45fc8be3113b1c3c75948538f061e0463a8c6b2372314203ec07d2359207e01787850f061e045b18b6516762c045a88b1105e60cf41b0860d0ca244fa03ec5f100be01f2316c5f100fb17ec227402f8f0e1e042f883bd076201f401781b316c100be017807d065f17ec2f8844f2359047e0f3862c805f00bc08587830f021e1c69e83490b2e1e1469d85f7077a0edc1978155023e006440f86978a5a079c17f81030c5b05148f081a2823f1e043c287871a760eec1d483b1076e00bc085915915ae0bfc29a85fb077a01f407b8a490f0634f40f387770bee1a5c081811f0f421fa447981450dde007430484071a290cbe017810b0f0e1e0c3c085e9077a0edc1d481dd17960cbc69b815910a62b5c086808d0c5a387c8bf87288c5b1e0c3c087871a7a0ec41d487050e1e48ba197c02f02161e043c385f7077a0edc40f832f020636da197c7810f0e0ea42f4802f02160ef40ee8bcb076206ec0ab8d0310a62b5c081862d0e0a0cba429c02f0216487240fc14f15ad202e1a485970e76471c375462d8f061e043c38d3d0692165c0f3807d0f0a34ec3bb85fb077a0eec34b852d0e7624343d087e9116217848d684251a52124c2478a491a2a03dc8f5803700322fdc56b82fd028900be3c387810f0634f43c28d3b069200bc3d0890d0b2e1ddc911873e838b016c8de411f8f021e1c48687831a7a0d242cb87851a761ddc34b873e805f1e043c381e70f0a34ec3f4802f15ae14d417f8103028100be2fb83bd076e053c479807d0f021e143c38d3b0eee17ec1de83bb038a34c4293802f149203dc5f78035006e2fdc31682fd1b0e374c37681951c3900be3c087850f0e34ec0e28d31103e32b4483811f05fa00bc5fb411f8f021e1c40f8cad038a34c447985f7077a) (ReplayFast.packedGroup 6 0x1c6c878890295b307dc8884a4b8f0e1e145254ad79c5e3abc5148ab19cf60b146fe4a3b9476378c71682c91c4d183e306860f18ad298609e8a74949731b45ea861118a927be4f78eac948b03e40e78138947f1e1c3c28781188e31446268c4b187e1adc3268eb08e1b1c3438980329187230c25c4a298f0e1e145148cd9197e18346604a3b9c5a0b1c1658dec94531e1c3c28bdb17ba182c5ec4a1b902a083a32dc7510cb5284e27782c9199d1f463c287810fa127be7548df31ce21d4490047d18fa227bc35b86b5188527be3c087850fa2023435c8c66921b073c06548d192022342483cd2d0e1634ba463c8c70c0523d63c1808d196a1c2465b48db8e2a1c3c019402f8caa1944017489d945229140538a1290eb02840518b7e9087314c686864f1a151f165bd8a3e8f2306dc05880030f221f12411c1e702060bec0a24821803a0a24035922090370a7407948098b7e1dd23f7c5c50a291f46622910b18c5195e32b860d0d7d100e25982a501e9100620085f508051f3e25485990bfd19de3bf86768f9b12c407947778f060c3435386fe836707bc0d946eb86921cf2093c127060a0212316c5370b86128c2ff449182c61c3c153903c851f079c19d815d03450a2e294810f028106be0f5806d0b2a069a0bac1e7068a01ac0d341738ef6163c34e873e82df000c40d8166810f0bfc29a85e1241a0502042c53b029d00ce1458017010a015404d87830f0227c401783bd0be20ec4019801901ce0044525808703d60a4424f80e316ca1f1c0d7817302de05d448d81551a0e2f3469c880906ca16b40e5403380660edc1d887810f061e1469f87cf0f021e0c1de83b70bee054c56d80330be2005c4f883b11ada3764081813d16ca37d463881ae85171e0c3c091b5010e2d920bbc68d0e55021e01987830f020edc1d88087020e1baa043c7830f0200cc3c28d3f076e0ec43f74085810e00cc3c187810f0a34fc01783bd0bf60eec0428a4b01ea05dc68d860b092105de01987830f021e1469f802f07f600e43168bf90c1a3aaa042c08700661e0c3c087851a7e00bc1de85f107620a3c00a808503662d940bb83fb0c5a3aac6ec8d8d020e18340358caf17f207e461941778f061e041478019005e127c04383cb0f0a34fc3bb8d1b0c1614c41f88873117223845944085803200bc24f829103d6021c1e587830f021e1469f806301ca1f443e6885d11be22ec43a87ed010a346c305853107e1021600c808700661e0c3c087851a7e00bc3bb83bd0bd20ea41fd852d010a18b46d58eab0c1a135c5fc85e100762b6c14582ff02ee050a316c7830f021e1469f8033076e0ec43e740859bb20214268862d1ba10a3e01987830f021e1469f83b707620a3c3f7cdd90f9f1a6c375c2bd195d18b63479100810f1e043c185fb010e1e1c3c285f707fe346c3128d5e851f00cc3c18781077a17dc1db83b102a62b6c15e8105195d021e3c187810f0a34fc01785fb0bee021c304860b07fa346a043c7830f021e1469f862d121a18b414786eb010e1e043c180190f9e238c42e88230456090c5fc47cf805e1ddc33c47ab8fde22e43d0c8210455176e08185911c55021e00c87830f021e1469f802f077a17ec1dd85db0bb2127c24b8a4b1a4603cc01c80370112021c0318bf915b630cc5b282fd068a39e2375c62d0bf617dc1fe428f805e1e0c3c0828f05222fe401c8a4a8c5b00cc248c4911d5613646e944918f0e1e148ed42e791721f3a0e1c291093e03820bbc1e103862f32019c0330f0a1e1c0bb849105ce18b437587a123d6189a3d0c24300791bae01991dd02ed18b601981770f061e0431691dd15b518b60318177003200cc30486950f061e043c28d3f005e1ddc0f482ff0a6a1bbc47a88f70f9618b45ef8a4a8c5b1e140bb803305ce1e1c01c8626892300540bbc0330c121a543c187810f0a34fc3bb83bd0bf617dc1db815315b60b9c0bb810b113a0ffc03e801705171e043c18adb13e20ef42f883b118e206bc0818b6482ef0b9c3c187810f0a34fc34a83bd076e17dc0a98adb05fe00cc30487770a6a1bbc47a88f711b618b48f4817707aa34ac017849123de00cc30487830f021ddc0fc8c33051619e20bbc7810f060ef41db85f702a62b6c3c281768c5b0b9c2fb85fb07fd05de0bb86870db105de3c18781076e0ea40bb42e78f0a00cc3c3862480671e0c3c087851a7e27c401783bd0bee17c41db83b1006606bc0d9805705ce054c56d862d1a36182c6e98d67003a04f45258df3010246f2316c5f705ce17ec20342e7876217c41de8033036606bc02b87830f021e144f88013002203f40b780f9179a27bc31640338f021e0c4838caf0f0a34fc4f8802f077a17ec2fb83bb076e00cc0a9840715b6346c8fb860b1abe292c6e987a11ace01f407a8021027a01545fc8df301f607f400840338f021e0c4838caf16ca079c34a87851a7e27c401787770bf617dc1db83a900321eac17f85351436182c3068d1b17f20ff4019803900fa292c0318291093e03943e387cf0f9a246c45c88df105a23ec3f686eb02861acc0858a3b0022210c5e6810f021a34d466f90e505ce084c695820918ea02841b7865104cd28ee00581f9011d286e3c187810f562d940818dd28f5700643c1878116ca079c34a87851a7e00bc3bb83bd0bf617dc1db8adb029e1eac1fe80370076))) (q (q (ReplayFast.packedGroup 6 0x212e439884a9c5b0a4c1014e2789ba130a712c57501fa35e270fc3ad07660af270ec2c90559214e1e288529c2f0f148d14e1583ba032a6c2c35305260efa6c1cd851b060efa709c6e50c31384616390e69c1314540994e0189a23ec26fec2af040937e61638df5841e37b610f8de29bd323ac40b4de39a9608126f0c3e51d8534ee2758d3a9bb3139c1e84dd5894a0f626e9c233043137468b3875c9b8f0c241224dbb988e2b5a6dbc4dd07b936ce15280c69b5f09046d5c2b90409365e00b90fc8ad7090c1fd86288133441c3c5887b0ad5025604c80050129157e34884c9098e13e42af4d8d8e621cac1c088089b13004c0214d87860e1bfa174c46b07e60f62172c2e907460b926bfc3e307912f9e112820e8ad70f7c5f3455f8abe15ac2ff4d798d22132a6b6c0e9011d359e88183c88f171e2c1e44237846e357e169821a9a970abc8734d3f8e9e1b0a69ec18903de06a42ff4d3b8596046a69bc2ff10b534ce16590e89a63458408d4d2f901e0e7a694d0f507a1349e29c86fe9a2b151425c4d0d87c60f42685c0e70081341e1f483d09a07087c10d4d0197b608c415d821904360df41df4cf5827a33ce08c87e1226533663cc8ccf9072439a660c1cf018531d61928c74997f0ae41178204996f0ac48734cad895a03d263ac327077d31c638e860698d7168c1ae81b298cf1d9c3324c6384d63186116821898bf0dfc0f04c5788aa43ea629c13d021131461f283d097cf2f9c1ec4c4b857e0872623c4dd08a20f72622c2710431310e22883d88e871a243a18730988319bc3344c31819e441c3de807690ef107c43b83c897f3087c12b821897ef22fc5fac8e70d812fce1e0818c97e322dc4914bef90621e725d6c3c117592f9e228841e97c743cc1e847dda1ce1f7408c4bdf878231c25d6c01718e12d8e3a786bc95af154425c4a6388aa0f4a4dac67512372374458490f86da45a2480c1e72329067e0f3819e91ff079c8cd48f780be2d8a410c49d1041202e3bd880a810f07a4043452783ce149a474c77b239123961e2917891bf07d489545db8a5e176a34bc5910d2d22260f3888891ab016c5d648cb94c645f2464c05f15ad208e2978822851707a414546eb8ef61baa462c77d136922e63bf9214915b1e148ce48a98606447242ec78522b51bbe3be86ee8ddb1df437641a583ce06920d1c1e7034506860f381a0834f079c0d3475b8ef21d6a3aec7790eb91d663bc875881bb07ac06e40df83d6037a39cc77b0e7103960f580e481c307ac07046738efe19ca33cc77f0cf105160f48144827f07a409f414183d205020a1c1e902851cee3bd873a8e7f1dec39f47378ef61cda39ec77b0e7919d63bf8674909b2174426482b90ba20aa403c85d100d21ce45c88a8909f22e4439480f9172203a001c84f000520ee427883a8ff7213c3fd47e5909e1f923ecc84f0fb11efe42787be8f6f213c3db47e3915a1f8a3dac8ad0f69222e46f888a9107237c441483191be20c2413c8df104d228e47b88a2913723dc44d484591ee2112453c90f114d22064878880914b246c45248bb91aa23923fbc8d50fed1f5e46a87d68f7b23a43de48b59202232a3d7c9010f5d22ce47f88c88c07231430145e191761782458c8b50bc122be45985e090b322c42f04857915e17821cfc859073d1e7642b839e80071e7400141c783ca071a0e4c1e50391072e0f281ca81c707ac07142ab83ee0aaa107c1f5041d08360fa820c839b07940e648098f0220225eec78522b9206e0f9881a8f9b07cc3e6408583e202120b9c34302e5070e0f581c2851f162c1474b298efe2ca25edc015240503de0f980f681e307cc07840ef83e603ba07ac1f301e903ce0f980f2835b07bc0d641b183de06c2217c3c3085d07860f681e083bb07b40ee46858f0e1a12263c3c5098d13161e284c489870f1426143db87820f6a1ecc3c107b113261e284c889970f14265442b878610aa219c3c30865054e0f88152829b07c40a6414f83e2053a216c3c3085910c61e184308e071e1438147758f021dd2380c7850e011bfe3c286fe8dfb1e1437e46fb8f0a1bea0edc1ed03b5077e0f681de8ee71e043b947718f021dc23b7c7810edd1d363c1874c880707cc201412783e2049a5ecc59d2311216e1cf85e122de216a428c851073d2f5e1cf885d10b52f560e780c4979711f41ee4b9580aa039c049490d81f2073c8d748d380b62432244c60321da234a241c25d209509fe24485e7090509e613c83a504fd196e317865a91af235c416c91b10592d960fb912696c70f0c21981830195240e317875112052d8609886d5026505de3c1878102ed2d7e0098c7096af1e0c3c085770d1a1ca25a8c4ef07a52ac63c18781188e318462f8c410e162ac47174a35972a028451a4791809e1e4259dc6e50d812b5e2b9843294971e0c3c085710e5123ae46a88ea920b23544824a3f8cd628fa1dec3bd0bd20ea40ef80f903c128a62bb91208c1f1e1430748f591ea3982307ca4b0c1e2f5c3058bd293df2fcc3058be691eb391c2738e3c855b07dc1564869920221a41e748db87520edc1708a3b15ae28a44f7408d91ea236c3c1808d11ea1c2c66b4b118cb22c04435479580a61e5241bc83721d1210e3c387811085241e3c18781120e236c67c870919ed2c0647488d295f31d4438d49078f061e044838cf49207) (ReplayFast.packedGroup 6 0x48c0a741a180da0682726c5c51c99394e06480c70b8e04bc1bf805b03b939361c086d70ee1391e2a0831302a538a615280f682ef089430c8177041d37f629b853f026937ce2a0814e9bbf144c1ee4ddb8a821c0a6c2c5710d2210c400584c89a7b19ec31286a70c7d346633d8d17070a199268bc67b0cd10a7604b8091053a03d2682c44d1a0319ec320402f805e3612673c02f1a0131d60178d3c8abf00bc2af4c6f805e31d23e7c02f0f9d18b6017862c8bff00bc8c243bf805e17fa199c02f077d0cc619883a10665316635c8d04989f10d4626c451085d28ee51d8bc6987b2a4c0818b1a9673056459c4c3b80921e6261ac21f04092fde2dc837323152f563f0811494a32b940878a5097572d245db815719d52dc607e857503112b7e56f8b7502ba2dc25cac0e7007d2d5e0e187a510052ac600b885291f3237447c4a1b83ea286a525c05b17a928fe28982e0947733fc0ab8b5c94531f0c056490780262e5232dc23904ed12260298422876f122432d408d811a0eda47ad113221e439a46dc05d0195233e0fa8815224921a627588c28f0f017c2b984308f0b2e845c6811114cd1e0e3848baa8f030054203470d88aa21a48d8470785922fda35ec3490bf701b48a945f7802a08c4021432f802a0cba1ddc1c90f5217821dbc7510d790ec6109820287531e94406432f8462080a0ffc3c500671a3c303402f806600ba0bbc79f119d04b610f8dfc80671e1c3c191d6805f0cbc3c287830f0217ec2fb81ff005e442c1fe817700660edc9098e4d1cc21b9468b87071a3100ce019812d1ccd00ce01981fe82ef00bc885921302ee44c41dd4177805e0ec41d4817706560edc2fb85fb22160ff43c1878111b61c34673870719c9236e228802f02ee3a241e788672206207c8d643bb876e0eec3178e528777399c0bbc3b1075205dc5ab8328876f00bc88587870f060eec1db83b1075218f421a911103ee45422f4c6e50d7904b63488a4a805f00bc46d83c30bf617dc2f483bb075223d4303827b04ee017423991e707b20f742038231002a086c00886d5025a146247ac02f11b60f0c1dd83a90c0e09ec02e847307ba12ec21948db8f0e1e0423886648be321bc1e741ff91b6396438283c3005e17c42f483bb076e0ea48fd88430d161a1c47a913104f609dc02e84330afa47bc0ff81f9038a23de171821a91eb00bc1dd83a911ea11c4239827a91eb1e0c3c3863d084a1c141d883a910860cac343868b0bee17a428a88f5120d236e1e18e59031a399a421c3c30c0d207e21a83c89017241438d47d1809e1e62094c12903b900be01788430cd70f04303460fa38a2162040c05b030e020406143bd8a9e12e2046c8eb222501f62128578805f00bc348807d225100ce2688e46805f23dc3c187870c7a376c224807d18b218fc42183c122021e041d883a90656183c0fc8a2903f6023435983bd07ba1b54289821d156200bc72c866b00661a6461e466b8f0e1e0c3268c6f0d3a30ea1dec3b107520cac3c28783084a109c00891b5077a062c40f866b189230d46278c4d16160be434d852d0e12202a046c3c10d2602341ed83d9097e4472046c5fb0bee023411891e7080d02361d883a906560f041db82e111b6109421383d500221f4407d8eb71476023246dc3b107520cac4648a3e8c1f0ec41d4832b11ee1e0c3c3863d1bb601f442191010bf617dc1db91e90432183c3498ddf11b5183e10c8e9d07b60f6430786d50a2610947148eaf1ce237cc162808c9d3b17ec2fb83b70762377e2038015057a08126cfc2c515b1236e1ed850911b523de3c187870c7a376c224807d18b2210c47b8a291bbe17ec2fb8d9f0462479c10e840707b61b5488b85090d25377e4218ddb0f061e1c31e844911ee28a431f83c10bf617dc1db83a90d1a377c10e82e303f608c48f3840707b60f64096911c9bbf367c62c4a2980ba11cc06391eb07b123de62c8ddb0f06210c3c082191bbe28a4890872f1b3e11cc47b4ddf8432377c6ed4c31809230c26efcc590f0e1e0c31f863d10860f046cf805d08e6031c06584331d3a44d48e74d9f87760edc1d883a91b3e453a6edc7830f0e18f42fd85f123ae113a03ec7870f0618fc31e85fb0be201f412a844e80fb1a1c345868918b21e0c3c3863d108611246ed8ea11d4e1d4403e4ddb8f061e1c31e84490d0e1a2462c884300fa134c6ef87511bb544762138010a23319243015117876e0ea41714e3d916a186243cd0f7041d21a6434887898e71edc4384c6d84620862017c02f0f0e1e143c08c6d0c9a31ca62cd1011ca5315602c8449085d210e8858e3d0bee17ec1fe91011ca6484c3c38781108600bc62a864d18b14446301886324260f22885c7870f0a17ec2fb86250c4e090c1ff510987c6359a66dccdb079d38f68848451242638f46b3c3cf1ace219a42fc3e310bd44263c38783086a18f2880c7870f02199a87ac6630ee943c6183870096bf0a5c0798b5f01e943be0f588b1115e1e943f580e3072e0512876c38303bd439601d830f02a540f6348857501fa132230ac6e50c293ec606580c51d670a5c07b4c4b84ae312a758c015040d3ab627383d29d5708cc6e9821b040a0c041be82e29d530f7c1ed4e9789d633d23dfc7bf10fd3a4609c81310a76054a73dd1c522f539e63de91069ceb0b1c1074e378596083a717c4dd098d)) (q (ReplayFast.packedGroup 6 0x267c03d82711ba641ec1f48219043e191c04d8401132a02c443083c904c6185c466913d00ba015483b84371e2d098e0fa8497050e19d446b8262876311dc21740b183ee41d44cf807b04e2374c83d83e90432087c87988b5079e185c2288c4080f7267c05891311266005c03d8231065e31b410d820504de27b203dc933016207dc83a807b133e005c101822d03ee3b84119907b07d224bc10f8f5f0c020ec41e78867220622cc30b866f12ea41dc38684350c8125d600b8059103e024a1d8c1f71ebe11441d8492f83ee3d7c07a84a723e60ec622a8c5520ed01ee0fb8ee11ebe267c898824d125e0ec4044807b01ea41ec25884a707d2270c22a842f20ed24be0fb8ee103ee267c128824d12ea454413791ef2002087415f837f05b224bc8408451237245da8fac7ad004d46e60fb91b892eb005c4cf822f23f20812499c99f016207dc7af907522623c5c078881b126647d44ba821b18c6100412991fd0cf60c1c31351fd83ee267c058915123f709bc10c51f9933e47de180821aa3eb07dc83a8f5f1e2e267c058913101e2206c4998233080125d64cf913103ee080c10089750436318c7d9826f06020ccc8f6c2bb2183136483f481b98c603ba078c01504620cbc6368c63040a09bc4ef802e816307dc7af9075133e41f422d80b1218247b48f9881b065e03c28f9c4b1094e270a8f6c99f226207dc1ef83e320f608cc85e84030c5143064cf913103ee0ec483d83e3133e005c06681f71ebe41f422d83cf10ce1eb412a832f04063b844a0c21f004d0ec600b8233217a080c201824d0c5212c407a40b183ee267c0588ee1065e09544a040b1928207dc83a90c107ca095c0fb8f5f20fa116c0008601079e219c43587ad22922c0405886590cde095400b899f0762267c10d912b036a005c0fb821f005204ec31f91ed237240028f6c131001603e404791a38b46463a860c1f71ebe41d483e845b133e430483d83e9079e219c45991a3200247b410f822d045e185c33791b522a247be16b821ca3db08644cf51a383ee41ec1f483cf10ce1eb44cf81f723460862860cdd3133d25060fb8f5f20ea41f422d899f00023c5c49983df079e21ac8a490c11dc2033c4a080ad0946121c12b85e51ba61012860c99f0462005401e8205065e0c2c8608218a2ef13bc8bb50c1a262267c118802f06fa086a85ec231002a374c102832f1ef3086c1be89ed860200ba499c99f03ee24cc770801504620102499c99f03ee0064067893d07d241ec11991351c8e24ca4efc01513be278e182821a93bf00f43e685f69333101c1ed498f93be263c22c845b2179263e8628455218125fe25380f692eb07f410c495987ca359a49bc94712b2263a499c0cf125224f40108932925f24dc4bf8975125d24de4cc8937014e25024ccc09f12ea26624efcf791ee2114c7b949a384660c1c10d499f83ee07d482446559346278c4cf865513bd278e327864d1331268e4f189ed0ca2268a8f5c38521e947a61c08770a3cf0f641ee87cf8b761f3a8f1c437079125d605180a112e921de000860110ed477e2d081b2934b10d403a496781ee17bc25881b3134a253c0808966a3bb081c18482028f831ee43e051af802a08fc102519b87de0f223fdc7fb10fd45561f29074a25746bc8cd81f722aa3d7c0fa904904a6467483d91c71dc2114431f8643080612ac8ed907507d2115483b8c551e2e100489551db87b20f7429b8406a3b3033c013515583ee07d4824919b08a20eb48de907d04a6467410d821f237646bc8e7907708a641d48aa83dca3af12c420351cf80ba10bc31f84410d0945560fb825320f6473c0fa9049238e3b8422883ad22aa17d429b868507b2191483a91c9886a45fa8aac4dd03ee41ec12981f52092471c22883ad2392233443783d120ea0f648ea91550c8947562578684a393094c8e451cf90c222d48e4c6170cde18fa8e3c015046246da8dfc45320ed46f6138821ca37707dc0fa9049046641ec11883ef1dc146e609e8fb2a36f080c1a98204a337466c8dac2530c7e46be0fb8749235b41fc26c8fb2a347087c8bc8fb2a33707dc0fa9049233a466c10e519d8466086a8cdc1f704a607d4824832f1dc20eb483d911f07de466c4e1867d080e100429b83dca337447c34284af138546661a58206a32b1b6c37085390e05462e2e48772a3131edc4325185800202b401387ad0f8145fe1f283c8a1eb172487a517d87d245e609e8028a1cb14fc8724d798ae235e28bbc3d322df1eec08c47cf8a6e1f3a8b4ce7121e1459e2cc844e92b3006c4ac515d869e05e48c7515b86fe04bc2e381e0a2b30dfc2e5827f090a0784251812f07b5454e2e585cd0cd944f643787b5079e009c22880cd018d0a6e14d834d066544d6119862aa26307dc7194dff83e607c48984db99bfe06546dc5131802a08c401e512b819e24f2894c4e9225d449e1958186a24318fc32083570b3e1d3288fc4a50cc20a64342511d87c6185c1e7886f1199445e2558684a22318043c6510b8b8e076a880c11b07a61eee3f2887080ef01dc01387af0f753ade2b884309d5f0de42e0818303b93a9e319855508451ae687590f307a21ae4107487983ea0b1443c4ea180aa039c00989071d3b02441ac918e9d13361c738c6c90c0d399e29c87009cc303ec285868f098d2176188885c9cb3040429481408247) (q (ReplayFast.packedGroup 6 0xd4c1ab86428d37005c12a82068ce3154c25c465980b6073c48680f90b3b061c2ce81b28cab0fec1ec464f8c4e0c3435182bc8c8b0c0410246018522127c33b451f87820f0c32e84a508fd146e17f85350286487c07144978a3e179428d42f98b6e16d44c1838713d10ad604f836f039909461e083c309461202126c303052a084c12242298b9a0782093c50307b901ee129824f066501de1268251066500060fb82b5002e3c5c1148001086e0be483b400183ee005c78b81271ebe005477080cf1f66267c03d80770432095c00083c910c21ebc3e18025015a04f42289001234a097e2699078845307dc15a80151dc201dc114825e85f30ad40028127133e01ec03b821904360df411484350c8210bc127847104f50ad64cf8077043238b44934127933e01ec03b8219045207dc134812708a211cc83b8927002e005478b8ee1086e21dc12fc3df07de193a093c99f00f60f7403b821904d2086c1be8229124e001400b8015024e476c07b8627018a268c367812f05c5049e0fb80151dc2267c03d83dd00ee086c0938fb3000a0f6429b822909620fcc062893720f604bc800813d129218344ad86cf21e103be43188cc80ef07dc0779077133e46ec1188ee1045e08b410f800104be0ad4123825504a63c5c8a8843700ee09b443b80cd043a11441bf80c8856b07dc0779077133e01ec8dd8233046208a415a8f17086e21dc22883d923b612a432042b584be07dc0779077133e01ec8dd82310466015415a8435089621dc22891da856b005c10382af00f6267c8dd81f704623b8410f82290c8a024c04b8357019a064c2d180271f66463c3d98bad0fae314c800425f83ee03bc83b899f2376097c83e8231045a08a47af845910ee10d421b8f17002e0954103864506ae0ad48f980f4856b005c04a9193234503be0fb899f00f646ec1188ee10466087c11480ef0c8210d422084490792476c78b886108e61ebc8ec8f5e81df07dc12f907d133e08bc116822900f6091c12a825303f245441af80ef08e609b432a40ef83ee3c5c4cf91bb04be41f41188ee1046641ec116821f045238d471880011ebe03bc0678947004e24e433887b10f6a1ef446680730c32041c1a082f90d3620f415a443980ba11cc217425f845210e412f86688873267c137865884bf267c03d83c10c0e46ec0fb82311dc208cc83d822d043e08a471a8e3100021804228847108fa11ac83b8f5f01ea097c78b80cf128e46140138257050e1ec43da821d0cce452443d88cd0da60e0405591b108461864840892f06de16b424b84390dd21b9c19a885a84bf08a412a8641086a21da114c99f00f608a4116823304be0bae8ea8dd50d09097e0fb899f045208c477091bb0cde087c119907b0c2e233443187b50052009c12f80cd10fa19f403d83c1133e181c8dd8231046600040fb8601079210d48ed845108e241dc21b84231e2e095404a82072326190c1aa902b0d4a168c2a8874d0d2241e212fc07b03ee005c78b8fb3019e04f47af900109a611f48d290788453267c03d8219053208a433083d907ba12bc29b825f0f02249a12fc67b045307dc7d9822904a647b4100422983ee267c03d82190532235c4938fb3002e3c5c304913104be3b8410d837d03ea454417589a3046e0c04182862b200208041ef813d12ce25244a5892912b618dc31c80d712ba254c1148593118a471440e4927933e086410d837d03ee46dc499820491af0a6488f91d507b1097e00a90bd0163475434284b3008101ee4cf80b100f6097c1368c6c905f1d04395425f8162267c00a8231238e25d410d40b1933e01ec89888d70466374c1368269016218a431389a30a7a0ccc1ff84a904a608041ab86448163267c03d88d71ba6095c0fb8ee1105e097c058907d20ea1804337892720ee114c58883ce924f267c6e9826904da08cc10d805d133e08cc89881f7085e18e41008301066647b47d948d783ee3b84417825f016241f403d907511ae10044e1845320ee017462a842f08821a147148299018d235e0fb8ee1105e097c058907d00f641d446b89270cab0f0c32a48d783ee3b84417825f016241f403d9075133e44c413682690cb2235c1998253040210041ab89c3239e46fa46bc99f00f609b432c826903ee41ec770882f04be02c483e907511ae249e83b84530802270a46bc05d18aa10bc20084411392262c07b860d127a273400d8313129d19664cf892f042644aa32ac05d0caa032c1c385cd04c5097e22881f7016241f4770899f20ea180412f866f094a20bc1e7886b1602196412b8dd318c21a12417c1f722a9097e0fb8ee120ea097c1ef83e92376193e314907a84bf114403d81f720ea44c41e78867236a1eb46b3843504be235c0028007002e3c5c7d9843709b2134c83b907f20f210c423a84690d1615742638539077d097e4cf91e503ee02c483e8ee100f6026c4cf81f520f610044e489cd0ce218344c58029125e0bfc1af826d132a193c12f89d1105e0e041c38845135a25e408682cc91af07dc83a8451079e219c45980b120fa267c03d91310dc627b483d84010c32184c493821f04060814127830d066609b44ca82170c9e235c4e849ed8466374c4d1820304da0a4c199497583ee24bc1018205049e24ce1809150925f267c0fb822d045e454246bc5c90702098e3b991570ee902c60fb8ee120ea) (ReplayFast.packedGroup 6 0x7c455686370c7633ec675806d0b2a066c40181a7110604046444883876a0ebc15e419b83e628e424f82910bd617f43d2888311ba070c21f8675013611642048647090a33c20cbd1b907260e541a2819b0682065c1a48c1b19fe18dc67d918503e628e424f81f1155a14bc9105185983632240f98a3903e2461455652098e7e12643074a498522127c52451fd83de07cc5058b3323720a241488b070c6e2d626eec6351751246e24f891b1651220624c806d10b2220421f4dc983da07bc8dc89c90e7235c40ac897719fa08542d5877903e6283c2c58b5d0d2a078c3538b850a5e040c17b8dc89ae346e439c8b5d13921a540f981ed03c607bc4b28a0715ce33f42d682150ef235c43538b130b0a14bc17b81051b9337742aa85531b92136c8dd889f113235d43f8885901b205126b8c1ed03de2b9c1b985ad03e6281c5ae85f9076a07c459c8ba90b121cdc485891322ca23743ad875d0d66191c380860916522cd430f861d23fa2bea39cc9c90d2a46e42fc83b503e607b40f781f102ba058c5028963149a33f410a87150b560d9c6b88af7067a1ce4485891322ca23743ad875d0d66191c380860916522bcc30f861d23fa2b726b8c1ed03e207bc52686a715c62f0e0828ddc96b307b40f78b5902ae2f0a520c1ed03de46e42f583a70ee208542fc83b50e0229bc0f981f10cf6187c30e8045240635c400d80211481480e0f681ef15fe055c5b551ff8e5a47fa900c01b05f603940cd8bd6a3ff17e41da870103e628e40f88aad0cf6187c30e8be123fb011400d8d719ae235bc3a88d6899fb17ac1d3872d0ee12f168dc8bc519f904ae146801b05f61e74095822a947746e40f681ef147532d60ab8b18978b07b40f78bc4963f46e40f681ef196a2e340ac8b1ea1eb1cc4397868d21e947e633d860723e61c7431e51f788a244128f9c67b0ccd47b623b8432a39f07cc0f691cea3cb0a4433a51cf801a03124dac291093e26d269bc5351a6d46fe3a886c2a377016422484309833007460c4bc98486080a3c1c6f10c4d1c3e3c1870f0e162f223c1c783174546e60f681ef0316381289ec7f123e244f28dac1ed07aa11c45cd860b1d1546ae1a191a383f22c4a8c2c01b03f22f820e0c1c1093e0a4442d839f033206741739217038606dc0a041c1852207025adc2910a6a0bfc1a49185038307040df81bb073e0b9c90b8b5aa30b0d242cb849f052214d417f885b0bc206f40dc91f1038606540435177937e07b45d181ef06e60dac10a915519693ad690b82e70a6645426c3c5f90bd60ed41d386cb18a7314c37f483f83da26140f7836106ce2e5c41ed15504291d5e17d828d00360e7c41e82e7107d1cee0f681ef02ae26148aa821503e6285c24f833b0bf20ed40f187770e02361c6c18bc70e5e182434a8eb50e76244c48a88dd116e1d5c30051558bf217ac1d386cd18a6361a8a8c01d093a44f60a2883f832a039215bc83f056d20f600d828d107a0512897c019080944ae0fc8b18a24f489c1674e35915e38b645184f49c5307b40f7816302ba1c3c57b4df783e607b45078291174937560f681ef174e056459b4b3983da07bc59c4d8983e607b4507849f09262e9432e8b9e96bb07b40f781f114a605645334b5b838606540a0431983e6078c0f781f116662d745ad8a0b14b62d6418c831d0ef60bfc148849f17ae238c33a4bc596b6055c5e24d8382ae165c5e34a6f83da07bc0f88a6f02ae296a697c10d05e234bc0e64d7783da07bc38a870b14752ea60f681ef0e122ce659c8ba89acf28f443883ce8e8716643a1499993da26626aec5bb0a2d34a63fa816898c30f8c6944c53831a1dc25ddc12f0b8e077259ec5250b5e1782588c0f31b1203d251fc04f000528f60fa800293db0f6c25183dc93a31a3439948918ce2154c44849cd8862128421949c98d121d0439849c3894a1a124d6c4592209267e0038005235525762e6877091930f0c46449338d221322497c3c9081a0f3a494c50707b921de00990fc80d301a449781f303de011c12a8017011d0246003809080d3267c4ae842508a224cc023854510ee254c23b8069125244bc0f981ed07720e9c0f884dd09d2139c6bb8d8f018604dc16e827692530f0c0258929038a3812494c99f12ba11444998545225e13a46f34069879617e42fe801507fe24a4034487783e607bc43b499f933e254c02389471c75267e0f981ef12ba10940238876932b0ed40f683a703e204c451f813293171d843324877802e0242034c06910ed257662a895c92f30ebc1d3832a92eb07b40f88a6b02222eea4b3c0c91b39257602381f303da03144a9c9531af9256e27384e91bed254e0248d9c929f07b40f880f905ba04c24a5c4e9058a2d924a4c1f303da0312034c1f303de01a451e80651679251e0f981ed08e6031249ec3df007d24ce49e8d9d1266391402385731c0a012c6be81f303de07b400b8091084a031249ec933009e38142b98e44927339040288d9c926724cc02381ed074e07bc1d78e45126f03f45b8912688c307b40f880fb08c124ce72080531c0924be6be804d1c8124a61f28d58924f068c0e4920b0ff924361da83af07720e9c2698d8290ef005c6be483d8fd61ffa40ec5b906e6072a3d9c3490e751ec61b1839e8f031e5c156406983e607bc033806914111ba61f783e31ab91b9e18491f68d47))))) (q (q (q (ReplayFast.packedGroup 6 0x163c0f78175166628ec19e877b049607b4578836503e2296c0f98a0b12de46e40f1831d0e1608540cd8b4f014216dc6978d37164e45545e2419b8e0a17ac1d381ed03de46e451d817516661c2c10a87710ee6191c4b7819b0632115e3628606863b07bc0ba8b33067a1dec12581ed15e20d940f88a5b12de46e40f1873d122a245c5eb82f105fe2c9c5e29155042a16e429788b6849707bc0ba8b3303da2bc41b281f114b607cc505896f237217e40f185df0bb2126424f849317562d645a786390c6a28ec584819b0e7a245c5eb82fb05e20bfc57f8b27178a187c8b4419ba37217ac0f681ef074e1c143858197842a19743b94175a37244c40f981ed02ea29bc0ab8a170336092c0cb838d063a0d8c41f8bc50a6a115c51d8d830dd6244448989170fd61e9422e8145227a050c0ca84930f22037222ed1b902ea055c0f681f3142e29bc0cd824b032e0e3418e84571b0628ec37589151d6a2ec448988dd06c62dfc1b08b970032006c5b5824d0c1218845948b5888af46e40ba8a6f02ae066c1258197107e2f1429a81ed03de0d9c10a836316fe0d845cb81f3142e0cec2f581e30bfa11745ac849f0bae2b7c31d8bb700da165436788e105ce221445b80e1087e115c04d8409177a198c24246cf83e607b450b849f07720e9c33c91e50c1a191c5b58699842609da2ebc49f00d60924414916d05ce236407286790032006c304824d16d511760f681f3142e07bc31a8637176e02540368d7c849707cc0f691b902ea055c50b81ef0efe1dec5ac8bc70c6a18dc5db809500da350a0cdc1f303da46e40ba8157142e17ac0f783a705120a141488adf16fe2d6431b819b0cbe07063b98775033b1a34398419b83e607b48dc817502ae285c1488b5903de0a2456f863714761cbc3878e64832f46e40ba8a6f0a5e07b48dc817502ae261453781ef032e0bc417f82f7172e2f145c59155042a066451d8d830e5e35dc3758915121645940cd85b1177e1b3c520873b16b1066e0f981ed237205d40ab8a1703c622dc24f875b16b21acc52041998bf20ebc2f987770d4e27443a6419783e607b48dc817502ae285c19d8a6f0bf2078c0f785fd0f3a2f5c8bd839f104e237448b92171d6a2ec40cb87570336067442d8d830b2a06645d581450c6a00645ac84070c1229220ced1b902ea055c0f68b6b176207cc50b833b0bfa0ee42e7819d0cea2d643108685038228ec39e870f0cba197c43a8bbc838307cc0f691b902ea055c50b833b03de18dc56f806b0495067604d81ed237205d40ab89850bd607bc2fe83a70c8e11745de848707aa2efc2d882150ee61dd43468c710e61066e0f18175067645ec0cb8bd7122e1e7446e87a503e607b48dc8157142e17ac0f783a7033a03842e7806b00da2b7c5d5863b0c7228ec5ac873d23ca1c1438786470ee5065e0f981ed237205d40ab8a17067607bc24c849f17562d6431c8adf00d620920bad1b9076a07cc0f681e303de17f41dc83a703e226fc5d18aad1472065c0ba85d70d322f143be85350336272467e821506e616e40e08cfb11d21824342864716b633c488f8c490e5a0a1404f879d1a5e20c458f826704120b825adc1e3237207b45d181f3147207c45568699178a1df429a85d7032e07bc0cd89bf139233f410a8373038233ec2dc8175092602840ce8289183618dc51d8597116e245439f419d8f3a216c3d2819d01c1066e0f88aad0d322f1429a877d0bae065c0f98a3903da2e8c4df91b903c607bc1d785f3033633ec5ad81c119fe0dcc3a6888398e208520cdc1ed174626fc8dc85eb03de0e9c0cd837306de0854624865f04c5066e0f88aad0d322f1429a877d0bae05d40cb81f31472078c0f785fd077223a4304868503362f5c4418917183601ac6c580950c6a28ec5f0c5970e7d066e0f88aad0d322f1429a877d02ea065c0f98a3903da2e8c8dc81e303de0a241428c1b1892066c31c865f147633ac10a85970e7e12642dc860e91d31df447486ef19fe23f431b8bd70512306a34cc5d702ea065c0f98a3903e22ab48dc85f9076a078c8bb86991a8a1c0c3048a4919f622b430e8be1008a006c6b54699a37245dc2eb819703e628e40f88aad03da2e8c4df81e303de272467e82150ef21a6467d852f03811a660f681ef237226fc4e48cfd23fe08522ebc175032e07cc51c81f1155a07b45d189bf2372078c0f7839b05e20bfc17b8b1f178a32248aa82150b72175c3538a3b0b2e14bc081873f0a4e2454035806d116e306c5d5849f0c7233ea2ebc1f1155a0bfc5e282f1163e26fc2fc8e8882eb07c455689bf0bf21a540ba82f105fe2c7c7448bc482eb07c4556810303e628e434c8c1b0512065c0f88aad2372078c67185dd0bae14d40ba8bc5100a45dc1cf4ce38b22338a906c6910c0d338e0f98a3903e22ab434c8c1b1042338c03582890d2a065c0f68ba3237217e40f181751c562004402801b0fd62f840a0885d03722f143be839e8d331a540f98a390bf20ed40cd8a3b11060a341488be119f622b45e2869903f23222900c6610909220e0f98a39033628ec4418cfb0c7233ac036918584aa35f2441c5970ef6065c0f98a3903e22ab40f68ba3137e46e42fc83b503c607bc5ad849f178a1c0c8bb86091652238447188dd05ce2f5c90082f117c22c7c42e915519c6085429985b91161066e0cb81f31472) (ReplayFast.packedGroup 6 0x7bc573858b12ee0ebc2f988d9238a06663758b3918e21d320bac0d5237217e41da81f303da078c0f781f102ea05642c5815d141e299c4bb8ba7037e08ac42e8703115a2e6c3048199174a37dc299877f1652238475a88b705e216ac41e8b1e845706fc06a91b902ea05640f6815d174e25dc2c581ef0bfa0ee434a89c919fa372410a8b390b562ea41a4873f12164594115838f1bee1d7430f86470d0908ae34a8175237203540ae815903da2e9c6e48b390692162c39f891311ba242c8b281ef139225dc67e8215175216ac0df81f3141e17e41da822b071a1d6c35987010c12187c0cc8679174908ae34a8175237203540ae815903da2e9c6e48b390692162c39f8915037e07b44bb81f114ce07cc50785f9076a3ad45cd8623033506fe06a91b902ea05640f6815d174e07c453381f3141e162c5b3801b04561a546e48b3906921cfc0df8910845746e406a817502ba07c40f6815914ce07cc507801b051a2e9c4bb85f9076a07bc37f8703033208ac072806b00da2b7c5ce863b0c0e2ce436286c90d8e1a343878785026e37ea115c1ed03e6283c0f88a6700361f2c0dfc7eb1045066624f849d174a18745cd417581aa46e42fc83b503e607bc0df8d7103321c0c0ba824b16ba281c115827d093e127459a861d165509f60f981ef140e2bec00d828d04fa038a115c1f303de281c57d801b051a0bec0f68ae7076a17e43818609013606dc0508b2f05ce08ac59a42e78bd607cc2fe81f10c3a19ec02284871aa6144c1ed427d83e607bc5038afb00360a340f68ae70b5a0ed42fc87030c12078c0f882e723e2238433c8b350c3a01145958d410a6616142f0424b876a17e406a8d710e0618248dc81f303da07bc0f88163140a293456e82fb051a006c1258af30c3a19ec0228ae91ad21e840f781f303da281424e81f1149a14cc2f585fd05ce213c07183f101360f2c22d848715d9092e0f681f103de46e406a8163149a07cc502801b051a0bec115cb2911c647341154175a37203540df83b50bf235c4381860903da07bc0ba885d04fa058c4b1824a84fb07cc0f681e303de2d745038ae7166a2cac2d6877f093e2ca429988e10b0a22da125c3b50bf203546b887030c1246e40f981ed03c607bc0f88163140a29345798ae90efe127c594853311ba092c2c288b0849703548dc81ed03de16ac2d382151b0e2bba0dfc1ed03de37540b18af4833303542fc83b51ae21bfa0bac0d50bf20ed40f78175166e35c4456417581aa46e42fc83b503da07bc0b18af50e7222b206ad1b90bf20ed40f981ef02ea25bc5998a0b03320a341488aff16b203545e288ad0c3e066e396870081ab05d40cc91b903de2ccc0f98a0b05222d6406a828d15fe0a14587839703da2bc40f88a5b074e14d40cd8143021604344548b26833705d40cc91fd147607bc0f98a0b05122c1c8dc8b3305222d6431c8b490b2612641ca839d03da2bc40f187e90fd64714457873d0b6e066c5a741bb836e06fc907814281ab07bc0f98a0b051a2bfc1428b0f05122c1c0f88a5b076a17f41dc8019003a035c06a8b410c420914342825504e235ca0ccc1ed03de05d457881f114b607cc5058b3323720c640dd809b036e027c0508b0f169e175c18e839306720cdc5838b1903322f1429a824b0286006c0fc8afe849707bc0ba83190376026c0f68af103e6282c04f8b0f01422d3c2eb8b33063a0cdc58c8199178a46e419c8b070c6e2d6410a845d037e092c1b287e70fda459446e827d0cf21834901431d83da07bc8dc8175063206ec04d8af103e6282c04f8b0f01422d3c2eb82150ef206dc599836503e2296c0f1851b0bbe2f1418e87ff0fd614bc0a145df8a6a0bfc42a45d787720e9c331827a8a3711740f7817503da2bc40f98a0b0376027c58791b9037e026c18c8b3302be0d940f88a5b12de44c40f1801b003a2bfc5a087990a362f143be82ff10a21ffc8b287a30bae220c13ec1ef07720e9c3ad875d0d6e191c593821304f911760f7817503da2bc48dc83191666057c4b79131075e17cc22e41bb863207bc0ba8b33237207b4578815f12de44c41d785f303761176382874d19fa0854389879a837707bc0ba8b3303e2296c0f98a0b0376006c57f845d06720cdc8958b0688bb07c40f7817514b60c640f98a0b0376006c57f801d1682146c5e282ff0efa2ccc8dc81ed15e244c40af879906ca25bc0f1839f10a21ffc40791650f46175c63881ef02ea2ccc0f68af106ca07c452d91b9076a078c1d3821513a216e40e68d2f021611722ebc1f103de05d452d8aff1682146c5e282ff0a6a233459981ed15e20d944b791b922620ebc2f9874d0d2a33f437782150b721d7488c86168a3707c40f7817514b617e442e89c90d4e2f0c58c41bb8632092c0f78175166607b4578836503e6282c2fc83b503c6038c17381bb0a362f1437f831d0eee272458c8d47066e0e7a28dc1ef03e605d4505824b03da2bc40f88a5b076a0e9c28d810b021a11761718b26837707bc0f981751416092c07187c722ca0b9c59981ed15e20d940f88a5b23721acc22e8bc50a36043408781bb164e2d4c3ad86d70429117618c81ef02ea2ccc0f68af106ca25bc0f1831d08ba0e7c19b8b1908ae066222ec1ef02ea25bc8dc81ed0ef2220c6a3431d83e207bc0ba8a5b12de0bc417b8b27163245540cc43199476)) (q (ReplayFast.packedGroup 6 0x44c42fc85eb0a2a0f5457686530f35036e0f781f303da281424c849f15d618d457940a380d60d9c06a85ab0e2a05d48dc815d03da07c40f78163149a0bfc29a81f3140a1df41da81e3074e007424e88570bc245943f8875b02861acc35b810b05c62b92035c1750efa03548dc81f303da078c0f78b5d0a6a0bfc05186951392036c0ac858b141e25dc67e82150b5601ac00e849d05ce067445b83950512245439f8adf0c6e2ce2035c0d503da07bc8dc80a31392036c0ac897719fa08542d581f3141e162c0ba8b5d0a6a1df40f1806b110215542a891c31d4901ae06a91b901b605640f681ef014627244bb8cfd042a16ac0f98a0f0b1605d45ae82ff0a6a1df45ce819700d606760f681f3141e078c5d28df7093e06fa0ccc8990fd1065e0f68b9b03e6283c29a877d0bf217f400c801b16ce098c20340dba37203545ae913103e607b40f78a0715ce05840cb801d01b6161c3c540db81aa46e40f681ef15ce44c40f98a0716ba065c0b08799003a006c05189c912ca33f410a83730b5a1a540ba82ff0a6a1df40f180db033223ec47e88b717ae126424f8b2d166a18e431a8b088333233417f85350efa44c40f186ef0c2e44644da40db83de07cc50391b901aa2d740cb801d1656006c57d81ed15ce028c4e4896519fa08541b985ad02ea14d43be81e305220a2414280db166a2c145858857116e188431b9227122a2ce446281bc832f07b40f791b9014627244b28cfd042a035457385ad03e6281c34a817516ba0bfc29a877d03c6065c0dc8b3503320e541448b050c7218dc5969209167106660f781e316ba07cc50381ed15ce16b40dc8b3506e6067424c81991bba2cb20dcc291093e06720cbd1b90146272406a85471cc9028e0ba91b901aa2d7417f85350efa07cc0f181ef014616b40ac8a07032e2cd4148849f03762c140dc819d0b12161c59c863b165906e60f780d52372028c0ac81bb160a07cc5038197166a16b40ba8b5d0a6a1df42fc81e30bfa006400e8b2b03722ce431d8b2d0b0e472c48d41b981aa46e4051815903de2d740f98a0700362bec0dd8b05032e2cd424f82910b5a05d417f85350efa078c2c485e1037246ac5eb41bb81aa16140f981ef01aa46e40518159140e065c59a849f052216b40b0817516ba0bfc29a877d2262078c18e89b51236215c2f088b715f6182491391f103720e7c19f81bb037a2c2c325879a837706ec07141bd81aa46e40b0817516ba0bfc89883b507720064122824d0f32082458f8839021a0aac16641b982ea46e406a8b5d0a6a07cc0f780a302b2281c0cb8b35093e1df42d681e30bc247c448d860905fe0c7457d8291037a0dbc1b580e316162c7c00c824c832f07cc0f780d52372028c0ac8a070b5a05d45ae82ff0a6a1df42f581ed03c60e9c1a2819715f606e42f088b723e2245418c8b0505120a34596863504fa2ce458487050e12216c10a836f0ee6197c5854319868a07bc31b8b39118a468a146c1f303de281c2fc85fd051201bc0728019003a2cac310840684fb0d140f786390c6a2c2439e8b38837303548dc80a302b207bc0cb8afb03e6281c0ba8b5d05fe1df40f68499092612745968b2f165618e43108b0504fa0a2410a8373063206620cbd1b901aa05641a281f303de281c2d6817516ba0bfc29a877d0bd607b40f183a7063a12642498b2d165e18d459c81b90e0a1c240cb41b982b207bc0f98a0703c62d742d68345063a12645968635167218e4584801b051a066439e81b912221fac0a1434583de16242c38b390c6a2cb218ec01b051a06760dd85e123e2038a0ccc1f303de281c0f185d909322cb431c863516122ce45eb89170e79028e0ba91b901aa2d7417f81f303da07bc5078ae701462d9c00d8199063a126424f8b9d174a01ae31c8adf068a01ac2ed419983da028c5b381f3141e05d406a91b90bd60e9c0cc8499093e36245ce8ba50eea1dcc31a819c83332d740f681f3141e006c14681ef15ce162c4bb82ff0a6a1df40f183af0be644f448b85e10a9a0662125c60d1651028e0f6897703e6283c8dc81ef0bfa0ee40518df705120a1456f8b790c722e7424c831d0496197c34240a381aa07b40f78ae70b1607cc507817523722d7417f85350efa078c05182150b560b9c5cd826306320c7424c849f09262e745d28b9f0c7218d488f8adf16722de41a2873d06e239ea18ed1b901aa07b40f78215063216ac573858b02ea2d7429a877d0bf217ac1da81e3075e17cc1d381f1116e24543758b390e9a274439986910206021c08582e30a321e1218cc3af0be61c143a68ba884c707b40f98a0f03c61824310826285cf007424e81bfa27a1782051c0d503da07bc573858b12ee07cc507817523722d7417f85350efa078c0df80a30c12092c131c91b1749092e2f583a70cf6098a051c1ed12ee07bc57381f3141e17e40f185fd0772092c5d2868504fa191c6c4865f173e215c2f08b79227247c43f8913d0146118c8a88019079610145cd424b8bd6078c1d389b50c8e098a0dfc1ed12ee46e406a8b5d02ea17ac1d385d30a9616a42d38b9f174206fc13e8ba5049607b40f78ae703e6283c17f85350bf217f432391b523ca23844718eb5227a44bc5cd427d8bfa0ee432e8684837f07b42d38ba10ba625dc2f583a70c1206fc33c8ba50cf6092e3ba822b8da2181a0dfc1ed0a9a) (ReplayFast.packedGroup 6 0x299e21a8a66961f10d462683ce94df15c421a8a6e8c331b8c30c482189ce2082585c21d06060862410ce11106a208441c4b099a6220d23f4c8a70fd12c1e073808e960b08c46224aff89a23fa257dc0f91f452bde10f8e7495e70b5410e481b90e2225c40d4af189d244b45034aeb99b645fa574c4d11f7d2b964478b6522c22b8e0af811a95c30b249034add85ba086a537c43314cf1144884490990762422532c3e5079d0c6618c80409493178c2f7847e93bf277c01e4a4187ca3bda51dc4d31f6928e627483d2942f13442698fd4941f13442698fbe94170e0c0ee4a0789d20f42410d0f31041277e0a5814f0a7e01024e8c5e30bda145a4dfc08f012616848c749b5866646042fc8516935b11341df496f80a63d4a4b1c50907b52576219842f0b7616642be4097811e32b404b4947800e0fec02149338f423d8a48dc1ef03e6023a42ac3e310a923161aa8353118a0eb41aa835301ea023a489c42f0b7a15f2487cbd9012d23f69028b3a91ef21c41e848f585b223a6137821c91c70e941d9823511ed23661c286da918b025c256808e888f0dd419944438886111a093c46f024d22b611c821a91531b9435c415982b222a4571815d171522a60b18cb482b32c4c6448159170922661fc83da91273d8c3188f6891131d84394488598fe2e0c0878a88910717040ed488191022e240868a8e9103044c0888a6490eb0e0c0f0446b88d619f4334485d89f20fdc1ed485587ca3b32427ce9d012520fe1fb850107b520f6029800290630b2c1078de9167520ae39d87071f191cee268873a905311c41ee482788e2209621991e7085d208e09d80289043225440dc3d308a23454219480f8ae224ca3cec79d21cd1f2e1fd83da8f6728f446347a18c663dba3cec2bf0db91e1618f855316c9111e22383be8eef15f403547578f9e10ca39dc4d91e651ce621a84308e1f0f7c3c5470789a2134c79b46ef83d62202375c1e91a6d1b5e31889ac8d9f07dc47a46b983ee1c1a046c62f01191ade3bc890e8d331dfc48d45df83d2177a33cc1eb149104ae0f5812a8ceb07ac4da465383ee224a325c05118ad19160f28bf68c47015c63a40d585de0352306c48f167917660fb8a3e8baf08c44ef4593903603c66ff80f08b1714cc41040878efa021a293c3490a4d160e18186448b03012488841a18b2a06822abc2f71cb115360098b948a6b1dec44442498d4e0922037c53500dd152e2cb87b285f316bc17c4123860a048a2a3c0531d4d14c634691468a3f165c375451b862222b222ec37f17750fc602e894687ab172428f4395870e2572114c38704510e3e6ff90bc871b14f442e438b8626376a1b5c3131be50d1635c8618863b151426e84ca86330c3c0a742cd8cf6189a146c2bb04010a2622d825d106d09f62c185e30b01098e27783d0849714c430586ec84930d5c18681c18e9a17b438141bf8b361d320dec29304e906e600b82550405065e143867682eb3dfc7c884531f0d036e14a837d042609d206ac3710a52044435d820b02860b4491387e6814716fc3b9406f85fe1bb2035c5eb03da07bc1d391b901aa01ac0ae8163014608540ba806f0b9e174c2d48aed01b62bdc19e873d122623740e081ef03e607b450286470cba479457940db83da07bc8dc80a3042a0354035816302ba258c63883af0be6036a0bac1ed03de05740b18963075e17cc3828e2901b733f43a6406f83da07bc8dc80a3042a05d406a806b02ba07c40b18a4d0a6a07cc502877d0bd6078c1d3819707160d8c570858500de2bdc39e8915116e127c2498af315da197c87a877280df05d43be91b901aa01ac0ae816303da07c40f78a4d0a6a065c1c5836115ca0d8c5708585037a20ac1c781f3140a078c1dc83a701b622c446e81bf15d601bc56f863715e626d412581b880df01bc12441bf81b607b40f7863515e607bc0f981ed140a0ee41d3824b0cea06e656e86470d31065e0f681ef2372028c10a817501aa01ac0ae81f102c6293429a81f3140a258c3be85eb074e065c47181b915be0ce414481bd0bb216242c38af715d618d457981bb0ce906f648b81ed03c607bc2f0873d01b62bda0dcc1ef03e607b450281e30372178424c849f15d618e457941b983da07bc0de419782ea46e406a806b02ba07b40f881ef02c6293417f81f3140a1df40f181b915be065c0dec5890b0e2bdc31d8aea832f46e40f781ed01aa01ac0b181e302ea1df40ae81f3140a07c452682ff03722b7c05182150a6a258c2f583a7032e2bdc31b8af3136a06ee3238c710ee506e619c828917ad065e0ba91b901aa01ac0ae81ed03e207bc0b18a4d05fe14d40f98a050efa078c19e873d17ae24541488289116e2bcc56f84990c722baa051c17523720354035815d03da07c40f78163149a0bfc29a81f3140a1df40f187150b560d9c0518af70b120cf439e8915122e22dc5eb8499093e0a245758af30c722b7a051c06b06ce03542d5871502ea46e40ae81ed03e207bc0b18a4d05fe07cc502877d0bf2078c2fe80a30b0e2bac31a863b15e62b7c148833914922f5c304860b124a2ba43ae875b0c9a1ad41fe8aed07aa2bba051d1b901aa01ac0ae816301b60d9c2d5871502ea07b40f881ef149a14d40b2877d2262078c0518ae910ae4594452875d0eb61acc35a8aef032e12d42ab819d8c621e6a0cbc1ed03de))) (q (q (ReplayFast.packedGroup 6 0x1e5c3ab8d41001e44648bd818d1a6e2e5c5e38cb71eca43dc41a4797882237540058e45104e424c029845d2082429416380ff03ee003c3ab9111031a2e5c3cb8cb68eaf0b1c88d8cfd23011176208904f08ba042c8208eab01fe117420881f7000e0cbc3ab909f1dce44b48a39119177622fc10f87af19b51d5e003832f01fe117420881f71762427c773912d07de451c8888bbb117e087c3d7917888bb1174208904e88bb10446fb845d167a03fc208800f0eae4464303868921791d5e07f8411208207dc46390a51a82391426c85d921463d948a38757214e240c849445d967a2ec40aa845d08223e1407f8d3122222fcc85e4b3d8822375207fc41122ee042c07f8b3ca3030c7c8519147214d45fe34d81b905530abc10f82a8928f07dc0038947226545ee31890a0a2ef10445cd4ba589d62e928b6c3870ee92e963f1889517491e6e319879aa2d313ac16481f72266194c3f0910f0236058c70e5155859213ac3c24af98c5e2be28a8c7490d613a763178e9c9b1319ec6c45147801e0632898c6310f3537763a08ddd139143de875912487f30fe41eb50f58e821aba7bfc5eb0bf214644cc4ea79ede06347b54e598e42190a65ac2c7224931b687b91248823134c208481580923c22208c411102a003c72c862f18d9205665a881509a632d475384eb0592042c208904103ee3eb47558bb11f7a444c36786b9141e23ac15786e30d5a46fc7bf4ea7a0823f0265ac41109a62f1c0fb8afb196a3cba6f6c4d31f6d104620884d31f6e18cc0078c6d9f862ba60c68ae8928f443c6f6887890d3095c68b44118822205489847cb858a3a9a08cc13d0231104626984111f59048663687cb048604844a3479b8c06225487a441189a64104898841102163aac7dd4411a262001c19790411f6e07dc3cd860310c63f0476983ef10d210441e44eab800e3aaa898c4d3226144f62bd806aa26307dc57d8603112a3edc87acad70aa2014c87a512fa0b218bc829512b8c5e3bc2820d12b2082003c396912d89b2428a682c2551a0920ce41990e6a257134c8205119a14e18bc8504f8580a6013c7c25111a12618cc8535041a082042c07f90f91679442684e862f212d34560fb8d14a1ff07dc88391330ca62efe3fa910f177d40fe318862f207d1596232846f077e11142b28430a1f3003c303868715d143d626e91f707b9410600790410c0e1a1c5cd90bd89b22e5a820c00f0c0e1a1c507501b89a23f6a3bbc4d121710cb61d385f3075e0cb43bb4ff78aa241aa7f4c62f20213f5607e8ff49f4b0b14164906e974b2e9469d4f91809e06dc75291329f1b42d434490b09eff1a247e1484b8ab6212c1914f7989721c543614f378aa60c7c5dec04f036e2ef48994ef78dc61ab275ac7f112493a9e447889721d620ec107812d1c21029669d8d33014a000a752c7e102353a7688988eb237d1d5e0058756865f37fc1974e8980a23d6273dc6871c5139660058fbd1b7e209a0e6c1cd1ca71ea44924e298de21ab26fdc4b501fd1b6637886d898db090c1fd8c6d128d37de003904f1c8a37ca636c36b0c550cbe8e38c6d04620cbc10d820505260df43738332902b00040038814897f12fc3034df39ba608cc1028f79040530d661a820e9bd31b9c0174ba18dba1b645d083dc9aef07dc40ac8151aed37763948d8386f61dd25d8c00b104e11c45d84bbb800e0814101821b04322eec373837d1b05376e16390a49bab40c407c90069b9301447b24d8988fa09c43344d878576081a6c1ce6d005d35de16286cf025a083a6b9c6af0d520c347334b1983ea2c626b8c0530f3535ae07e902e977708145dd821a9aa71cd46a94d698002338c3cd4d53855e1aba481c555063e240a6a3c2c521fd28fe0008a3e9a8b427c07d90089a87413c07d8ff89a83402c07d90a09a6f401407d90929a6307dc3cd4d2f916a185a66cc2c519b13456162878099ff0fbc3c54cfd85621b3a67dc4d91fa133c63a28332935b112c4d64ceb8c62231a671c05320ed336e1f79178996b17644634cad88f611b41df450d8a1a322623d83dc98eb15dc8dd4c579eb211f48294c4d8002000a624c50d08f20f725fbc6310c051bbe2bb8430876f18bc1db45958b2a1bba5ecc819041d2f1e0058bb6978b013c3c54bc3979611f413891bd188a394c01c83d8977f05b408982ac977b1fdc0b6489989fe22625ddc2bf055e1b3a5dbc3f10ead2ec62fe8dff23b511760058bcb04e246f423e845d01952eae162912497530c7c8484ba582c212e25d0c38123152e7e21291e6973b0b248df4757887211cc1ec875707b92e2e000879a8f2b1e545c5441789d2180c4378895147212e420b879a97373e5c07d8fb895f72bec7cb4b97a01a03ec85140ff82aa03fa5cacb0905592e2e2748ad6970b20b41334b7f96fe03f407d8ff696ff410407c901a96f3079c0f4810896d7044c0b64b6787c6281a0adc15b05552d4e0aa80fd16a52cf659e8fa296cb226c26d4b5da1f2281a5adc7610e552d6626884d91f71010e09d804296a73e7407c8fa4969f172c0ee404387be010a5a0c0fd20452cf607e8fb896731d843994b378096000a419c7d310652cd601e87cd00852bfe2698afe9667281c57888670a8a440c40f8430922f1fc448b4b2f80961e62596c7c301552ca641c82aa964f16fc2be4b1f8aee10ca58cc04f0f35) (ReplayFast.packedGroup 6 0x2bc42a88fb68007057c0fb800302c51c660278f6682c7058c36bc4d31f75000e1f18b6715e2219c43885452206000c6bf80470e7114361e090fc85530164413419d840e0aa4101415f8f0a067428680530e32057c5f991690f39057e38c815f0a1a1e6c0b181f71e6e1b5c27582c9128e3e447b747198a1a468c3bb46d783ee44c485a450d967a143484e91551e6d14368d186d71ec6057c0aa8331096a09f41e0810b082e14346ea81dd213a3fbc0fb8553063e1c645d181130f011b5e69d8fd882bf2bcc02986d7172a2bcc36b8ae3063e057c3ce8bf321751b5e571831f062a154402983c103ee2c2482c868d09a2415462b86d720a61d844174c578d1a388c0fb8f590a1a44c48298c5717961d841ec898b09fe1ccc39584af0b360efa584c05302c6455c5844b5b8bca15ea579cb3d15e50d361a68328967b0f04268818d21312bce826909d063e2cf43688f1a833b06746a38ae3062a0c7c847909109d60b242688ad7211a223c3a086891a7d06760fb819d009e34ec6a3855115c6134418a9091211a1b5c346874116b6422a572c7410e5106760fb8ae51a8e014c5718315063e424471d8f6115e606748454af39baa1a34138876118c62bcc678872a9a8f1e148424bbf83ee351a571c55100a607dc5719107177e44ca3c2cff10f0a38a4269804f22d23f02714c417176e0f0c71491691ed91e167f88a170786423c27582c90f0a06348484ff1941e3f6e1e1872c972b45a482b4b09858a07dc68a8cd910f21e3418f82af043e43ac857820517ce00547784ae5a096058c8448b0900962b92584ccd910f20abc10f8225040a00547714ae58da23c623cac04f1eb11b46162917e82c7058c3688b0902cb134c7e041638da207dc3ca8ded02c61b441e1838f22ae134439681648e33154c32941659dda0f9485c855315e1058e36890bd09d20b140b18ae502ca05845ca4163858a13a40fb91330ca6058c68a46d18da213ac38c83c1082e3f6c5db916915c63fbe023804b0022005c78d4fdb83ee13ac1648f910782105c8b48e29808e012c00880171e011b4638c83c10da23f6c714818d1e6d38a67ed86d10e322e945db8e291ed93f6e368879c9e6f42ec3cd909a9c5334ec2698ff09a7707dc79b479d89a613447f747198e321e742758ae321092e961e1818c8f3b07dc38c84eb05923e4420b916900963c647b0801723551c66368908e82bf13ac0fb8ba522d220e470e815f02ca458444784b882bf34ec0af91688da338a438c868d0da21bc402981f70f3938a638c91a3142d1c6636887190eef0f043bb879b83ee1e6a3cece29055e1e643ce8ae28e331b442a88053081213447ed8dbb21220c7c38c479d89ba20e43ce4fdba1b60c7c87f4cd983ee3362368c6d11fb6468e1e09156a317090c00a8204a03700246f94fdb8da242146dbc3c322ad1b463688db721393f662698fde9b6f0f0c3bbc72d0eed230e89d84328da3230c36889090d0e19ac18f85531b761c62368c3c30e5a285c2388db70cd60f641ee86d50da2086c31086649b6f13446db82c520a936de2388db70f092cf60258d149213134c80d48c3918624242698fd892130f0c268872d2161230e2698fc309a2134c2a9831f0c5e230c7ed87198d0e38a46a982af0e6a0aac48487189187134446184dd2346460459e831f0aa6462c7b551ab878648428d1c3c30e5a285a8c5c04f21fd230e317855303ee230a8c0c47307b92ede02e8bb6a2ef1d0432151718cf61892587c86f161d243e003800b121d105e269841695d304ec09b4417882e003c57451478f3e37e287cc4330e4a199220dc3a50651105627484150832106c894441583ee43ec20a86529a7f1cac4738d3e82c71f840b1811a961313a4164916915ca05940b08b091c392b962748ae50971212642483229f9f134c7e7441789a6105c7e150f78d820f7c371862a986b0abc1538c34a19b19ec12186289beb0b146fa4fdd840a081c11780769bab0b64136821c95f7013478c4a3983ca07a408a441789a6105a38dc32f1dc5105e7d98dd50e362bec27490f914722bec00090cd082d02963f2879f014928e67e082c921ee13a40008c610d72180c3718fbb10de19ec8a3441789d2002c20b860310de225451c84b908a215142198fd91fba0b2474e51478c4a0f7c50350f78e22223c44b88e710761b0c38982aca19b18bc7de471189d612e438b8711240e0ab238dc71b207f134c7e14ae380a6154432948df8fc22b8a38dc90309a6237c38d8553000e0cbc2688fbf207e139c25c888f21e6314476948df91be42f62698faca08b471439f48df8e36154c18f88df141e134c81f50418d363c9281fc00f1f4b1cb47e04f8585623ef2755d17122851c6e38d8a3a9aa71a1c37886a8920b443c48282ab1aa61c626fbc2430371375638d8fb49b77424431990849a834244317908a8e3712d438d4d3789d63a72418c4eb10612e965d28798978f40fc3199044978718c431990cc97770134785490fa376112412a890f0d352ec62e2876e967b1a1c3788ba08913154444b887f1b7612224a3c47d179609c45e183d90a6e11ac203490389a63eca3cbc63120151d5e31990108e37134c07f8fb288bb19ec314441192121c6a07fc45d2082104407f82091f4a251c8bf8f1d009a01248498bc71ec903fe22e9041082242941638dd501fe)) (q (ReplayFast.packedGroup 6 0x12141e085f91b46181c74186911c113a0e2f581ed03de0ebc2f983a7065601ac2bc857f16e212ec89d81869c1314641ee4da388c226546b8c5eb075e17cc1d380f9187535961da83af07720e9c12e914e99ff06dc4bac1ed12ea2e4a048c1f303de002c0484cf588a611646d14ceb8af63822630c0090c0d25e62f585f30afe25e261dc3292279078e2fc85eb03da07c41e0800f078a04c409982dd0a29000600081e29863000461d4b3780022cda5fbc0011d392cbe0008b2e8f6700043d94bed800235c25f5c00119fd2fa60008cea97cb00047c84bd380022fda5e2c0011789217e000885e8fa300043e84b5d80022d7241ec00110792ef60008c608c9700043254b7b800244121dbc001076d0236000808c8f2700043c94b6980023a5a04cc00101312bf60008cf48f1b00043c6478980021e2253ac001220d289e0009132918f00044634a198002444a45ec0011179230600088c08c07000430148bf800222fa3c8c0010f21254e00090fa82df00040b7494f80022ef2444c3e50f151c3e34688888dd70004618436f83da07bc1d785fd0be60e9c12a844f06de1094213806b0f8a105c37580fd1c891bae03583af074e0ca21b7c70f04aa091c21a81f303da0dbc00580c51b3a00046be8c311ab10dbe1d782550be617f422785eb03da07bc1d3836f0dd6001421988430d161a24195895286df253c002825503f618e42f985fd089e0dbc0f981ed018a0f0c2f583b9074e181c10d821904f6199487c86d30ee10dbe0f981ed129e0014062825503f61c3c2f985fd089e0f0c31c85f9076a181c1b786290c4e0ffc37f86c707b90dbe1d381bd0e1e095431c863b0be617f422785f9076a101c38183d90dd20dba4a7c5f30bfa095422786eb87860ebc1d38011114e10a44a7436f876a0ee412286eb06dd27be21a878a8f8b062419446eb874e06f433c8d991b4e08946a6467983e607b43e2436f83e607b40f781f117d229d45b48afd17da2fac50c8bd30efe0a4417f85970692127c1b786eb0cf216b42db89ef084a2f923c5c0010f15254e0c3857c8e1f09542f985fd089e37fc4a984350e1d254e0f981ed07720e9c02389531292030c23b82768e1f0004387801503e607c401f4a1181fe39b24bcc97900d51e6600087988dd31ba46b283e51d051f165bd87c5144e029c50847c583e607b43e24f378bd607cc0f685fd01860314138847e9d4f151418a806a8e4f17ac0f681ef0be615ec2bc8727030d38262fc85eb03da0ebc2fe83a700d6188c1944b71875e0e9c07e84c1129f0ca403541858e4e17e42f581ed03de0ebc1d381f10cd60ca40c28b71129e382273cce79043a0e0c1994e998f760f42130cbef04c139e610d8295043938a615080f69c0307e43574dd780ae01642bf4dcb86fe04d40ed4d4789423376227859f0c7d229e1e18cdc8b0f102c2c38859114e156a231c3cd08c534fe02c80109a6f12dc2ac4bd992f600424bbc97700212e8e10c82de896712cc5d14a05940a372c26c8e98940b13442698dd680e701cc419ce430f7f134c6de41e398762f6203fc4210f7e01d2039c2bf106601cc6f28bdb002a0814710821f14721f8440b820e80e720cc00083c503ce07ac07d80150022081c023824700fe214c6bd8e7900e501fe00a83c501f6004441991af040e08140f481e703d607940f1807f140a00d4526407f86b201fc0d641e383c60dfc03d48339c620afc1578dbd03d2079c41981089a170d540d944478602111a679c26f23dd22165f38225234e336a440c881110933c61358235042d339e6739071204e15548314ce799ce154c2a7902499cf3fdc8144c6d8b3210942bf4c6798ce38047d74c6789b2134c8364c57861604c25a7c0c3169e031a423c84712492f1e0d9818e97470a940794b958d16132259ed0e7106a43cc1314b1f86fa0a6419946fb8a7a1bea23cc47918cd2c260fc862895e7013421b8420909712bc31e46f98df2150409a813306fe0b823f2c31f20b11f2e1f1892e8e2317040c741f583ea012463644cf84ba41f2266c1b7015107de2398776814b102405281f709d207d43cc8b5d19b2345443c86530c060f9426982f50e2e13320fbc4e9058a011c40d87e50f3e20ec51c811b055a0d9426984d1058a439c1568337041e37d400a8ed31b820882052c0a51476134423881f503ee133c27587cb09721514219842b008e10d438783d8899f0f0c26982119f4a3efa052ca3b176e1344162800303ea10241e180a50e22449412e8819102e43ac1088bbf0fc6225488788bf0092439c31782af066e133c2758af32081133e267884a95e70f0c3968db721711c467b5872d1d4e34dc7b640a5858a07d47b490b10e5a181c8598f8d014a225c38888c695c7022c8ef41f7800a209c238843300d207da425c11b09720d942d6884a92df0f9457846b78b621ada417c0171fb9159602f85648d3307ac34c46758efe19d233cc77f0cf119163bc86448103001c04047e99bfe339a3cdc409178d1e161e1920c8baf0ecc2eb45278ef6149a3c0c05112dd1bbe02f86ee8eef017c58f47398026342a173c1eb05cd088e02f902283ef10cc2178545086a07da110c2230442457a0fbc1f70ca61e2c26e83df07ad13360fb91330fc20b140af865319e6046c26784cd0b5a156c3f4814482c70124797415f82be000c0b183e309a6) (q (ReplayFast.packedGroup 6 0x22fa33cc5730aee0b7a25cc2551235101620284b88ca705ac3fa8a748a331e6466744618a32118407d83c503da07c409984bb0c0d146623080fb0a3119465f188348a330ebc1d3806b23661322242c4171c89078e0f18db7187511866df84d31c8910166268896865b1e6441c42df83c607b40f783af074e3824195805f030d078e2f5832c830b313447b40ad9a920f946c0403d807a02b423081e31e6e06143e241e3890a11842f585fd09020b7c056803d03c625e420280ad00663822202c5eb03da07bc2f9800d001e0f142bc818883c717e46ff85fd080a1acc1da81f303da07bc1d783b9074e1c148ab8761078a078c37489b5138a24fc4b4897b13a6271c2c884930a461912242c4610bd617f424082df015a06143e2870d0cf6262a16fc3b9074e17ac2fe846108fe121413d803d1bfe374c16f85fd07721a142fc84050dd227144cb89cb0cf219446d442df85be02b2242c0ad03e607b406291cf00b6455c4bc4461815a0f0416fc607030b1a3c3468e08815b02b40c2897900b61c320c2c94b007a02b46ff83b5074e30ec02d8f37030a0b8c10d82331efd0a2627484ef1d3d02b601e80ad0e1a0a240f1920d030b00f438681ed03de35c461d8187030a0622144c0ad0e1a0b7c5f9894b0512391216fce3b1bce24e416f8e6b1b4239dc22a84ef12a50b7e49c803d1cba0b2427784850f1902b601e83b5074e02b416f82e304390b7e056803d1ba637fc6ce8d591c960b7c71d84611c1239145f982899cae13546df40ad801607b40f88289015a04c2144c2891bcd02b605688351c66001415f80db1bc502b628c83b9074e09ec144800b0bf20ed40f681f10f86239c0568e7d1bde3a3c23081310266382415f80db09ba2fcc74686ff16760b3474540ad8a32095c7198289001624e401e8dff048e07b40f88e3b1b3a379c6ac8461026633ac72284dd1afa033c37580ad0816194a28cc2891bce002c0f681f10266137412b8939007a37fc6ce8e4108aa298c4359149015a35640679184890b37fc87988e70d821b8c2428d4d07a20f7c1f491351b4d12166ff8a6307a235841ef83e9226a3a2a16fc5f90bd617f41e583e90902101433c4289876a0e9c08582e31c66397449c803d1bfe0b2414484dd1b7e2bf46ac4289807a37fc49c82891c760b246ff85f9076a0ee41d381f1043a0f7410d827b0cc608cc38082df1b7e04f46ac42df95422a7435a8aa48513042c2fc85eb03e607b42fe83cb0902147414482df08aa3a3c16484ef14690b7e2fc810b0bd60f2c28e81f303e225d467f8a131ade386402b8d8f019e27f40868a32851335346d682c909de2bf46c8403d851200f4711428985be003400583b503da0e9c0f8813105c22d84303403d9bce0a2424282df000a17e41da81f30bfa0ee40f8803d040a09141fe803e807b00140f981f1055e07e401e8519008e336228cc5f90bfa10140f88e691ab639bc6e283e9044a2982144c289090a17ac2fe83a70a3206f42408d168a330b7c006805b0a3225e20bbc6e502ed20de59d883191d62862144c2df090a20c400588370512388a41bc04710620ee41d382770bd617f423f81ed03e239047288e3b1bce11546b28a8116fa043c4a9428983da07c40988133057e137472882891c7520c60f981ed0bd617f423f83b9074e09dc4b347c5801a181a16fc1f303da20c416f80c31292114412b8485076a0ebc1dc83a703e21c344a58d71026204cc15f84dd229e20dc71d42df85be388a386c979126e382216fc4851c7607b40f783af074e0b7c38687c500d51c362f585f30e1a25e42bd894b878a4832386c1ed03de061c6f38937062a1514722894b1c650b7e24283b9076a0e9c1d7883103e607b4061870d018a003c3038b71136a001c228825705be3824298818d057a081410f820d103221bc1e9895b1c8922761e78c4d10e120c624285eb0bfa12041d381bd0e1a390471d8d9d132a09540f981ed1afa20c421b889c932b265422a81ed03de027c57682551afa01b44188bb2932b115412a81f3145607bc5868d7d00da316c418c6390cd11c3624285eb076a07cc0f783af0bfa0ee41d381f108fe09dc4a482551c8239448a78e3b1b3a35f43188cf504ba2c3451580cf00da35643868015127912162428dde8a33483461d4485890a39441d38da3013606f41e085f90bd607cc1d785fd03e2146449b80050c0e1a3c34887710656199c8f9806b0cde12ec1ed83df080e00f410f809b1272392c393c6170f32233228cc3c11c12455c7048bf3074e368c04d81bd078217f42f98727000a002c6758519089e47e228cc5eb0bf2265428c83db013624e40f985fd03e2101c01e821f18ce20c46f888791cd920c66d88e771bd639bc4188e729b63026c49c887909a636c2393c3c10e4e284620b8a109c1317ac1d785f3074e0cac2bc806a9b4738242428da31b3a07cc0f6847d0189368e0f981ed07720e9c13b8da900b6030a61dc5eb075e17cc1d38c3a890b377c2428da31c13016c6ce472783da07bc0c487270c0d24de0f681ef075e0e9c49b4ddf874e0f042f583af0be60ca4035857f241a15ea6d1c3b9074e191c13b81f303da030c6ce44858bd617f4323809b090a368c6ef83b5075e17cc1d382df1c121dcc1958e830dc201ac283857899d7002c2f585f300ae33aa704d1a31b4717ac2fe86470136) (ReplayFast.packedGroup 6 0x2fec8f58c1281a31df404d8c0106ca055c0f28335013e12745fd885922820694068885b05fa036c5e74b25892a21648a081a500c601b40798a1c963f041c0818a76961b16442c6858516912bb60c3818b00be15e2573c4b70b4e38d2570c50f07b92b7e1bc81e0954317340ee499f933e071254ec4a904712a062a083130dfd298e35d875a88c716bc2314a61879a044427b48258d9614e42e28c52893f127c412481185ee20422c4c5890e7d28d61a5837703e5288e2a7879294430df40014a1f8cf61992508c6c11bb127162538e28935b1424262499595c23872405c80b1431262e2c481e9020a1a7445e49798a7a128c11c4975839e04c24b3c3e31de5252618f8ef0927b3fec7ff84e71ff9246e081811e921b1b041e748ff917e43cc3d9840f079d024e250809291e3372c0ef48cf96b2283c8514811820a05122a5c8110a9522f62d384b70a462d94457486b8b5212342c3482f8a522162413c0f50173209c05b80b916d9209e5b980b517f91ec614387b08feb040c29085f5104e00644178c2d0fea1dfc07a80f700c624042d985af16ea02dc614482f803214842fa81e90b4e20bc47f85e100c6201c07b828f1832287a417c0190bea1dfc60e8c2302ba008400e8bd1144636d425b8e2900ae373c07e818e904f14840f488270b4e20bc2f0877f073630740ae811e905f201c3f8828f028a0bdc60048278a4217940f48c1b1816308461682f70efe047c0a2815502ae1fb43f88adf0f4a18340ef8c29013602dc51088258522038a3facc21003a28823ebc5bd07b91f3e0e781328f5706241a7832a8cf30b1487491370235196e31788ce8b47168c1ae918e8c5b1a3459c45fd8782004c0f1824302423a141fdc3fb008117e62a78b7a8be7128c257898a8007000c6f445eb80062c7a223c003088d15960018e788abf000c80d451d800620ba25ec003135912e60018df288c3000c2b2444380062e7a212c00310490fc60018cac877f000c22142a980060aa21dac003104d01de001807680f7000c03d43af80061f3a14dc003053500be001802e874f000c2af436f800631ba199c0030c590a26001919e8473000c1df41f380060cca0f8c05d23d907be177811100361eac0a041eda20622f20b3c01311e102460e78a4500d704cc182815280d31e6441c8e1c808b35e42b8800b086500f64e283d88007011423085eb012200f44ca85f90006145c0aa8967076a07bc1d381f1082e21ac25e8dcd00d20b8c1448e9f05922c940818a9c80d3024401e8417132a37341e1872d09b23a6a022c0910cf200f2001c091007a017c00181ed03de01140c4842507b20f7c048800303da07bc01e805f031201a44f74045812200f44ca8a10807b011401e809100060ebc1d3832907b2109403540c9827a289c056c7d7021100f601e8e3a808b0dbc0018435138900f6702836f03e607c41f88c4d10ca02b4064816709720f7c0228239007e07cc0f8896706de3134438886509720f7c022821f0f1a43ac0028e5d16a211444a48e371b3236e401e44b9903e000a0f1c0151791059e04883c302cd03261b78e05015a02441f883c3097203240b3c6070d1e078a064c5fd0bf20ffc4b3878d21d6313443883b503e607b437f8167226a0f946aa8d6f1a660b2c2778b5104ae2f9422880c91a9912e64b38c4d10e202441e181f303da1cb40b383e51a9e35bc0ca8b51007a11446a6805d018902b60488003089210d425c80ad0f1512e604880030892313443283c308c217e42f584b9000e35d426c8d8b121a1cb4345851d098d12e6001843503e607c449e83c887e3000c21a8c4d10ca35fc72543b987c61e2a1b7ce05008e12e40258d7c812328d472b85f30bfa000c22783b900ae02440f681ef030e0ebc1d3836f06550ee64bc8e5706df17f42f9800306de113c48d818c82cf27bc001409183e607bc0038974807b259c51387f702cd000e0488967075e0e9c01e86ef14c20ee402483f10cb60ca4035854505be06544b38dc50006373232dc78501210fc6048803d0dde38121dcc091007a1bbc702803d077201746ce43b994c2012c048803d03e607b41dc83a703e23adc21784510fea36941f883b11d02313443883cf07be0f941f18d631d2a011432d80c28feb00f43fa896714c613a471d4a63807a10c42a28a6100961012530cd7d007a016425c4167836e059c75382de807b024401e91771cae28d626c8dbe85cf14cc1734a338aaa253a515c62f17150ec602e83b0942713ac20244bd9d022654705448587ca359a16fc1b71a5229d2048c091090a0b7a048c3af074e0cac03585eb03da07bc2f98091097a061c33c8dd71afa01ac03485451cca390421b86330f251fd61f88d9c897b0ebc1d3832b1c6625e403580690a8a259c0f981ed1cca381418f894f1b3a01741f88e3b018a1e642288a7510721fd41568b6b12a502460488d7d075e0e9c1958e3300d612f407e8967076a07b40f783af07720e9c0f88e651b86381418f819514a62b9c0878b30932b03f44ca49c587be1e2a48dc00d0012246a4dac99700e919e60f681ef00be19e40c449978f7a29d24cac1ed03de265225cc017097126562b9805f031125d601e917292cf11846f3495b809a1e6249cc7ad0f1124de8d4820e91ef1a2c263420d8e1a0832435c4171cd91c363cc88188dd3151420246c1a1e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c1ae8b0306a2300419a83ad0b3e166c6028c0b0a56036a0a2c35b06ae006c0918c0d016a035c0a2859b04721484323860906b60d5c601849b06ba2c0c0f383a10e8a45c433986f50a7223843b88c09116e16c46094145828a11443238609024602d406b801b06b60d5c1a8835d066a0eb41d081c9032e15048b841c986b60d5c00d8c03016a08e42cf80e2832f14846008b03181605746018c0d0936079c53b8b1f0fea0a3c6048803228214e446e8859181e18040cb85ad0d2e287400c8826828b0d6c1ab801b016a264c1d08745143e181c8b886c50ee1048e00d8122810b0494042412386b60d5c601863501c70f1c60240db892a079c0ae871510d616ac5928c070bc2026c40387a916b206945b7806d016e287206cc6f70471035e1ab835b13260e843bc877d1826303c06b80d90dea31c43b840d987561d2430386c50df9035e1d082390e8e034e22b8770816b0d6c1ab801b18060d74581835118020cd41d685e30bca2dac05a8c050a56034c3bc8c130b9a0a242df8c071816062c205842b1c1d034e24a8b6b0b4a079c59285e101361ea45ac8b6f0b8217342e58c0b1826301c38a8586816b0d5c1ad835118020d745818b6b0b4a006c60181e7066a02d450e80d316de035c29580d90bc2126c06d40d986ae0d6c1a88c0106ba2c0c5b585e50bc6300c3bc8c13051216fc2e28c07031630241e683d71c19035e19a83ad100e1ea40d28b5900c6026c07940d396d6079c06c40b586ae0d6c1a88c0106ba2c0c5b5801b1806079c1d58335093a02d40698a770a66035c5b780d98b8217342e585c71816304c6038c090e2a1de41b3860d109a0c8a06bc5e50b4a178c1b280d70142301c14485c3182630243bc810f0775035e0e5880d24161e9442b839d01c5034e1ae835b06ae2c0c1a88c010036300c1d580b5093a16940f380d716de0344069814481af17942d285c10b9a171c0918c0b182630245ff87150ef20d9c2928bf114c5034e24e85e50b4a178c0f380a101a2301c90582890b86304c60487790a4a215a05ac5e500cb006400e815314ed006e1ae835b06ae2c0c1a88c0107560cd43a580b5143a006c11c8b6b01ae068c032801902a62c7a032c33506ae0d6c1a88c0106ba2c0c0f3874b016a287400d823916d6035c0d2806500da301406985a501b2304c2e68b6f06ca072c0a2c2fd1019036619a835706b60d44600835d1606079c3a580b5143a006c11c8b6b01ae0694032806d180a034c2d2877901b217042de83af16de301c604881d0926482c291885681b30cd41ab835b06a230041ae8b0303ce1d2c05a8a1d003608e45b580d703460694032806d180a034c2d28c0b0e2a03642ac8d371812171c3a487450316135482340d986b60d5c45591f101b1034e11c85a501a605145b785c10b9a171c6058c1318120d9c38a8d37115621cc42689230642298c28c4145847216941b280a1180e0ccc14485bd1812304c60587790e2a34dc45588a510e61ea442b8923039213943ad40d798022c0c11c8b6b0b4a1ff48b2920b114a035c0a28b6f06ca02840e48c0706660a242de8c091826302c38a875b09d615620a2c5a50b8217342e58c0b1826301c1b3855a81af1ff4452920b22ca201c6008b0316d616940f38b6118122d645b785c10b9a172c6058c13180e1de41b387150eb6124c2ac84df0bc1006e1ab835b016a28741ae8b0306a2300419a83a10bca148429e85370a7e2cc46078c0914ee0bfc06b809b003638ac0a2806d0fda301417ec7a501b3127c06d40d7810e068c40087eb02820a2c08581e116dd021e0aa82fc80370d5c1ad853f14ee14f460782ff0efa14dc604835d16062cc429085e503ce0d4460083ab066a0eb41d0809b003601b406b80d9180a0d8c0d1828f02aa055c6058b6f03ba042c04385af0b62301c609871f18d90d8e400880522821fac1cf885905160d8c2d78b6f17f60304603401b8a7e29dc00d8bcf003214f460782ff0a6e30245988521034e1ff44008803105a1fac3d28141038604446068bff0c42093412291d517f608243238363050a099a05ac35d06b60d5c58181e706a2300419a83ad07422ce453b87cd0bca148429e85371662303c604877d05fe177c00c80f701ea018c0d38801100a201c3f5828b16de02d405b8bfb180e1ec42d78c0d0bc2123431a8c048bbf0bfc3be811f1c5605540ab806305fa2dbc07b80b503ba00e45fd810b179e0d8c14185de8f9b0d5c1ad8b3914ee1d2c1ae8b0306a20cd41d6823916ca1f3407b809b003200e45e782fb163e30045818b6b023e068c29487fd1812482c5b04b6b82ae05745b785c118152d961ab835b167229dc1ae8b03066a018c5b2801900722f3c17d85da96cb2ce41d680f50e9608e404d806306ae0d6c1ae8b0306a20cd458f81a70ffa482c5b08c8907fd2d862d28c010b8e16ec5b7815916b30d940e54b39875614fc59c4b49834a068c0368b1f143a2ce601b8152966314fc58f46119802055c3be81e7066a14b442c85e122821ea40d180d1163d156e38a875d08b2156a17ec15702ba2dbc60585c103bd036e31a8c0c81a330041b2815703ca0eac19a83ad0392072c085809b029e052c1b580850bea148429f8c0f1812300c3be811317fe034450e803501e62f3c03182fd0c2206944008805100e1e8c1cf860d0dda0a0c60386b30d6a) (ReplayFast.packedGroup 6 0x366a376c7bf1c860f14023804b002203f470146bd83d60794055914b07a517e631985f88d33443c6a5469783d207ac5bc80250f5e1f5233bc1351c8e1b7230cc6190db919ce31984550bf1198e00a83c10022011c51346538f1a458408b464d886e26d2312c1e903d600946398a648a27144c41446218436081410c8a210405184613691ee8c1b0f8c486460b9d963b04763815f1d8518061648b3c812b025432191930b45100e20180f5095a19022fdc0551ad917c611e82028bbf0f8c0c245d58bea45aa2e8c5c10ba215f413e805d0182166421745d18b8243b22d6c049019e16a6596878c8b2f012c3294587836a137409c454980ba15222bfc0070753141c26340e181c20ea45ac45638bea17b4227455b85e204440a0455986ee0a6a2abc1e9105d111e1a584468a5b12642fd45298ef6123435e44f38b5e14a40f4848f079a215c45084f2820304041a0855723c2068a28fced9205a13961f4903289bf14f437f449f8abe181a24dc819107237d213ac3a1075a09d2231c04f036e13a4448440b8b9623221a7c19103120d3c8ef43bb8dca38f445f43af886e46c21cbc2c717cd0d8e35182068647158c3928239095e1992190c6410c861d240cf42ff8186271406542fda3de0b5c1c1813082ef0fbc0bb42f383122b7c0c74177858e05da144c63321710a1e22985f117a5092e4378863079e313c1e441c987c607220e5cd7f079207261f78ef48387012c51341bb96a213bc43688eb173906be8f081a6834b0e1c550419f85460c0c0f941978676055c087892682a307840ef814581f2229a09fc7610ccd00de01b8150824b123c23141238ef20cdc38a8dd0823b165c1a481a481cb17d429c83db090d038e1d083ad04f5037e1c2877081b7014c0258f1a81af1f141da40d386ea0a6a068c06d02023ae205cc34917c102d62da8087891e22da042c1e70b2e183c28f406f854618848ea40658c3a2f7200dc35b06ae006c0328a1d096212b405c406580360d5c1ad835d16060d44600899307560cd41d080b500ca17540378c030952128c2578c05180e303403681af0b6a16bc2d482911006304c6048c0b0f4a1c7c41281c31c9a303c04d8bff05e6021c1b0819e80df0e8419a83ab06ba0d5c1ad83511802006c05a8065160616440378087034620043d18085181a034460384a101c5034600d85e706ae0d6c4c983ab074216d42d785a90b6e304c6048c0b16de1c7c412915b0ee2303c5ff86b305e6092a042c35b06ae006c25580e280df0e8419a83ab06ba0d5c1ad83511802006c05a80650baa179c24585ef1606079c4c9809b00de301c2da85af0b52304c6048c0b0e3e20947268773181e2ffc32382f306c2021460684ab0cbe30141d88bfb00da15fc1428155033d0216148860b227d01be25084a5180a30340368b57035d019658180850b2217d4037815314ee01943bf8d51181a00742578c0280cb17d424581e7120217840368807180a068c25480871806026c03290ee80df2c0c2c8848b03ce00640688c0d0efe22c42f087a5100e127c03781a2816b2c0c05a8c0d01a312bc25580b981c6300a05acb1f075617d40a98019029e042c1d08335180202142c8848b03ce1dfc05a806d180a12a42508c03180e02e442b920b114203445b7812518120f3426984f2817316bc2db8c09024a2dba05ac2910efe16442f3848b0bde079c4c980b501ca17843e49141034a05540ab815d010e2dbc6058125023a30248c185af08d2301a042c5910bea264c2e8852b0a5a14bc2918c03181e29dc60484a9094612c42578825180a301c50e8c0d18260d9c32680b91692055c0428b6e81731ff4401916511ba450c30086b30c121c0205ac80723e2069406f806f8136021a00dc35706b60d74581859103920d6c1ab80b91826006c6018123181a126c05a835d16060d444c98335075a0e8403785390a82302453b87f50e3e034a037c35b06ae148405c8c13028a006c6018123181a126c05a80d706ba2c0c0f383a1181e182c06d88b70bc2215c47d88e1100e22940378c09027e1dcc3b886470d6619dc1cb86ec827f0d741ad835716060d4460087050e3e302c0ae8d3680df0d741ad835716060d446008335074214ec53b8b1f051e01bc38f8c0a81b70d6c1ab80b9182602d44c983a103760d6c1ab801b1806048c6068c0f0c1602e46098145016a035c1ae8b0306a2300419a83ad0742036c604853b14ee2c7c037871f181616a40cb406f8ee23fb4359806f11e63f248a0831f0345036e1ad83571806303c305835d1606079c4c983350742169c2d785b31816301c5b7871f072a1dcc3318bfb050e465c5ff86d30c0d02e605a80db047214840a2835b06ae006c6018123181a126c06b835d16060d446008335075a0e8409f8c0f0c161d1405c85b1181214ec53b8b1f1fda1d4c3aa806f11f219ca05cc1e7075a0e8445b86110d32238450e86731172191c3268bfb017209ea09fc52103ce14e42a08c0914ee2c7c2d888af0bc224043f5880700c6068c0aa815716de0774085813f0032007407b8a1c828b0d6c1ab801b1806048c606849b016a035c1ae8b0306a2300419a83ad074218240a287450e961dcc11c8c130c4a14840f385390a82302458f85b1116e1784480869911c2201c0318a1d0ce622e40d180f30c9a055c05c40db816a035c1ad83570036)) (q (ReplayFast.packedGroup 6 0x2f644e981c712a1162e3bc918c86c327544aa897d13b2071e08786df1ca6071a1aec7790b6a1782189c52f10210b3e3608262851f1de41b887fe83830c3435386fc835f15041898700834f0c44758824480e3387c100401b8d42455c35086b30492181c343868f0d8e1b14364838b0c6a18dc0e086850c8e1d3419a83ab06a20d743a587030bca148429e801b00e2069c083810514b1069e0cb81a7054e33841e38ce8834f33241e38cbc832f3f1c2688fca80e328141678107032e0f1c2c881a7184e2aec6628071035e156a0d3c5910b620a3c60a8cb100e20d9c75581a6851f1644394891d123e45043f581a70ebe01c453c4197820e0a3c0cb8ab30e8e32ea147cac5199a33bc17b855b02220d8415391270fcd065e2c881070ef216c41478c17153232cc17b83670b16450c8c68197146224742478b912282331c05b81a700c612ca147c7790b22041c39486b7123a247c49191410fd602d40d1875f157a055453d8aa9223e15f4140828f18b90b3e16783c7169a295c59181050e8d0b3e5a28b2116560b3c52a401b940a0d741a8833500361ec43ad87a319360f1c64947b1992a1e961e38c8c859f0bb4394836d02220a9c48f8845059d1d6e58e8b17162a1de42d8871f0eb51e8e2c885b10e3e450c48e891f22821fac3bf81030ebe069c0388c7a8eff2a343b9c3c715151d7e081855a8eab1de42d887548eb716343aac49523191d3631b82490e9a17b428d82008ea73ad439447478e523ad42ad472986da1d7a392c7eb0ab507061d683b303811a8639286a10df91c9618683110c6e080238fc36706da31da376c74d0d431a8430346df86e61d6a35ec35515c5152e2a5811c8a2f179c2fa85168cc701343c9464d9d7618960268b8a8c471a2487a45a99c8e04d22a6c7490d461ac221cc68915c90efe8958eea874f1b9c0f942a98e621ca41bd834c829b128c25880c4822f38bc686411588d210ba055c0af00fe38e43df8e4303d2079c0f580fb022e46944f68e61098e131472d868b0fae39540558979047220fc29f8e4902661b9452e8a0102e202dc47840ab8f7e390c07d807f1c7202bc4f683a71cc613142a291a508a2079c0f2855d0ac238fc70180530c66108c3fd8168807302bc03f8e3907b601cc05787bf1c8600e407d807f1c7204d401883dd015e01cc3df8e43007203ec09c83c503d607942288011008e02f438f403980fe38e403980af03d207ac0f28de5015638841ed83dd0436087401c803b13ea172c0608874815705346cd8e31015e01fc71c81e903d6079416281150fbe1f848a488171756393c41483dd1c7e114402880aa829b01fc71c80af07ba01fc71c80af1796393c2398e3f0c6205341628e30829b07a40f281150fc2286208bc07f1c720f6c057c07f1c721efc72185091bca13740f481e5015e355c0a681170fc20aa407e8662855301fc71c87bf1c86140c27c8e030096013c0298d7b1b3638fc1df8438829b01fc71c87bf1c8614243928de4815f01fc71c87bf1c8614246f284dd0eaa01fc71c87bf1c8614246f280190a0613e426e81e903ce07ac0f281170fbe1f6c8a487ad004a008c1ef821f0a9a16a40578d9b07e211cc2368e3f009a014c6bd8e0301fa15840d4814d0c4602dc4f940af80fe38e40f581e5009201440578d7b1c7e095c15482191c9e097471045a980fe0f6471c454d80fe310c71c407f8b52380c0f4807f0a9a355c0f583e5004a1ed43df8e430c06189420c84510e8d16a60f4807f0a9a355c0f583e5004a1eb4433804b00a635ec71f864d08a229922a6c07f0f7e390c2a684510b52001c07e86ed1c0635ec0298c551c7d16a62a6845100fe1efc72186bd1c061d1c3df8e43078a013402885a88d7b1efc72183c50096013c2d4cd7b10ee366a2a6c0150a9a01fc02387bf1c860f14008454d8a9a3884039807f0f7e390c0f481eb03ca001c07e80fb0dda380c6f28e311af6013c1628d9b2202039c26e84ef13f2283472d836b034a1b7a2a6c073115a39241f183cf10ce1f4c6de8b79055e2f6a03fc54d00fe16a46cd407f8d7a355c3a983e31c920f7c03f8d7b04861ce23a9c78d21e60f3c2a6c6bd1aae01cc2a68e3f00fe35ec3df8e4308a211542298d9b1c9e46f48868e2104ae1d4c07d8de5177e38c23a9c7bf1c860f1443b464d83d207ac1f280250f5e218402c91c9085d15363268de50a9a1c9626e87548a9b1af46ab80730c9a379403f8d7b0f7e390c0f581e50e4a11444a9878d113a13bc3e183df1cb602ac3478d9b0a9a0dac36e47258f7e390c46480450e4a380a35ec1e903d60f943a9464d80fe35ec3268d5707ca18942288c548c9b1efc721807f1af603ec02c83c523a101fe0f381eb03ca1af46cd864d09ba01fc7018a270f12254c3fb87b908a205a403a8545086a10dc71f805d08591d560f481e50ca501fe3df8e4301fa40f4731807f172a395426c8dbc8c9b1efc721864d1c0603f481e84c500fe398a326ce3103ce07ac3b9864d1c7d01fe3df8e4303ce07ac2a285731c7e10dc319807e8e4b398c3928e308b5307ac0f285a88d7b1d5471f87bf1c861dfc07e8573098a137446484510d791dfe7018e310ee71efc72181e703d61c943c48e630f7226946c2475583ce07ac0f2843708aa01d43e080aa8ea724e40124747919238fa392c1e703ca0c7c0b7471f8b52) (ReplayFast.packedGroup 6 0x2162069c3cd091e117a068c65f23d2087205cc31101a101b60e08311017201b429080d18336146a05cc31100ca1cb41c6406d8ea61a54151863903821a14188801b0d5e188c343868b035e1c0473385ed0bca01b424c80b9053615641bd866d066223542f6849905360dec06980d102aa07ec1bc82490bca004436380190e8e0d2407a8a950d762a2207ac0d10492056407a40d18e4a1b7c35d80d081eb09240bc81c706ce1aec35b8b228173092407a80b90202047c5548ac30d6e05540ae857d1581047e05c82490202041c1a082f7023a33b408f815502ba15f4690411f9a12047c1f783e507b63f4a0bccabf023a3472080c159023a04041e38d0e8203041c1a083c719ca040426d8fe51f8e227c18f88070345040625b84eb1a2204040aa857c82b31d9c08381e70ef61adc29381550afa0f1c21d8ab5117a2ada05cc77f0492040c0bc81590d9202e429a8c8702aa05742be8ca282b3326c6428c99072a14d40ab8b8681731b2405c85351222055444d857d09b605641e384b7072a344a0bcc24902f21b2464c41798ef2040c05c85350a4e24448e28155113615f426d81790f4a10ec2d8855682f3325c25b8c9481eb092439280f523d21b7c3bc85b102f22c5c58d8b15149e2c4c24a833d208a155a0bcc43f023a2d2c1e38b42823b041417b817306860adc48840f58e4a034435d86df0cba0e541eb8179026e15e40c5839301ea296c52f8a4d0922294a07ac111020a3e6c2738f9c81a32c8c1e38b2080db0c44036835f00f501b6188875300361abc34387010bca17b473381af0d16188c03680d123d203d41ac869b036103d600d82a30ea61abc34383111cce01b431187010bca17b434581af01a215f406986390d0a191c12981f306fe03d41228cf30716068207ac7e90c8a0b947f184170df1034606982a30c721a14323866f0d4e15e41d8817908a21974238807b0af2017c069821f07420dfc2ca824915da0474003864501ea0a7438186df01a2450c48e91c5072604140b98a5e8e07079c38146458492006403986450e07041c081874d151d191612486df0e4a16c43229143123e1fac3aa8495162e041452b46a78d4e062c24cc3590b2901b6188875300360a8c35786870e0217942f68e67035e1a2c31186390d0a01b43b8865d072a0dec1d0813702f215e41c584990316165634d81b289330c4438085ed035e463c0d0c1a10726041421fca57078e29521c9cb17078e2c521c5c1930316068408381030efd06867f18fcd1f42057c7d44179885610bc02f857c80db17942f682a30c721a14323821f0cde0e4c2be857902aa10241d8805f085e114488f847102f21dcc08e82490e06079c1c5806d0206165208ecfd7223a3faa036c58d093201b421f8887100e04740d081070d9116560f3858d140616544ff47038e0607ac0f489f28ee70a8c34d80f282f30d640bc8171071207ca1c9c6470d8e00641c9475383820c4437e86070d1e233a1c9c3930b0a163c2c68d2087270e4c3a987a30ee605cc485891122ca1fac3ac914306261c242d88acc8ee71dcc0f487b10ba612548a18c8d18f2323c48f84b7022238b23d8c7790c8a46342d58ca28f471d6c8a1891f0fd61d9c0f483130b1612546484767878e2ae23adc5ab0b6234b23a9c753078e346a3a9c77b0ea62a546558ca71926320c0f4849502222b9a3a9c17312221fac18983c715750e4e1c98c9b158a1d6c69143938726326468e8ac319961d4c18943938726325c560875b8626245c0b943938b561c248a1891d123e47143f5873d02e60e4c64a8a8d18f604440a1475594aa0c4c58a474d951a2a2c3aa8a948e8f055408187471102105c5a9474786821d1a363c24511d201ea2cac7790b6219142ca84950d8e1adc521438b87160d9a363c4950d8d0d263a68ca518fe2a3c1a482f112351d3635b8341020e2b3c3a3c2f7023d1c0e36f87030e4b2d1c1e38b3e8e0716c43229143123a4714381836702e62c5a381c4950932282236fcb4d078e2d12364c3c719211b1e6498a2d0932191235bc69d020e14d2322c5b10b150e2e1a4838b158a2afc54c8a7f13f62a3414286b687170d24081853503461a744008c950e4a31ea1b3cc99158634745a58ccb02220402124c58d0b1e16445a540d18b6216e45368b89176a28545778baf003a03420e3cac51a3e333464d8bb9169a044c08041c185461a14323831100360f0c30283c50b9e18e4357838b0dfa1c0c1c686450bda17942908539038209242bc857b038e0c943954249801e00341b38359231e17fc12481f286cf1acc30286af078a2c343538a0506ce27a44e989f1135627644f589610ef612544c54367801e002400686c706ce450c2c5891d238a1b240b989cf092a275a364c9a7092a26a21b3c35f06ce0dcc14d89768d8f16ac2dc89848d4f0dfc03d46a187820f0c05b84808c8b0c443b6807a8b9f002410341c18c0a465437e401f803e0084495401b803600240e08637040d0d863b187670e020ecc342424986fe06420e0c01b00120d5c18682490d4e07041c587030a7214f431a8637038e080a04fc973126a027c4c441c78a4217942f686b30e0a0f1430283c107860a8c34281f30ec214c41be837506fe19b439985d50af6026c0aa81c706c227a42d9898686c3174c2e786450b62260a0e3c361078e003c004800d138e))) (q (q (ReplayFast.packedGroup 6 0x4714451819b09a213d205ac0b50d3a03bc0bc40f3826e04d407c81de81a70dcc1b6871f17060cc40f0817b0269021e05c853d01a20c4437e801d016e1acc2a085210bca0a8c04382090b62191c88f821304de09c4069836d0246066448f8a93108a0bb4168810b0226078453840d3954632046698cc302020bdc08283cd028213dc45087e681a30a8c0d340b786221bf400e84570d6602e429e85410a42179432382a3016e2b6c68d8caf010e447c69585af079a03443f391391142049453084f70136337c085810f06fa07845e640d1820a0c4c2ad8019049a337a05bc3110dfa007422b80b90a7a150429c85210ef602dc55d8a950b1e1a740b989150156447c1eb8acb0b5e0f342478e87116d02de18886fd003a07a43bd83110dfa115c35980b90a7a14842f285ed0c8e163c05a8c1319260d1c055911f194216bc1e6848f0aae215c8e2913911421cf406984f10e0a102425a84b70af232aa055c3110dfa0a8c043ce71043a069a00ec4570172150429c801d1a6a329c05a8ad0803b1acc05c853d0a8214e429085e50bda191c0558087194a343c00e836d1ce2335200ecc2b03d21de43a78647054603445e0801d016e3194696875b223e161408e8d2481a30bdc19f810503d21de42dc9143123e24943f58bd7062605041408019021a31941268cd4816f0bdc08281e90ef21d3c32382a3003a319488f83831a4a16d424791450b16247c2c887eb16aa05040b8810b03b9007617b8c2b067e07a412b82810cda0e7c90b83130032007452380b70805021e32380b90bda179429085390a8214f405586b301e6047c05c853901e607a435985210bca17b4323858f016a30241a3828101a2174c2dc87b11712021c39e89190eb1021e382870b010e321a068c0b90a7207a43bc86b30c8e450c4928bd705e2034208fc1e90ef2191c2c780b5191a30dc88f8c9d0b6a0476247918c81e70db405a80d19ce231fa05ac69d023902ae3bc8a8f156a2b3c0b9858f121624548b280ab07220dc405a8a83223e2b1a055c6b322861d642dc85ab0e0a1c2c5368acd1556021e75781831cc215f203ec2a30d0a070405c853d0a8214e429085e500da191c00d86950de61abc31181a70c861a2c06880870156047c5478ab5159e05cc2c7890b122a45940d0911f00fa2a0c0798acc83431de43368ac704de09c405a81e503d629b44ff90ed16be078208fc6950156190c29085e50bda191c08f8c2b194a343c19f8105034219b4692821319aa068c2c285911a5a2d542be915d02e233dc09b8bc1054e04347cc41a386da123c2da82f703d21de405a835d231a21043f882b3059205020d0c2f7067e07a43bc8521223e01f46328d2d0eb60dc41408585073e216c90b83ed0625047e0f487790a42163c08e8c09191a0d1c0cd890b122a459405a8c9d223e01f461b8ca301e70dc42d587090eb902ae69a8ca7023a2b42043c01b0622070403682a30d0a02e429c85410a7a1bcc0d385e50c461abc0688643086a0f6c104868b0d2a14842f686470dc619bc055911f042609bc13881f3066a03cc0bc81a10346021c68d8d39195e34ac2bc81050b5e10240d8855a810f07a43bd858f0336047408f8915194216bc04341a39906047466f41a183e60cd42d881990342068c640810119a6335c08282f70af2050420481b18fce44e406941a38ef207a42c7819b023a245405a8c7c8343330c08e8c7883331aec1b682f10222048c42382d082f305e40cc8a971572048c48c819a833316c40cc890b03362a8c56981230af22484204888b01a62b220cdc58f0e7d06662d891652272048c54d8a9f079a123c2bc840908bd05e656a8adb023e2b2c2bc858f0e7e16bc1e6848f0812242c89c845e82471aec39440f383e60cd42c284b701de03cc3bc812315722a8c56486bb079a4352091c10102b232442798c9e8203042c087811103c22e62079ccdf195e2b6c088815881df169c25b8585043e1dec2c48915238a03bc08f8123116e155c73f83cd159502ae3218435041214842f28647043e19b410e807d01e6161425b85a7020202ac3bd8589122a03bc08f8123116e01cc0e48e9282470f841f590d0823f324c08e8aba81df1dec2d387091d46435c87088b707ce186c0778d7e815712dc2c280ab192232bc549877903d2047c2ff8c3d0245047e0cc8c8a8157040425b8585023e02ac171837506fe05e40f4810505ee056426d810f11362f345c08281051d05e60cd8ada815704042d384b70b0a042c0ac8adb15721de4055839902f217fc0cdcaaf03331c548534179896e161452f8107024722f47f083e71fa102ae2c2810b02b22a1c14083710ef202ac2ff8a5f03ce041c3d3839e81572a1c1408371155e02ac0914159820a0bdc26d81990281047e25b858514fa30cc61281e9020a0bdc3bc88bd09b6127444f8a250fe20a2c0a08b7702160dfc05b81e082030cd40f983750202047c19f8337183d047e0808c110672322a080c34706860cf460040f381e604041a3834318150406617833f195103ce0798c6915a634e46178ca906e20a040f482f70ef20982079c5210ef6163c39f890b238a45944168101191e2a4461c8cab181607a41b882810b622164133849d013628bc2ea844901e5040608e8a8515aa0dc42d8875d0e162ab419885ff02aa1adc52d407d8bca17b403e40f5893a) (ReplayFast.packedGroup 6 0x3d62e185c50cd903ce2e185c50cc90366252866c81ab170c11c84ff08fd02c629b84b10471027e26c8196810b16145734073927a01cc83084e920dd01ce27584ef20b901964248850805f0ddc13a8328804317146c1401f86ee00ba00ec18d0c4601941a986890e821aa418683c307820f14039801d0042021400f84dd013e0e941a6409f861a1a240f9844706f610e437087010bda2d6a042c7310e5616fc2bd85ed0bde1664380863d0ec20a7c3424021836212a4425401f80ca01cc00f83790699007e00e86890e82188c354830d00ca01cc00483530e0a09540fc80850c7a0a7c0f9844706be0dec00f8e47035e0dac05880410d66042c32384b30136008404f89d3078e276204fc5b9039a1d6200fc00f0d121d0435481310342007a042c30d04aa0f141e1808508720dec03d40858b3215ec2f3844e804325f41e3897a803f27541e389c6803b188c03283530d121d04354830d01e60a7c0f9835f0c3a187c33d86390dee354c304800d00e60f1400783c10d2a1c140dc81ad003a1cc43958d8d0b7e0f5406c87ef22da032c09c84b306d6007c06a8021129a27044dd89b712ca26e4299877b091a0212010c021127624ac498892d0226040c7cb4021849200843bd839d0bba26444d9897112be040c0f7402183d600848e28737139e26844c889b312e2275c4af8525050a0bbc19d82e70a59008604f8021067a273a06ac2f90b66260204fc021131a04ac4a8402183d6149407a401f8492260c4ea89e713b6250c4e389bd12da07942db81570a5614a200ec06501e618e43a080730c460d4c34486a90c3e06e40d68249061a0a7c0f9861d0d0219ec37b8d53078a003c1e186950e0a0dec1bc844706ee10e404f857b0b4a16ec2de8139021e0704588801f0e6e242c488920b0fd600744c1899d1362250c0108956813f0f1400783c107860c342f18a490a2a070409c84b306d6007c39b890b1222482c3f5801d130626744d8894313d2255c2dc8021821a0ad200ec01d12d226bc4a885230ebd0076292801d1e82069c04f802105f6050a00fc9cf13e226844c889b313ce257c00f80d481e71a243a086230d520c3403283c30c7a380403d81b90c5212a422785990e860dec21c40738c4601940fc807281b30e1401740738d121d043548623061a01941a980730c7a0364079800f001a01ec0dc91df06f60e1c0c340f387861d04344872b08720c9c2cc8077089d03663a086890d52188c186806506a601cc06c872b064e01ea06cc63d095217d4186807b061a1d94584870080e71d04344829f06de07cc398872b0ed21dac3b2856700e617d4340870080e7036434240658d121d043548623061a1a5438291770c7e12ac0c683c3001a00241e0800f078a071c032817b03060f542e6838703321cc43a1844f047215ec03185210a8214f437981550f9e05c40798809011e19fc20181f3003201cc19a819f0a96273c4f089e712be176c2c885af091e040c1cd8900833f25c44b6896912d61dec2c787370b5e123c307419980ca45dc0c683c3078a060c1c385cd0e8218fc0bd86890d5212ac1e081c7001e0024311830d069607cc341867f05460a940d8916d00821b342d441838e821a2439584390b3217040c1857a82f701943a0868902f61cac757843882f701940c6800d0e8218fc34486a90c460c341ea81a5045205ec1b782991b6505ee3118065070e1a243a086a9061a08a48bb863f095606341e18743089e00240d2873102e217ec0bcc2bb03e5019634487410d5245dc31f84ab031a0f041e281c7001e188c186806502f605e439583810d9a0b8a0bcc34b06ea17ac0cf8ba280cb12ac3a08689027204cc2a080650e5610e41a584470b321a0c33f81990471019618683810d9a019487881790cf61dd20e3c539038e10e436587ee838f16642dd823882f71a243a086a9031a06840bd41c1801a032c0628297146906861e283c1092e14e46ae86cb087105ee8bb87410c7e12ac34486a9034205ec6a9867b0dee37742cc823882f706343a086890d52188c186817b031a0024101417b878a45dc3a0863f09561a2415182bb0d0a07cc3b4872b08720dbc0bd41b18a7a0ff20d0d1770e8218fc25586890d52188c18681b10bca068437087008363063400487410c7e1a24354861f0405069e46589fd13ea029c4fb41a380963c220d0c5e506c105ee2558329033605ec1bb866c833716642de9162821f15041b581390b8208e200ec01d022604445358a69149a066c538401d94a206842d9810f003a2a5c54d8aa30ef2123c04241a197262e3c5cc819b8b5e123c3bd8084833315bc0bdc41b0d0905e63a0868902f215bc2df872b069645320bcc30d0bca10e44e483810ec6111c87882e10d0608d4314417385b20b540f9414180261432092c4111c39048e2b8842a823f01741da411d8d1e132a082c3e310be2c3c301410180b2005c487801081df0f94229889c81a70fa448640d180aa039c5a740b7878203fc00840b5858a2212055c30f0295021e277813d07d245bc131407d94de3ada036c0c51416031a00ecaa5022629ca00dc01b0dc619bc18882a30d0a191c0e0806d017217b42f285210a72150429e807d0dfa1acc22b801d016e03441ed80870156447c109826f04e24654298868f0c8610d407981e103e60cd42d880b51102034c8a1891d123e)) (q (ReplayFast.packedGroup 6 0x3f9a2b0c0fd0ac116261648bf68ac315845ca40918a7e02422c3c67d089d161649c8cda8ab700742ad457f9e3e21dc77442658026039c4ef419797de099204fc197013e134c86443f38a060fca2bdc04d1e11104e20c841312b115be78e8141210d15ae59b88c68ab71344858447988f2281a2acc0491e35155e274864a85ab11540288c4d05ee192c43f83c705a9152e00e8eec8873007484640219392008421c454389ce06122a0c053046904fe07f907881b31d8406c813e8a730afc09c42b78b860ada298c2db0a6114de25284808a6b0afc2c3453389ba3aa4709452f8d2219aa282d1f50f11048e022812309fa14141a2408b838a022c4cf452d87920f7c2a1452b989e2272294c3e50495149e07d880e826f06d409b4525858e1462290c01d1e451476228851b9c4e254a28bc4d1003a3daa289c04b009e3c021f5c04f07d507d616381f48a1f421c01790a089ff0134788428787d20a1a01ece2f007913de1638cfc89eb1b0453244f38c6612b2278c4ef0c95136e16486ce896f0b2456c44b38cf618fa258cc4d10e21e2488183e3125e2e2a18cc05106322dea1dec5f90c06114444a83bd07b912be21b8098895b01445c5439f88a20f7c1cf449d97ea22fa24cc2c90a310fce11c83f307ad12560238b8a892322d445f448f857e1862244c799165111e6639917888e31a1c335446980a219ca232cc4d10c9117e3da802888af089450d43bd89ba0ef221fc3e3083b23fc42f43e78a120f9a20dc437009a0ee21ebc3d707b50f8628483e0882347cc0798d1687fb04d410f8822869b0d348df43b78432086c12b82bf076e311c5fb43fb89ce31421fbc21f0432086c12b82bf0cad0fd616385190f320abc40c8af7040902ce00a82430caa17f42b583fb016612ca1f8c4ef04c61eec08c43ed8e261b0a1f5c70d22490f9e34583e181f6131a1ebc38107b10f5634783a8876b15140e4439fa2e2287c3718b628633311c202403f863200fa1cec3e305ed05d60ba839d21ba115486c439d88b61164867439b858e0b1480c41138b76044a1ccc54f0cc50e4e3d5819087230e94195438d8bea053a1c5c59d03210e0627c83f086f317243b74373894a199a1b8c31f1ea50db6478813286d71a3c26440f38b9203ca1b3c3f5047101ae28480fb00d50d862a2890486b70c7c155428f88d20a3a0dfc6410c7a0d6c0df435f9ec60974826408381f61e3a035c06b027100b615084ad010600b407b435da0ea2ea48164359802e0a6a1a9c05d00da02c41ec434d91da1f8c08c434980da03dc75983a51c2908ae1a28293045610ba1a3c05f08c210ba122c68b0cd508ae23281e8822b017408a411f80f60d8c19c403d91fa32da017c22b08e200bc01e8829096a25741ec83df008e047c4f7842a8457017c1da411f89ba1ba2079c6d323d102b62698faa807b11c4056803c817312e484f40ad868e00bc1158471023e0ed402c805f08520f6441485bb0a6e15f42f7859b01e6101c31e867f0172081459a82af02763d9478e90311f7206540568244817300bc1da805f068e20a42dd857d0b3610a4321863d08e20f6429b83c30c0e151408f80b903f21ac43498513214e401c7b2903120f20c7c4a7434786920ed4238913b07b213e41a381e8869311c401ec4330856011c21a803c868f179c0178471095212bc21786690cca44ec28380de83d315a40f44345888a110411c402f81e600ba191c1ed0791035e47388b50dca17a4309874f0cde1992017c47107b220a429b8777023e035c191842b0952111411c840708f203d42e286350e5e0664017432388e20f6441485370ada0c8a1a1cf65014a3d021a0c5f103e50cfe1ec83dd0a1e2a72115c005076903ce2388d17143e19ec079822b01be035c38e863d088211141ec83f7047108ae2388a1f078608ac41440f388e203cc2df88c2867b001c00581f3118a147219cc22d045e07ca19ac22d045e05e428e4329802a080a0ecc05d076207c423b859911a6032c0ec857c8627285c67d90d286170f8c50842fb8c66231a177d0e908a20bba17cc4dd0c310bde028845511390bc626e8d0c85df095c46942ed8c663c6a173c0fd101d0b7e273881a85b3014422a83e511390b5625b841c85a3004c14d42b78782461a15ac03502610ace1858152854b016c065429f88920ec214dc3c31a7d0a661f791d8852f1b9441886be85272734218844504710a3e23a8238851710d41ef8bc4850306dc027813d0ca50936126814a84cf24e401442619ea2014c7ae41dba216076c2e583dc849b0c3c4f1424982e6086a122c049144d08d63cc8bd283df20f424441eb80a21e620f4c55d0471069e00e88ce81471bc40d386dd0702028a0f3c3e9044a22d41a241e5801604d2094c37f025107867858f17063e3c9a057c07f015e0f720efc293052e26fa0eec6f10f0618ac25783fe839b013421b8bea810b148c04241c981f626b20e3c04f05bd027e34a809e817319ec05c41598a5e0562072c53d01c906c63198a22835f0fbc4b3409181f20242078cb0501e104061e18100835b172c350401b8c3e006a0d3c6870db1068607c87ce833f16f46364199802a0cba0c1c47d07b105ee347857e807300e46ab407f80fe38e20b8c6dd0b8a1b6a0abc8d70431050e2748bbc82571b8436d89d10a2e171c089c5390471040e1c1837d0261) (q (ReplayFast.packedGroup 6 0x49c03782391ea5049e093806f1ebd049e037817b00ea00bc7b44125863e18bc38287511c3a049c092883902c21e62072c06f04723d4c0378f5f00de01d4017852f01ca3da40bdc06f0c563d0418f862f00de12dc7b6415d8ea22652093c2c90ea22e341ca8cb880df01bc0bd81270d1e0f840ae412782f6049c037866300ea05740df902b00ea06fc0179023207640e430e9034837f15cc0e4417b824e01bc331817b0d1e0f8403a802f1ff2402c30f901082f7198c0bd8075009e00bc8418a2b20f905ee03a804f0cc600bc0bd90b3145642ea0bdc17b00ea03ec1ac866302aa0cc40278127005e06fc3138075005e414c82c8751225e03ec28483dd07ce11bc1bc836d19f22a0462c8ad8837f055418f81e120b207d485a417b8cc605541988075005e049c03782e5200209e47fc900f20164044163825d063e30fa093c06f00ea049c0ae81218a1203ec090415d84723fd2090c6350b4227b48d2896303321e1c090412780de01d40aa8127200214242d089ed234a258c0cc84b908de101c29f80fb06d9049e331806f00ea00bc09380fb02b9049e0aa866300de01d4017812702bb402c2ff9010824f14242d089ed234a258c0cc81218972101c23783ae80df026403740e582f61a3c2838075005e12e449483db174227b40cc80e5080d01be0858239024240e4331806f024242040278075005e1e6440c90570c322eac871412180ea00bc331806f021608e40909023207617f481a412180de042c11c866300ea00bc02787991032048482484cf1a650486164861b07d64162037c10b047201bc81c80750242002c33584bf09820f6c14584308243042c0cc80750cc608e41ac83d907ba11442628545038d01be08582390cc601d40178199024e1dbc090806f001606fc1ed899907ba27b41ef85ed01ca11440ae890f0cd615d426089ef08610576085819903b60cc40db85f1147e1e444328257043a2c2c17183a1231e08ac0e38545042a1ad45d3815d15e908ae003800b103e0a720dfc06f001601d409384f9045501be0858075005e198c09084bb07b6131c037868b098a110c0df41c7836e253c0e381e10b5a06544a48ed4897701d41ac84dd07b2042c11c857500ea00bc3318199024206b425d902a8aeb012478544bb8592042c81b8c4d0aea162a1ecc4dd0216066403a81210be211441ec91db095219ac25d842a847301d407e805f0471198e3c280748cc30124789465ba212191232bcfb70562426232ac31f0c4d0ea634d83a903711916463883b0c8901d603a83c12386194e84c84d91f6d191684c8cb71f6d05de84a9077213205dc772463da1be33f47ef457591de2cea010ce250aea008231cc199209918d607d83dd0b42109c8ba462b8a5e3dba1f5d03b07d642d2313c32d222908e62b987871192273423782388c4718bc7b745a1800e14244f68963234a11bc0e48573075e07a211cc2f30b4208e427c84c48c3f18bc58c461d858e196a30dc04f0b291866027831f1a290dc631783711b3d183e8878a188c13137c31345ff8c5e176446345fd8596196a2fdc31f096d17e60278f628be32f942f4cc4b0f211776076803e8bb70c7c56c45ab9f463f042d58fc28ba7286c09686ce8b5718cc2d545cd858e06722d5c31f223501d603a85ab1e82174c1e080fb008e173400845d38b5601d44a58409126609847a045cd802e16d203ac52f0b561e8403a85ab17163d7c36885b48b5714bc1e091c3095a18cc2d545c790f2087c10282af19b1065e19b82f5032d171609e82668b7f18c431990b48b7718cc85d45b7809a33622dac04d00a23c022d9ce8917150ebe29f836c80eb14bc03a42fb85922f9203ac07501331a3c3354075875e01d404c82fb1ebd14ce4608b010dca1d4404683f70a650bee0d68f6f1eda18cc17d850901f627b44b18199080e37f415f86cf1ed60ac479742fb85f620ec7b58f41059232dc79745b18ea20a5a2d5d0b909b23f0a04cc3af00ea091402880990b1f108c5c5409983d6014404c8c4d10ca23340cc8b8b0c6642ec85c8ef107de466c7098437043e06e47934547a0823c9415780170556214c18f9038813301440f58839013213ce31990ae8133026421b90af1e3e005c34d8853055e0d6c81944238c66420a1d7cf590a5e13ca1d4c3090d460af2183c63320b10986301887d234a11441da842280eb102403a80b304c101d682480b3081201d4130c23310ba467410c84b902f6048411b91a507ce01ac37f91590cc2189a090d19d046608641be88e305c60c1c166827a80eb14bc03a8121081201340288eff1e7e2eb41304121989a21fc03a812120b23fe481191a508a2151a090cf5920b23fe431991a5175a11441d78f128167048405940759d1201d482c8f590b1e408a03ac0fd01660ea403a40b387820054059801080eb03f46268a2714ea21fc88787bd20b23d6476f90570c660b2470e8519062a0abc34d8f13019e10dc57986eb00ea15141238193040e00140c741df875a077a2d4c4a5240103962f280e48b4f014c5dd44bf878a12fa0d6c3c52385044e25381ac821f044c08743f38d16158426384f907e51696158851887531a3c07e83a88b3b18cc31890728b2b0c7c034458f863e28ca279c4f320b101be03781568b17162c2c78bf720423bf457e8fec8b1f407c7f58afd1df5162e80e8ef915fa) (ReplayFast.packedGroup 6 0xf740fa883f1ba6030403541f5804203ec284806f07ba0f6c4cc847b0bda14fc0d088e48133169c1304021813200820edd09b009a3c920e3c04d1e25065e0ca80c882f73a9451341778356063a0a6c2ed1e4d049602684ae8243014c27f40e5886e0c8a05ac59d20ce18bc8354065863e18f2010c021037e41dc0328ce3009a40ac5588f1680cb00844a581bf0b1e41da010c06f00ca2f2c281802108fa252c041cd1701be287a032c083201e020c0328021037e0b14859909b0c62252c05a812104b242da05ad0bb216618c481c855502f61b44792408380ca0b1c01081bf01060b9405a8121207a196c81e81210b7e2e2c0268ab11e4633f478340b5858e252c05a8331024a425c84e902f0ea20392092c94b0b7e0b1c50d8b8b043e06e42d340658106415c04180651ff1046e833875120d50196164802101060b944a5912f00ca097482a40e5863e32e205acbb106f20f72032d05312964164090902306620492010c06500424002057c0d710c10086032806f00422f2c26e802f01060f04824907b210241dc165894b084620dc03ad1c320fd0196037802117961374017808305ca14bc1228075016a0b140c186fb005e019485b90bb213618cc12c406588fa02bc5e584dd03060f7c017864701360194058802f011a0b1437280d719a220d43c690e70832195a05ad005201a403c8048757058e20da058c4f321290236144909880eb413482a8ff920a2415c18388a880cb0b1488d849d1436180c36788bf0efa1f8c875811b21d20d94141819680430084800802120fa008403a806500de385c83d9081059602341078813102e1e7c45988eb016241fc3728615118e192435f40b184762fa483b408d844a00547704075804240ac12d907719c608d2032c02101064122010c021201600848078065004201d404682c7201a14bc0bb8cfd1f2d02360378e17047640248028be90f3e0e5c00a8ed680eb00840418ff880cb00847fa852f04b6071a010c08300ca008485884d91f79008682982c500ea08ec84b80210b7e07d40a6407583b60074046406580de019470b808300ea415c85680151f8202d477740758106019405880750a5e03940bbc22b00dd0396164806f1c2e00540a68bb702ed01d6164852f00e90196041852f00ca415c81c90bb0c5e0852032c0b1010614bc164807500ca039412dc06f08e60174217854918aa11042b481e9069213e41fc40e581ca42742fd902e80cb0b2431880650a821d448198297206d01d603a905884b333f47e04065859218c488d8a1b143222fc36782f50fc243ac19b8a391a66096c12c85411c0e019212eccfd1f5908ee07e82398ae62e520e4c23b065102c604180b1039108ae0728473119102c6037856101fa016c34581f5207a02c20a6c8bf171643ac026814d17ce2ac478f414d95623aea058c06f098e0f5c26e84f90a060e040588407029a031c0da82570cf2415c2c4905883eb158407e868b03e907261e081db0392063407241db8d1601bc02e84732302140c1a9855d085a167c6b941c98106076c8269095205e0e6c4638a1b166e089478d81c91dc9076e04181db0456150481c422b85922fb4819902308ae3b6210ac2c50bb5076e0418b8b00a6169c81181c9802635da0b0c5ab1f59020e03781611b12020c83e8083201606fc04181c9042a425c85990b10592076c0268ab11e4108560df9097206a42cc85880530592076e7c28518839305840df80832166048484b903500a62fcc2ca90b482c301bc5db806f128e0584041907c82c3020c0b0806f128e425c859900b059214bc2df822b216233f47de416180de251c041900b00de251c041852f011b425c81a90b5216616fc2fd40838106252c046900f042a4042046c083129605840378ff5201e4044804805b01fa18bc50c88bf11d622d4299900d0d161584263838107ae137427c81c923b6475c04684a9029a031c37181d504d215341d386ac8107252c04181db2106420410ac233076d076e041894b03b606fc07280fd210641ec840907714322f4c1db88bf11d61ed410f88b50a6641fc3458561098e07247708cdb1f65020e4a581db037e020c0908ab10466467415f8215216e13647e0421581ca19141db860312b63c9a090c0fd07e601ba041c94b03b601bc70b8015156206fc041806f1c2e005455882c9037e039450c88c7117e180c367822b11d61edc45a88d10cae048410a895b1e3d08ae16486cf055e03f434584c709ba3bdc35c42158ea214cc1fb8fbf19b63bb2090c121009a3c9a0fac1c9098d076e0b0902b02c201bc5db894b207240bc07282c9096e1b3c157869b03c2169c25741c98a0613e4037836707ad05860df852f02c2071e07290052002403c808831f0ea2155440541bf976e01ba0b0c52f01ca058485d909b2102014c2aa817b065a151a0bdcaf3166e21fa0b0c52f01ca35a407285fb0a824272090d09d095e3c9a072c6470c624422041d09b1dde42b40e68f2480eb18bc82890570b624152037c07500de03940df8f5300ea00bc0378f6900ea01bc07280fb024214246bc835901063d6c7bd8f030c5e049e02587b2810701d403780e501f614246bc83590a263dbc317831f15b2286415f87f7010606d41da816c8243048403a40e580ea01bc0178f6900de3d7c0378127047203947a080751b6e3dbc1b88f58824f))))) (q (q (q (ReplayFast.packedGroup 6 0xd6643888ef06b10ede3ab9004876b16ec84d409981323b921d7cf95077a3e1a1d3c0491e310e7e22a860c873713bc3288e1c822f21c408b438189d219c21bccf1b0c623c821b8c6231ed10a265b384d12195038e07185eb05110dae2898f5286cf017c059436584d61044678420f88aa083a1acc4e71d5a0e7c6ec43538e5a42921a6cf270c5e3c821a4c7171c390276013809d079d0cde1f288c90f0e114421a8aea865b0124171432988b6299218ec40d113905ae2aa816a82db1fdc887816c83bb13ec0ee42f388160bca0b6d12302d90c6e1f787b510c6009c033919a82db0c7c2a98671055a14d40b643178092033c2824305882e3dd217fc4171ef90bee27582fa85eb012478e42ed839e061a175cfe9201504a685c862f216100b6094802c83db07b48cd40e981d226fa0bbc56706de05da056c0ad1f6d0b9600e8908813f007404f42e387ca14ac444412984e246f40f8847711b605f48a98128805b00b48d542e1a336422216ec42320ed0b2e3179082854716fc88442459492091214ec13d17aa289a147c4ef21ee098a145ce9902310a263048628805b017423b8271005a0ec2063c62f207500b6063802d04310a0e03d864084c315f402e85e708ea3ec207bc0fb01ed055e0ab82a305d509763a4864284b705ac3fc8af884430c5c18d822084b314fc09942458b7a15e211ac45101c902f605e88d284570c7c5978b28844b13bc5ce4215878a03ec908420f80a2192c18e8b7a83eb03f42b9836a83df13bc17d41bf989a0b7a072c04901c90576277815c83630f8c0b341a187ca059e45f90f31c5e0f42045c08b02cd060e2b984c881670f94059416780ba15cc0e7834f0f0d05862a28b9481170f142b9808b0f0d050602f86ef0aee0d3a090c2dd07fa2b7208dc7770dde114421a895881ef1a3c16e850b0ced03960678a290f19035e164834c817f116c027889c817b3acc52540b580ba0a3c1a2842e8167092c30140af87d20612056c04d1e0d02663198ef080df0b245b4406b8cf63374680403180b6073c17f402b805641dc0158031004200ee20b9078806300ac01883c1002a0044023803b02ce3c5c21b81b100d500ee015803b205500ae015806f004203fc00a83c10022011c01090930782134484c83f50e5a426a037c63900570264037802b015a18cc81f40ad8782008407f81670c0621f42698fc31e0e153c57940998782008407f806f02ce00ac00a8011008e3c7488884ae80df00ac01d806f0782008407f80150022011c5c58633015901be010803b206101865f98afe8057008407f802b07820054008806100b601bc04c8bf30e0d02661e0802101fe00540088167008e13442908001058e0634303868d216d01be1e0802101fe0054008805b02ce011c7b28f1d22ae4294163800080c300ec03084d109a62fcc7d3402b833242f40154061804240c2000c001025a146201dc061007637b2030c03b0042424a01dc03b00de0182048c00b002a039c12a869b120e023c226919080c300c401dc03b003200841e080610166024423e818317960f7c26e8ad7111e223488180ff028207bc8f1814d0afe2fcc8ab8f2301ae3c92048c06100760244318855b0b7d024601080ff02821544029879309a6020621b8f0680c300ec01083c1079602cc030847d03062f2c1ef84dd01fe0204888856f213e455c5f98437214a428c05783c8810300840c183df01fe00841e580e50add018601d802122f6008407f805300420f2c257856e807700ec030806f83de18cc035c06b09a241fa035cbf31f9d0186018803b802a055401083c1007603fc008806b22ae07bc2df8c4907821cb444c8061097a0ea2035c03b033207bc035806f02aa00541e0802101fe00440308255002a0674163879c80df2fcc0aa84d302c101ae03584d120a901ae3198bf320b1019641d9146807700ec1e0802122ae44445f6403b82aa00541e0802101fe00440cc803b1bb600aa01dc02b033a09540304031804241e2015d04f00430084284806f230200ac01d8031205d00ae01580210a1201bc0d0809107b500c6037802101f60f046cb803b0a5e14245e58031218e4314794862f0ad500c6037802101f60f542848bcb007600ac035852f048a0f046cb803100de008407d83d50a122f2c01d852f20d241ac05a811b063e0ed44054031a212180c0328b2f1e5500ae01d806f004203ec1ea8509078200c401581bf205e01bc01080fb07aa14bc1228031007614245e581bf209a41dc884909b00cb0b1c032911a807702f4104852f00de008407d850917960f0404c8081017e2f0c01d8d9703ea3c3205fc06f004203ec1ea852f0132091405e8209010214245e583c100761e6c6cb8261009a048478784f71e090266037802101f60f542978509179602f41e082090056050401d879b013100ee03780210a5e14245e5805300750206037802101f60f5428483c1039e016c0e281a1148a0c1417083a506fa0dd406580c3010211b407b402b839e016c0e281a1148a051c01582e106fa030a05ec02101f601bc1e08d97017a14bc0378021081214245e580be83eb013413040bf816a071c13040bd881200c4035403b8b7e0982018c0210a120f6c1ee80fb00de0f0401d8011238200c410c80c1026500ee010850907b60f7407d806f017a02fc099803b043101ae010850900de) (ReplayFast.packedGroup 6 0x7541c58327003e0dec0e091f3048a2924685818887cf009c186c01d06190f5606d8e1707b10c3600a8243231646dc15e830d05990e661f483ba872f3c9c0248f6e872b15ec80243939c8e45c487282cc86cf1a24630407f800e203a013c07f004e3b8c010816f1dcd01fe03f802707220d9a12fc25f1e0d0e4601081a686cf3ed426c8438838720fc0e1407f804e01fc78c8f070042097e2698f1c8477008412f407f80fe009c11d80211b761894842423b80fe08ec5c58347a2220cfe26981e6847701340b6cded212501fe013807f004241d47da816d0f3220e40ff908f058e445465b835d047642320b6c0210092012c7b0902d011603f42b9900303e20b146a08cfd172a423203fc49900fe01d43cc8819171608840179119005e2edc26983711f8232d40b642219476421a03fc07500fd070e1a38461088a0cfa093c473024d01fe03f81c30c8e18bc81f91188387143c269816d9f6a00bc7de407f918e1e7c41d807f009205342698bb71ec90536269908680ff20cc6e08fc31f723f042688e112236088473a40759fb6233a013c0751296009a03ac07f00ea02640a6864d1d79053604c86251dc901d603a807f004e05340e18f1680eb01fc01383c502da3ecc26c807482db0d9c0ff83b502da036c3cc8485111220e42069115213a0c7c81741e79f8618cc7db416d854607fc1da82c702da1e643c684851032079c22890e910d202c20b6c1ff076a0b1c1f2841307b23edc1f8900502da20d465b839086cf0d9c06d8b8a86cf03f41b34391878a01348e1909881471a2c05184ca86cf2e2c0d0804d0d16194a177c4d9213101fe013807f1e4e3c5c75d83371e1607840ff8f2507aa4454780883900ba14a20e1cf0709b23c8c34588c703421e7c41d800701f637d4784407f804e01fc7708ed303fe3bbc0e180fd0ae62e5426c8eec83873b645978949095d01fe013807f1f6613640d6907e80ff01fc005800701fa03ec17185290096126c7fa407f87ca0f2c03f84b503860bbc3cc8485111206141718819107210ec21e84dd0b5e001424d8df90a4638d4263868f1cbd0bbe19b804700960bb429480c7103207fc0f890390ad20e5c05e903283871ecc02380b2804f009c20b81c3001e001c8498f1d20f2233c026822b87ea0d4a0e1c027082e3c7483c8ee7082e001c005847d200e03e4818804b05c5009e0d3802682df134c769412780be0e6421740bd88ee020a013c027024e3c747dc90a720f23b9c1f280bd206206540258b2f063e05bc0c288391a2a0ab40da84dd0a72401a05ecee707ca41e47dc81c3222244641e1805f0a520e4441c83b108ee110405e9007058a0a2c2778cb706a6428a0e1cee707ca3c741c981c32126013421b80ef08360bdc62684852142427c7b2887f08a2108450f8d190a8a0f9c73d839483870d9c773416da1e643ac1778a64824f240c115812702da036c04c8889090a10346f6416d814a134c7838fa31f863e5c0e1804b02d9049e2698f07024e3e8a115c4d31e0e3f0c11586330c5e3edc7de805f014a0e447cb841588ee0ec41ccc441017908ae769836707323eda013c2af004e06fc48184d300c906fe78e90a720f208ac81840659e0e3e8c1158fc2804f0abc032847522220b7404c8027119e0aec15c81bf076e134c20a8fb6804f0f940a683d91266146466c818505aa009c8024475855e017c1c8847520f23b9c88c8529076211dc41c844121ce02f4162900688eb017c1c884d3119e3ecc15d82b9014a06fc7cb43918722134c7738f6505ea0b8a1c8cf071da60cb4797406580ca0e4423a447b87c611ea23ac2af119e0aec15c81bf093211d478e90930b6e401a23ac60f21ce0b14205c4d31f2d06fe02d81cf0cb206fc195837703820e944bf80c2872312641e1806500b60abc46782bb05723f6c0df83911dce401c1a983e50c010e460528821201d06fe0e28659072211d2032c0650922017c08280b31dd10196248806503fa002400282af119e0aec15c8fdb081611d40df849984be3eca0dfc1bf1eca0d4c80382f5093106fe052900f084606fa23ac1f3000a07441c584471d21102e341864f0c0d0e4e8968fb880cb124402f80b31dce3b847628d3100ca11d20a8c05f0ae60e4c2058150895f20e488a449d85da2e2a248c3d9171511b6236807a88fb14a424d436b86d641d2032c047009201947ed8f2488f70f9477443a7874e3d8223ac4170c0613447918c3123563daa236c6870eda19b433384a50c6e006c35544579aee3c221ccc437073111361f782992312478a221c2df20e910b622e84df0599108e40a8f40883301dc1014411808e092a203cd2f10c10e7e8568f6d073e426a1fec417200d0fe678c8c311ec10fde176879887e709cc0eb80c285bf3d848478f19058e0fca032c06505bd0fce0248000868301ec1a043eb9aee400a1f3c05b07250f86248861687bb11a47b340db81b6169c81743d98b6a15647b1436ba0ee00bc83e4177875605da051c68701450bb607f836a841703e41764137838e413205bc021016d022e07c808a81ff013c2ba40e580a617e2054c02101fd009e26e82bf0f121eb453a9149019e03941e68027004a082c09d81370151039615f80490f121eb406780e50b5a082c0da8ae9004500f6163803c87af2324533878687ab013c32a43bd8e22317a063c0c72069)) (q (ReplayFast.packedGroup 6 0x1b4402a80271f6a0724319803883933f9416a8f3a80733cbc22a803880ab0244047801d05463ef47da8453007318347dd402780aa1a6c15c82bb037200e46e383a5052a0a84013816b198210d47cf8ed10eae07b20e0c17902fa095400b81ff0b9a02447e0419d802e06741fa8fc082fb00040bccfb3012305e483b809103b2095400b85cc812305e484d809107821cb4047417983b202440be84d302f10676028878117be3d020bcc0170782023c0108179045505f611d809082f300840d98dc8829b0c7c12d409182f2076400b8255029a1734048817c82f30244122417186fa23620a6c09120ed03ae00b8daf00ee0294103823d02f10246048801d011d032e03b81c904ed024606580911b76180c0f58f60819707640e580911b76053400b811d07d502460ec80cb012206746fb81710c6603ac21f83dc833b032c0ec8df70122072c0ec801702e218cc12a85cd03fe0e7a0b8d0af073a3dba048c1d9019637dc0ec80cb012205c426990a682e318cc26980eb887e427a01cc017037e1a6c12a82bb0072007a065c1c10422032c07582d91edd03ae31984d31b922e2a065c1d90396070410684d300aa005c0478daf0da21a6c12a9007057617340ce8341214a0afc0eb86870de21b6c0b8876d070a032c06180eb08fd08462698ee6841b0704106832707ca12c4209841c841b02641068ee881230f1400b8e170121083623d841c80cb0dbc03241d98002072e2699079038306b404741bf847e36aa04ec3e910de1ed404e40798096265c03c408f811e07040df8fb28383023c86081bf82020002047c08f0ca505f60ff909a823b0f140df408f919e46b40be8017011e09540ff85cd1f81023e04784d912960232047c17d0372087c34d82af011e46b401084b509b23dac846805108aa192c5bd852510f213742a290b7172e0472047c17d00aa46b400b869b0372095410f8309057a0d540c4808f019a136401083c5211a3bb41f289370a0a0b1402981c0838b338c81541c1a06e071480641bf81f6365a0d9c0a90a19062602a8b068123024443b417d800246b20b6cf19009640b20b5c1f30cfe0a0a0a2cc4d10ca072c3c58a4121a1045e78e8437212503a681c804b1e49029600b841880eb10540f883b103b216642e8826080cb07441c5403d8aa640ba01cc05501ce09cc06181d5137d00ae1bb801e804f015400b807701d207ca00fc1f300ee0722000c01f0042097c00f8391003e009c015802f00420f0400a80392232051c8d5801106e2011c0008075058e059201cc027003e00ac0108015171605f40a28bb70149007e01e801f004e045c0b5806512960f0c00a803905da46ac04281f10982181a042c0c700960d3201cc019007200542e38a3d0f3221c44328819107237e40b681ff217642b481c8fc11e4a397c18f8d7f1a1a165c21d808482db462c0ff82af02d90196013801502fa1e6440c88391bf201946db81b280cb00540be8799103220e46fc8065055e081410391af043e083412b8189036705948524189855e0f0c0c4903f0c5e134c467846d1f7906267dc82b10e5a428a032c06509a606fa0b5c03d003e009c00a8f19205a012c2e39003147605aa08bc03d003e009c00a8117031207042b886910f66011c1768eb7042a06cc0f1863b055107063d98027002a0bb410a81b323160abc03284d90382012c0d68f22838306b481b41b3808e115c02581052065062600a87b302fb0bb48d584171e3a012c8184117807a007c01380151e3240b402585c72006045c0b5d087042a07fc2214117807a009c00a841723560fe4301403d804e005400f80db0b8e05f401e9003200a0edc2588797061a402201ec17d003e009c01e8189078a005407d80db0f32206441c8df9147a045c906816a831305f40d38346807b3ed48428dbb0c62422c1869089034e03ec34881ff211e00f421c417d803e036c3d9416b81b61e6440c8015107237e451387f702fa0abc61a918b20663eec78f90af02d642520bec799107239840b6d03906b642ea0a8c2f51ec9007e0138015003e051402f818902da0b9c07e85730f0e385c0a88445069e0e840d982f282db00540a2816d014a1e6424d8f9709a6401a052c4230686029417a416d802a05148d583fd058a0674129824f034e051c23b81f102fa0a9412b827321d207cc40b8699235d051e20b9118803f009c00a8189003e0f643cc8819107237e40b68146822f12c408b868f213505b60ff903d0769051e00f83d9004e00540c481c102da009c00a8189003e0f643cc8839103237e424d824303c6462c11091b7049e0abc07c8b350912051c18a807b057a074434a838b001a0844269835283833ed416f84d303fe421a00fc027002a385c0c481c1003e0bc40b6ca3d02da219443887cb064f3eec269909e803f009c0c480151c2e462c157801f04423364178c0ad04be0134122c4d32125088680283b707ce1e5a00fc1e3049e005412191b72316385c07c81cf0cb2007c2238c570579070600a8e17044106260138189002a05143018d771e1230c47a091ab1c2e0ff20c4c027002a06241ea87b2831306241ec87b28313009c463883b002a35dc12f81890486462c8db82af05560c54467865907fa007a0c4c60310de35dc11087b30ba601341ca82bf212a0bc4522401f80b60054008824303c6462c6d791b700f6) (q (ReplayFast.packedGroup 6 0x16c1768027082e02be1719086812f33cc19c821a8123000420b904e80e300040fb817e80cb3a24826405b80ca02bc04880f90162047c02d825500f60b5c0e881310276184410d821f0421016e0578091004e006402d8097045a080c1b38070812f03e40f982d703a23a4202dc06500b603e40138019075a05dc3a283250c7e190c2558096823f0194057805b012203e4013801919e6318c03d836f03e605dc3a2863f0c8619f404bc097002e113a04bc20706aa025c22740b180ca02bc02d809101f20a8c6798c6300f607cc0588011040e0f1415d911101bf134404640b1815e01941518cf30122318c0f9807b004e037c1a58351040218fc32184b3043e19bc21a80b107de101c8cd40df80ca0a8c04880af19e601ec63181f30282005c02d80f9004e00640c3818f03a6047c14185991a8e15e4334866501ee037a08fc05b01f201941518091015e33cc03d8c6303e605040c381d3002e082c1ec818f0cde19f433d80b122ce190c351874b040215e410f8021023e36ea0a0c01718d606ac31f85870c8501960b1805b015e03e44538101012215dc3bb8065028227340e781d303a2079424381c30cd6055c31f8c6b0e46063a0f2cc6306de07cc3a2863f0cba1cba0c5c2e3004d058e07c816303160706010802f036703c42699118831735047da864709a6143c11c818189b242320b1c0af00b60404013833702a63c7488c802d065a3d920a9c02702020b8c26980f11e0e00b40b140af80b600040138019015e04040a9802f082a412c7ac866105c505fe013811b2095054e0578001225e0b9c097c1c1209d025e105809680cb005c07c824f04a6019403d40af800206ca02dc00100be016c10a800d015e252c63340af831a085202dc05700be011c00284b903de087c116805b057e0b5c0a48339040e1a8c15782bb06ae0d541a5863f0cde445c33e80af086a009c00c85631332009c0978889211104be08f8519218613647e2411f804e0fa439340af80ae017c09791670315016e0f7822d000a12e402d805f008e024407c80270032047c0f2813109ba06040e9817f03a201ec19c820706ae190c31f91170cfa087432f85a90e5e02c48ed80af1b75047e0f7805700be001404880f9004e00640a985630a7604e40e8811e8423009c1bc8893019e008c3d7858083df00143104091812208bc6af40918122015c00291dd048e016c02f80011eb241347898027086e1baa048c001004e084410f822f06120c0c120830f0d3608840f78f5901223c4c226905081231a6c00080271e2a024483241ef84220c2434d822f000207ba110c0f912e9084600081b90422357c0f7c02700320ecc1d180f91f5a3c4c110912f04ee1ddc0a081ef08a206d42d68f588443009c017904b066e134c82742118002357c1088215860e4132108cd5f0002007481e8c66841b0c0462b41ef91a625fc66041eb8002412a0eecf25062e3db20ecc0012099029600b8cbf066a02920e4c21f053106761f2831d111105a602784cc804f000401340f19f7a18bc7e140bd83fe07c42b480bc813342a431790ae804f02640ce802f004e04040788ee3004e0264080819d01e205a4770802d0b2600bc42186471d763b1402481c91dda072c2008ee908f61344773868f07ae3bbc1988ed90dca25243e8889d030a1e2c51b88cd0b5e138421e86750c25072e017810101e2210c119845d059a268c29e84df07fe1b142338a1e83930264013819d005a04040788ec51d7601241e181ad0e5a3b9c77784e7189a177c1ac8ee880db08cc0364169804e02641e1819d020203c40c6894b02d1067604c802703320efc5d28027013206641df8785119d06562eb82bc82d33bb42688ee68133009c0cc8099129605a477340cd893e1a3406641699da613542a541498b0604ce16b807a819b127c119868900db0b344d1842c804f067476f81b3005e412c0138f5900da105c6a1904f01fa07fc824902303de415a036c06d217a413a036c0271eb20f0c03684350f0e408c3e888390c0e1a2c348905520b241241ad82b11f5901b6168802f2096009c7ac866107721e2c82883df2199009e02e83b103e211dc21a90bd209e15cc2b48fad20460a7c789819500da03ec013406da046012c03680cd1369009e0f8857320460a7c789804b1f5a06542b480270ae215141d88435005e412c27e8149026606d40b487f3220635fc29690510dea02f20d9d04d0366413c0e08306836741344a58306833b414c318904d225e06cc827802105ce15c4348904b204646ec789804b033a3d6422d851a833b413c010904b0d2215c40ce41c189a2007482a41b3896a069c897419d80ba14742194183872e2e2a0bed02302be3fe20bcc9130861053630283a306fa0e0c1c28171018a465437086f3056d03ae1d9829504c902d6306840f10bd028e2a2814c81230fbc18b408f83ba028a01ec54f0079009e02e80b50aba0a4a000c0270202000202ac017037e01dc6c3801e800300040e58fb2807303f40c1402781223edc047817d004e02440bc801703661b44238819c804f023c00e8179012205f412a802703c600e41518fbd1f6a114c27a8ed28073024412a81e3011e03ac34d80171a0a34f468084b30726346425486a506660ffc30385d5001e09cc8f9876d070e04cc36885cd1f41009e0be82090122023c00e81790382) (ReplayFast.packedGroup 6 0x11c1e191570202009c4a58621043e07742a18f1d062e3d92014c071009e008c03a802d0052400c83a902d21223d8469d861b210e07fc847402980e2013c03a802d02020184013801900523c2c7a980cf0b021ebc0c580050972188428f8940805301c40278075005a0f0c303810100c2009c171810100c2009c0028621043e02340148f17062e3d7a014c02300523c9c0f08f091e02118c1cd8f1d0d1e3c92014c023004e1e643c688390f5e061418b80291ede3d0418f8111055901d608080610046009c6a080c705d60d343c687c30316001402e84b906e2026406783e902d22fe4282406185da00b4042404f80e201840278075013e35040168101074d027e0138101013e00b419b81b2813f011c011802708460f9419b8b3302a101d601382e7174a046c189404f809e01c46dd82dd00fe023403a84ef04c60b241cd886d11d60fb484e408d87ca009a03ac3b5054607fc8888a0710ce440c26883c9011a10d4396800911ea32fc03d825d02d50186013806100ea36ec1f2807f030a2d74277911103fe0ed203fc023200901d6030894b0046009c842909307ca2d748024061878601c403f80b1013e35043cc8c4d1072219403a81cb211a018426880f080eb42440119003035a1cb48438075211d03c621a8787210d02c602f802705c60b9c5d2805f142e02ba03fc05f00fe0b9c5d2809f217e1344861409f80be062a03fc02705960b8c1b5407180e2076404f807f0002017c099407f80e2076404f80012092412c8118799189a20e444b807f0002008c7fc90590fca0e0470e904f03fe415a04fc001005e44bc8d18021209e008c01390491ff2415c0378fac80ff0f0c000802302fa48348274071800241340238001004601fc824807118ea112475b817d209d01c603f800100e101fe000912f005e008c7fc904b013e408c05886611eb211dc0f888c90a8a01fc82740b18002315422491bb08a21e1c2a29129209d027e000804b0f2a0a7c789407f8002008c0138ff912de412a038c6611e263d640258071204501d61a48a1280b736244a3405980b2104c0134059833a009a011c059004606b44a5808d09b2079a02cc02300b2069c19f40598046069c888404f92960b948494023809e011c013802300b200bc626886500160014000912f0972188404c8157043e08bc1f7919b04ce10d409d82fd050501660278047000a016c25c805900fe10d4626886500e90166013804f00ba0014011805906e235041a683e5062e020e10f862080ff025c129836280eb009c444806080b7013c023800b004e00048258fad07ca061426c84d309ba415447b904e809f040403a8431009e008c017854500b601fc8168f191f6a0d742cb407f809e01d41d8805b05da062a03ac027009e016c21a844900fe00b403a83e5079221940009023166e3c4a03ac07f009e008c0138019089201d405e8435005e016c030886502da313203fc449086a013c017802300b60bb403f809f210e03ec626878b10ca0f7c030917108ba398418881ad0dfe349c2f284c5033e020a04fc44900b60bb421a8889004d01fe011804f088a10d402d8027096a01fc04f895908a210cc5938a1e813f009c22482ed005e111421a83c31ec23c6437584d10f16091c84683df096645c43a486ec80ff013c224805b05da10d40138889005e1194030c2e1004d013e011805b004e01fc1b8809f1a820184063804f189a21940588435068a466c41f80988163008c04f8d410042446402d80c7028e009c03f8371009e1344094801900c210c40bc85450bda166c20284dd06da0acc72386b0813f009c011805b013e10bc2288a6510e20404058409f804e0f94011805b01e101fe011805b004e01fc0108d4107ca027c078c43508920f2443280b1818e2cdc1a6409f804601fc07d8431022a07a427e84c70d1604a426c80f080ff008c03f8001225d01fe0119119176e054c6a0406188de2b82011cba5025e018402d8023005e00b4679852710860404066807f016210d401382ed05c620ac07f809e812f318c67981f305a6025a058c6430e4210c204fc0270032285c0a2407f98c6001402391dd040e07cc157874506961a8c31f84290e5e197c10e82bf0a32027a011ca0f00b6008c29390308047008c22480b10a4e3c74025812f00c2048c8ee8207040612e411689c300fd048e2248f1d084e11440138007015e2edc2378f65068a16b428081b504b20f6a058c023089204bc0918f1d009602c425c8005084a02be05780268163008c22080270032476c2248123086a009c78e804b0032051203fc63f0e8a0af2011c12f00c20f0c03f812318aa10bc2158f1d000a002c02e856d23ba080c8ab84b90c82190c10f822d02ae1d1434281f30bea0b5c28a813502763d940238027019e24e4011407f825e018402d8141000a01fc21880b11085050610184b90c8208b44e14133804e0b8c825412f8a4e04ba058c19b1cb101863c280b100b2017400280270266047c25c8253012e05040308f1d213e3d941f78d03062d018602e8059008e01845d2870680c3009c3c690f30652052403090888293009c3c487ad09a214840e4821a8283156c850413380020f0c0c68c668163149c08083c3016204bc08f801103f6086a097c001025d047e16981328163094c00380910292086c10e833904da02c420b813e8163)))) (q (q (ReplayFast.packedGroup 6 0x8c25640038012000c0d68f6a80133d942698f2e80071a54001823117b6471c0dc819480073b14011873b00120f94301886f079e1144001810111921272001c0230012015c1f2873b0c0621bc1e7805900b60f2c0018175092206e410f801a80b3008c00480570e76000c1f2860310de0f3c1e8845109ba01bc035805880df0404464809480d7008c39d80570c0621bc0048263117e22d41e5800302ea263c7b6868f00ea1a6c0dc82af043e123c36740599e8e3d2c1438f4c80af000c34a873b00ae016476240578466016c02b4059801208cc0dc873b000601647b4894b00d6008c27a8a19012a114422988eb11923dcc7a382251f1101ae011818280b3008c39d823303721a3c421849080af086411b80e3233900260048f608037008c1dd8f6c8013008439d400380ae3d8400d8f6b0012000c119821f033201640ff806b1d7e1354765406b80d63cd426a8f8a80d7008c0354059804600240018233043e066402c8f931d9e01ae1f4806a80b3008c00d800304663dac10f819900b23b3442a83ba80b3008c00d8f6b0006087c1cc800304663d9a00dc0030466087c02b8199035a006c15782bb012e0ce447a809f00b23b3479a8f931f163ddc0468f4a80b301bc7c78ecf1e7201647a7406f81523b2c7998f7500de3d22054c0230615027e7be8ec91e623dc47a28f81011b04f427580608037000c0d6823300ae023400d8f3509a63e2a046cf7d09a63cc200dc0230332000c1198009013e06b410f885500363b2c035c0d308a23104035401b8046000c119819910aa006c508808c813f08bc396846d0b9d023601181431e9d006e01180090006025c679821d10be094c21a83208013000c117826f067201ec004808d0e9218fc33e801b22a10236001822f04de08cc0cc8057043e3dac04681ff0e750236011807b1ed6286445f88bb116a023404f861507761b9433782830c7e10d439a869f035e0ac442f8f308013008c001822f04de01ec19c8233043e0d5c15d863f1ed619bc00488bf116a023430a809f89b23cd2046c4d91e710026001822f04de01ec19c83570c7e19bc119822d043e015c0cc81ff011a0cf417f800900160f6420b80711f15023600181fd045e09bc03d833906ae18fc32f8213057608cc8ca8605010a0042004cec50f1a22d47b383e90c2d000e8fd809f011a1cb40048203040a000c10c408d811a027c054824f049102a610086e70579023604f8add03fe06e402b808d04a646dc1468201000a001c15791210d461af41a5821b0cf60afc05483bd030d02a61768f650f1a14648798f7105123d0a04fd1fb011a027c24f8365059a11744d184df00f60a340f9409f8436008c8fd81b9011a0864135809f000a001c63080a90756094c1468201146a448435186bd0cfa447c349849d031e23248b340a9812e0cac04a838b18be178c2e08bc6813f46dc2c181f2812b008c24e406b80460f8202bc02300d619ac631802f004202340cc80a9002e1a6c0dc809f043e087423591db01e6199c33780570d2622fc0b986d5116a23141ed804707be185c057405781521a6c046806b0332318c12a8403002e00bc05282bb19e6025421a80568163008c19140578046005c0108057137e011c05781ed0c15015e00b80210782011402b80b7060902be0118021075e3e2a054c02f00463c040928f6280d700bc11982e91ba60b340dc806b04de268c03d409f8372095434d819904de0ce419a86a32242112c88f91da8133008c45f408d9296145c7b24087804616ca042c023092901fe011860280eb0f643cc407180460412027c0211ec2008c010804f000e00047ac84b900e210044a580fb197e052c3458f5f00ea364c6ca8f571e5a3cf47618f551bc2217c5de860d027a137427184ed09ae123450c84c30bc2151444187a9120a2d6453440758042252c0008f59009e03ec00384b900e232fc0a58f5f08020cc47b7831f1e5e3b147a083e5027a2a9a038c00103323d62037c2c9010d01a627782c90515013e7af8f53129600047ac804f0972467400b82bf1ede0c7c15683f71071013e011894b0d1600840278f83063e28641b08b94809f1a2c4a5804f00523e52027c31f0d160584027406185921f7202dc19901ed01661f48478809f008c4828a18807b008c5de4029804606c2013cb8b004700a4013840900460f14010920d1b75008e011804f007a00a40138633214e421c8bd907917e6468c06690a3214a251c1648dc90b4a3ee2011c04f0052008c8018021200d013e013863309a63f0c25a81a6807b00a40138001060e412c0108bf318cd00a602c802780520e4401481c100520f040388021004e0a8c16e807f222200f41da805b0152057c817804507b201bc50980690e2e3f7a022c05723a500f6010911107821cb406f4029809e00a481780451b760b7403f808d00c20e6c1da81ff22222bc401e909c80c30c7c84e40459296008c014804f205e401483b815f212500a602780710052009c03083c322ae008c022902b1fea40e416483e507e23e8a022c02700c201141e191570202008c0c580e90096068c27783e51e2e31441cd82c911be21b2030c0450202008c0b6900320ea40b40af894b015d01161e191570202011c02e8061004e008c7b0900320ea40b478c908f036e0b242d6817b05f6114426e8045210d0186002808d00ba) (ReplayFast.packedGroup 6 0xe6c0ff8fc080a7252c7e1400b9f5a024403b8053001601545a0400b809e3b7c03c800b00e2414203ccb410076090c0f1918b048e0abc0dc8f1303fe01e482b83c70c01014e03b804f01fa014c81183e51e2600ec003804b013e04b42e24053809e2d0412a83e50076001c101821f0b8a014c080904c8123009c03b809100ee03f40e2409181fa40ac02581011e2d013e010907500423ed407e80210076042c003804f055e0ac4825908d097208145ed868b21123b8c20080ab027a0fbc08386af0b462952027c0210076412c0278093211d013e01080070972422407e902d0076042c0cc871b049a100409e809f07de3c6426c8a8b211a1b9c05280a10152013c0db8a6880ef024409f8007097202e40cc90871dce427c0628207040a087c117802700fe027418d8f651e3a375403b40c5827e421c0cc8007097211ec84f90791dce0abc0628203043e00ec01e804100fe044422f40b9827e421c85280b90076031e277803c8173001c05c40c583f2086c5108218818737240508f1c816f007c0a88c4c80ab413402980268077000402a80fb082e413c02a80fb0076105c02a80f901f640c420b805501f6007c03f88cf165e176478e8f6500fb1844052405580fa030c20b80551ad6405a03ec0c3082e01f40038001016e12e45bf802380fe008c3cc40c3803e015441e90048183108c013405580aa3f541fe40b79fe603f47fe40b580023fe202ac05500fb105c005800700fa02dc801407da02a00848094055800237ec6a19001000e12e400f883b1bf60f2c0aa800b07fa2e6c6a283e300fa015426c8331202216340cc831f06b610041268159154d02ce3d78098815f3d64330802681530e841bf8564814f2bec01340a19baa029204fc04b032d026e18a818f0322064c0da80c9054e0a72011c0230169025e01180b2812b008c10740938046136a046c023059d0226011831880eb008c0b3407380460682037c0230c1901ae011829680cb008c0a140598046284202bc02319f90156011885e8083008c367403f8046107a01bc02315b100d601184f480570084825401f8046231a00ec04b004d006e02480268033008c09b8b8a801b003443b401380260044006c013078a0664000800d037e319a006c001078a06641e083c300360074015849700e600647ac800d04520e0c00f827f0b96010200fc3c10786276c336808c801b00041e2819900323d641e0801b005601cc24b801d1ff2004c4c1800d13b6029c050899d12860df44d8810d12ae00dc01a89c7040602241e389d4801b006c00c83c10786004c2ea800d090209442ee400d87820f0c00c85d5078a006c0158497033200040398983003a3fe40078605001a16f42e489e5003e0dd44d8810d029e255a00cc3c100360f140cc8001005601cc24b801d001e181400683c3003209cc1c2838306ee027c01f85bd003e279201fc3c100360f140cc8001005601cc24b8ff901ce007402b89b100320e0c4c1810d12ae09cc04f83c3071a11fa00cc0e7003a015c04d83c100360f140cc8001005601cc24b8063003244344ce80a90c8e00fa015c01d0036003401580e700aa030c0ea806a80ab00ac073801d00ae006c30283c1001a0f0c1398385029a027c370824314920ccc39c404186e61202015c001078a06647ac83c30782006c7fc904f2096155c826401d8002066403a401b80020f140cc801b00aa319a00dc0010332006c00e83c300ca009a00fc7330322339a00ec00f01ce075c02b813900de14ec098401b801a006c073801d07e6004c03b801f00b2081a00ec01b013e00fc1e183c10036027c52480e7013600040cc800f0026018c049801d00ae0e141bb813901aa0ccc24584a1094a1ce4750824302aa00ac82883e3209500ae4e5893f13a626dc4bd82910b72038200ec1990195006e000819907820f0c7ac801d005609fc13c808d0036266c04a809708d24162015c02b018202bc02040c18c0a0f041e182db0eda1b84336866701ea14da057c01300ee466400f4041805600040cc804100eb015403a40418c0a0b6c3b686e1071219b40e880ae8057007400083c503323d640078605001a0f0c13a802b003e0e141c182db0dc214440208191015e339c4ee89850142251415a81b880830f14007800d078609f42bc81a9030d007630280c10ec20104015801d0e650106060876107820f0c02080d90cda18b4387848106a203d4298801e8183008c00081991eb20f041e1827f04f202344cd80970c1a37dc828402b833209d4015401d804615141e1819900023d6403283c1003a010413f808d13362dec04a404187820f0c3b080d90cda16f4240401d8332003c302801304f209d43b0801f0e5605c416d81030b36043c07685f30082090c00e9194815f0f0400683c30026144424085ef094e128442740a9878a0f0424b8073128626c414280dd06d22e143e34093878200341e18383022603042e581bd0126120201fc3c1078609fc0738a49001a004c06185cb08fe17d425084a31d42330401f409f8332003400980e7221a03141c1827703be292c07540978906417a04ac35f20cd0236046905b08b2417a046c45b08aa419a03ac3c518cd01be1e2800f0782003406281390b861452035c3c50c0a0f0400680e701a2030c02b81a5025501661aa818880af00341be837f0185006e1e2904e8013)) (q (ReplayFast.packedGroup 6 0x1c000904f001e004484f8233233a007616b82371ba6015c03d828c8023009c0038001209e003c0089093009a372403e8f1c8023001c02381011e3a0bd40258f652062049c038801a801f001c7739079200e003c00d83e51f7201a4852802700223f6c8494011800e00048278019213e0734061400f800e3ee40038001209e0f048038ee7001e005c00f8043008a12e4008909f01061612007c0071dce401c09e8001209e3c74007801d213e0fbc04c802701621ebc0338024803b00bc00c919d1ba6238c1be8bb704f5003e0038f1d0002413c849800f039a013484f8a75144e467443d87e1057e00fc6238118803728ec00390868033157c396401181ca1e04817400f822e001e01080071f6a06b40c040098036000a003c011003a001c02d83c5001e00cc0048019004611ec014805d0116252c0588097086a3bac75d8ef11dde3b4c76c80a3086100a603f886308f602c4014868b00a500a623d865323c6020426c8f228033004400e8007001e00244a583c5006606b45828c45237a09c4016847b057e00c403f8041006e218c32b91e303c1003e008801d000e016c00781ad033201b423d807f004e02c4023843504960ea41ec400f800608241e2800f004e011c024800b002e0f640388f1e80230074008800700020764014811d003100a60008086802300040808011015d008e00a802300150076015907702023c5c0148451119200748154029800200a4824402b80024124014800120921144229845520fa000c0d68c45237a09c40ff907f04660afc336908120f61d3c0354029806a01bc770838f20f5008e00a8231040646dc102811f042e015c05d807680230f1401980010032004400a800100ba025c76f400f8012414c0078edf07ca008c0ec80291eb202fc11180968053076400383c5006602540458f1320463eb418f84d90b2e41542a2803a8047001c07781c7023a3a22007c3c5002a0036042800a8013001c8ce82bf0466047c02a8200800f00340038017097200240068039078a1a3c00380330006040400782f700524252007c00d0072066423d40098046023c0068039000e005c004800f03320f1401988550119008e00381010072002404784ef0c9606b41648657008100260068007002e12e401c8007078a00cc0048f93004e008c1f1807f008e092c7c44009801a00e40cc847b0012009c03f84112135003e1648233040a0abc873883521e6239c164828e800f009c0278039008e012c003802b00e2003c3c2800d0072023c176903b206640e4016838f09de40d476c80d71f45001e027804d00720f1406d83d9000e00547db8ee507ca01444a5868f001a00e40108029212a08cc622807505dd014601c80db078a0f6400380151dca3edc047806903b5013e0278f1f011e00e41f1808d00a23c92027c00d00720e3c75d808f07ca02340278f2480a31a3c0144039804200e478c81010072009c01083c51e32421401980511ec1015e134826d03e500e601c8027004201343c29084807300e40318021014e421201cc02100c6017c0b68fb5007207d484740398042023c164803900ae1a2c846405f804200340478799107201cc02f857303323b8c0fa908f1c3a01e47da407380421e6441c808f06ba3874847802b8d1e210a006c001078a00349069058801b02448298073011e00ac006870503fe415c277803d20a202f405740918056003404780930e0a07fc82b81bb02ba11443f288c9204501ce080800d801a00840f5400d8002023c04d80911dbe00348268f5900e61a3c278905680e700347ac80732099026e00080188123023c00083e5011a415c027c68f009d023e0489005011e0404060408f811e017404d80971dad026e0008015065e3fe204ad04d01271e1482c4091816a06640478ed707ca00d4013840f0161023e0109002801f026487988c90ae611441e984dd001d001e00391a080f3001c04d4077800e0832009c0070025011600380448053001c0144075800e023a039c00701290186003812080a7001c03a404f800e01ca021c007053500ee0038b948067001c6cb401f800e1432008c00723550036003800c801f001c262400b8022001e20b800100ee013c048800b00a6003c00f8007097200ec0cc80331dd242b403c821f008611ec2e240438086001c25c804b1e3e028426c90aa808701e410f803b027a001c25c8f670e320a040db8267079a17a414e40338332001c25c803b1dd211ec034401f80660f8c021868f00f2087c030819900fe007c7768b2f1d7628fc0508ec480c3015c04c82bf21e622d417c83d0808700ec04681991ddd00ce02182af0065010e01d8007040a087c0494033807604f4013801f0fb220ec0ad8108801f014c03b804f0016024401d80fd000e003c04e8205055e027c0218033027a0fa403486971c36007c03f80410f6e1f6441d886f05820b0c8bc802502120aac68383cf044e124c2c8833b09da138c42d4043813a001c10282af01fa40e401d800709de18040218060813f001c25c803b208613bc300806107be04ec09e85f71db5027600384b9007603f4118809d1db6410c2728068813b08c410f803b01fa00cc049c0b322f900ce0638edc801f01dc007803280f3001c310405380ee03f40298fa280ab0abc0204053812201dc027800b00a60c7c00384b9007606647dd8ed307d2) (q (ReplayFast.packedGroup 3 0x24003801b097211ea004c1990002000c01380470016004c1e18136800f0f040068003800e00240d380028013000400840038012007c00c919d057e00540078003003600140b2800f07f6139c43684d3221e448c4758fc31f663de4156400582de003a001c009003e00646e98257233a08cc00b8015000a003c2698ed31e0e3f0c7e080031f6e02b42a7808914263cbc00e8f9680072edc21282350005007e507800e8013000400786d7002a005c0088005001e134c03f88631da63c1c1f7919b23c610d47db8097085e006c2398008802342f4007c007119e001c000904f0332001c000904f0022427c25c8017016e) (ReplayFast.packedGroup 2 0x2004400780050816000c00f80090466081415780190016001c00d800f09a63ecc3008fc08013002400280070036003c032840a80131b5c0074005800612e4003801b000a002c00784d31f7600f403f805909ba1ed40308fc0800b0024002400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34317 : (runProg 6 (evenMask 217) (s34317,get4 s34317 0) p34317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h42 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u106 := (R u42 Z2136 42)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u82 Z2555 82) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34317 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3454,(R (R (R Z7332 u21 21) u85 85) u89 89),(R u1 Z13 1)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4748,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R Z1867 u98 98),Z5432,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2501 49),Z6300,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z284,Z3672,(R (R (R Z7641 u21 21) u85 85) u89 89),Z284⟩,⟨(R u32 Z1203 32),Z4971,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z5596,Z2025,Z2025⟩,⟨(R u118 Z2878 118),Z6574,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5087,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3103,(R (R Z6889 u21 21) u85 85),Z3103,Z3103⟩⟩,⟨⟨Z659,Z4224,Z659,Z659⟩,⟨(R u96 Z1605 96),Z5233,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2346,Z6066,Z2346,Z2346⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7143,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3514,Z7387,Z161⟩,⟨Z995,Z4808,Z995,Z995⟩,⟨(R Z1896 u33 33),Z5468,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2673,(R (R Z6401 u21 21) u85 85),Z2673,Z2673⟩⟩,⟨⟨Z309,Z3716,(R (R Z7669 u21 21) u85 85),Z309⟩,⟨(R u96 Z1244 96),Z4999,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z5631,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,Z6648,Z2973,Z2973⟩⟩,⟨⟨Z542,Z3884,Z542,Z542⟩,⟨Z1489,Z5128,Z1489,Z1489⟩,⟨Z2242,Z5809,Z2242,Z2242⟩,⟨Z3137,(R (R Z6978 u21 21) u85 85),Z3137,Z3137⟩⟩,⟨⟨Z693,Z4416,Z693,Z693⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R Z6126 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R Z7186 u74 74),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3569,Z7468,(R Z190 u67 67)⟩,⟨(R u82 Z1030 82),Z4863,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u118 Z1953 118),Z5524,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z6462 u21 21) u85 85),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z346,Z3769,(R Z7701 u89 89),Z346⟩,⟨Z1363,Z5024,Z1363,Z1363⟩,⟨Z2128,Z5669,Z2128,Z2128⟩,⟨(R (R Z3023 u51 51) u57 57),Z6732,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z588,Z4017,Z588,Z588⟩,⟨(R u32 Z1531 32),Z5152,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5875,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3189 118),(R (R Z7056 u21 21) u85 85),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z740,Z4548,Z740,Z740⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5301,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3382,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3633,Z7603,(R Z244 u85 85)⟩,⟨(R Z1170 u21 21),Z4920,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1999,Z5565,Z1999,Z1999⟩,⟨Z2823,(R (R Z6488 u21 21) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z377,Z3831,Z7822,Z377⟩,⟨(R Z1408 u89 89),Z5059,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2197,Z5711,Z2197,Z2197⟩,⟨(R Z3051 u115 115),(R (R (R Z6818 u21 21) u85 85) u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z633,Z4120,Z633,Z633⟩,⟨(R u32 Z1573 32),Z5189,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,Z5998,Z2328,Z2328⟩,⟨Z3248,(R (R Z7109 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨Z775,Z4644,Z775,Z775⟩,⟨(R u34 Z1819 34),Z5368,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2471 48),Z6236,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3427,(R Z7272 u74 74),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R (R Z7337 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z936,Z4758,Z936,Z936⟩,⟨Z1871,Z5437,Z1871,Z1871⟩,⟨Z2628,(R (R Z6304 u21 21) u85 85),Z2628,Z2628⟩⟩,⟨⟨Z289,Z3680,(R (R Z7654 u21 21) u85 85),Z289⟩,⟨(R u32 Z1215 32),Z4979,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2029,Z5603,Z2029,Z2029⟩,⟨(R u113 Z2924 113),Z6600,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3872,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1450 96),Z5100,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2230,Z5759,Z2230,Z2230⟩,⟨Z3108,(R (R Z6920 u21 21) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z666,Z4260,Z666,Z666⟩,⟨Z1624,Z5241,Z1624,Z1624⟩,⟨(R u48 Z2351 48),Z6088,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7150,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3533,Z7422,(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1011 u18 18),Z4817,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1906,Z5483,Z1906,Z1906⟩,⟨(R (R Z2677 u114 114) u115 115),Z6428,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R Z321 u3 3),Z3739,(R (R Z7674 u21 21) u85 85),(R Z321 u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5003,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u112 Z2067 112),Z5645,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2993 u106 106) u114 114),Z6660,(R (R Z2993 u106 106) u114 114),(R (R Z2993 u106 106) u114 114)⟩⟩,⟨⟨Z550,Z3973,Z550,Z550⟩,⟨(R (R Z1513 u85 85) u89 89),Z5137,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5834,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3152 u117 117),(R Z6984 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z706,Z4436,Z706,Z706⟩,⟨(R u96 Z1647 96),Z5266,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z6154,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,(R Z7200 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3589,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u1 Z195 1)⟩,⟨(R (R Z1119 u21 21) u54 54),Z4900,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1960 118),Z5537,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2789,(R (R Z6469 u21 21) u85 85),Z2789,Z2789⟩⟩,⟨⟨(R Z351 u67 67),Z3793,(R Z7715 u89 89),(R Z351 u67 67)⟩,⟨Z1376,Z5034,Z1376,Z1376⟩,⟨(R Z2134 u106 106),Z5674,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3029,Z6739,Z3029,Z3029⟩⟩,⟨⟨Z600,Z4057,Z600,Z600⟩,⟨(R u32 Z1535 32),Z5160,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2308,Z5954,Z2308,Z2308⟩,⟨(R u118 Z3202 118),Z7061,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z747,Z4573,Z747,Z747⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5306,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6202 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3393,(R (R Z7242 u74 74) u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z256,Z3644,Z7610,Z256⟩,⟨Z1180,Z4927,Z1180,Z1180⟩,⟨Z2007,Z5579,Z2007,Z2007⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6498 u89 89),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z382,Z3854,Z382,Z382⟩,⟨(R Z1412 u89 89),Z5063,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2204,Z5719,Z2204,Z2204⟩,⟨Z3061,(R (R Z6823 u21 21) u85 85),Z3061,Z3061⟩⟩,⟨⟨(R Z640 u9 9),Z4152,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1577 32),Z5198,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2332,Z6014,Z2332,Z2332⟩,⟨Z3252,(R (R Z7114 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4692,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z5378,Z1828,Z1828⟩,⟨(R u112 Z2475 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3433,(R Z7280 u74 74),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3467,(R (R Z7342 u21 21) u85 85),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨(R (R Z962 u3 3) u51 51),Z4774,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1880,Z5441,Z1880,Z1880⟩,⟨Z2648,Z6320,Z2648,Z2648⟩⟩,⟨⟨Z295,Z3701,(R (R Z7659 u21 21) u85 85),Z295⟩,⟨(R u32 Z1221 32),Z4986,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z5615,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2936 113),Z6628,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,⟨(R u96 Z1457 96),Z5114,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2234,Z5781,Z2234,Z2234⟩,⟨Z3119,Z6944,Z3119,Z3119⟩⟩,⟨⟨Z670,Z4308,Z670,Z670⟩,⟨(R u32 Z1630 32),Z5249,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 (R u42 Z2361 42) 48),(R Z6102 u74 74),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z182,Z3540,(R (R Z7427 u21 21) u85 85),Z182⟩,⟨(R u82 Z1018 82),Z4840,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1922 u117 117),Z5505,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u49 Z2693 49),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z326 u3 3),Z3759,(R (R Z7682 u21 21) u85 85),(R Z326 u3 3)⟩,⟨Z1317,Z5011,Z1317,Z1317⟩,⟨(R u112 Z2074 112),Z5653,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z2998 u106 106) u114 114),Z6696,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R Z559 u67 67),Z3984,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5142,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2259 48),Z5859,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3156 u117 117),(R Z7044 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z721,Z4492,Z721,Z721⟩,⟨(R u96 Z1651 96),Z5272,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),(R Z6170 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3353,(R Z7224 u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3614,(R (R Z7572 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R u82 Z1138 82),Z4909,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨Z2797,(R (R Z6478 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z356,Z3820,Z7776,Z356⟩,⟨Z1385,Z5046,Z1385,Z1385⟩,⟨(R u42 (R u34 Z2144 34) 42),Z5684,(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨Z3037,(R Z6748 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,⟨(R u96 Z1549 96),Z5171,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z5963 u74 74),Z2313,Z2313⟩,⟨Z3222,Z7069,Z3222,Z3222⟩⟩,⟨⟨Z762,Z4585,Z762,Z762⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5323,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),(R Z6208 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3399,(R Z7258 u74 74),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z267,Z3651,Z7617,Z267⟩,⟨Z1193,Z4935,Z1193,Z1193⟩,⟨Z2015,Z5583,Z2015,Z2015⟩,⟨Z2847,(R Z6512 u89 89),Z2847,Z2847⟩⟩,⟨⟨Z401,Z3858,Z401,Z401⟩,⟨(R u32 Z1419 32),Z5068,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2210,Z5727,Z2210,Z2210⟩,⟨Z3080,(R (R Z6828 u21 21) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z648,Z4184,Z648,Z648⟩,⟨(R u32 Z1581 32),Z5211,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2338,Z6026,Z2338,Z2338⟩,⟨Z3260,(R Z7119 u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4732,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,Z5407,Z1843,Z1843⟩,⟨(R u112 Z2479 112),Z6266,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3439,(R Z7292 u74 74),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3505,Z7375,Z141⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4789,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1887,Z5454,Z1887,Z1887⟩,⟨(R (R Z2652 u50 50) u51 51),Z6342,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z299,Z3708,(R (R Z7664 u21 21) u85 85),Z299⟩,⟨(R u96 Z1236 96),Z4993,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z5623,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z6641,Z2959,Z2959⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3880,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1476,Z5122,Z1476,Z1476⟩,⟨Z2238,Z5787,Z2238,Z2238⟩,⟨(R Z3130 u57 57),(R (R Z6973 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z678,Z4389,Z678,Z678⟩,⟨(R u32 Z1637 32),Z5256,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2376 112),Z6118,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3325,(R (R Z7177 u74 74) u89 89),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z186,Z3560,(R (R Z7432 u21 21) u85 85),Z186⟩,⟨Z1025,Z4854,Z1025,Z1025⟩,⟨Z1933,Z5516,Z1933,Z1933⟩,⟨(R u118 Z2776 118),(R (R Z6457 u21 21) u85 85),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z336,Z3763,(R (R Z7686 u21 21) u85 85),Z336⟩,⟨(R u82 Z1348 82),Z5019,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5662,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z6714 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z564 u67 67),Z3997,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1521 32),Z5146,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),Z5868,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3180 u54 54),(R Z7051 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z736,Z4520,Z736,Z736⟩,⟨(R u96 Z1655 96),Z5284,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),(R Z6182 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R (R (R Z7231 u21 21) u74 74) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3618,(R (R Z7577 u21 21) u85 85),(R u65 Z227 65)⟩,⟨Z1155,Z4915,Z1155,Z1155⟩,⟨Z1993,Z5550,Z1993,Z1993⟩,⟨(R Z2810 u51 51),(R (R Z6484 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z366,Z3827,Z7783,Z366⟩,⟨Z1404,Z5055,Z1404,Z1404⟩,⟨(R u42 (R u34 Z2156 34) 42),Z5702,(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨(R Z3046 u115 115),(R (R Z6781 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5183,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R (R Z5982 u21 21) u85 85),Z2318,Z2318⟩,⟨Z3233,(R (R Z7095 u21 21) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z768,Z4620,Z768,Z768⟩,⟨(R (R Z1814 u67 67) u115 115),Z5353,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2462 48),(R Z6224 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3420,(R Z7268 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3663,(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z272 u2 2)⟩,⟨(R Z1197 u85 85),Z4956,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2020,Z5588,Z2020,Z2020⟩,⟨(R Z2866 u54 54),(R Z6528 u89 89),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1426 32),Z5072,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,Z5742,Z2217,Z2217⟩,⟨Z3094,Z6870,Z3094,Z3094⟩⟩,⟨⟨Z654,Z4213,Z654,Z654⟩,⟨(R u96 Z1601 96),Z5224,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2342,Z6040,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7124 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u82 Z920 82),Z4739,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1853,Z5417,Z1853,Z1853⟩,⟨(R u112 Z2483 112),Z6288,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3447,(R (R Z7320 u21 21) u85 85),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3455,(R (R Z7334 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R (R u82 (R Z932 u81 81) 82) u114 114),Z4750,(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R u82 (R Z932 u81 81) 82) u114 114)⟩,⟨(R Z1868 u98 98),Z5433,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6301 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z286,Z3675,(R (R (R Z7642 u21 21) u85 85) u89 89),Z286⟩,⟨(R u32 Z1206 32),Z4973,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,Z5597,Z2026,Z2026⟩,⟨(R u118 Z2879 118),Z6578,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u42 Z472 42),Z3869,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R u96 Z1444 96),Z5089,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z5749,Z2226,Z2226⟩,⟨Z3104,(R Z6890 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z660,Z4232,Z660,Z660⟩,⟨(R u96 Z1606 96),Z5235,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7144,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3515,(R (R Z7411 u21 21) u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨Z997,Z4809,Z997,Z997⟩,⟨(R Z1897 u33 33),Z5469,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2674,(R (R Z6402 u21 21) u85 85),Z2674,Z2674⟩⟩,⟨⟨Z310,Z3719,(R (R Z7670 u21 21) u85 85),Z310⟩,⟨(R u96 Z1245 96),Z5000,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z5638,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2976,Z6649,Z2976,Z2976⟩⟩,⟨⟨Z544,Z3885,Z544,Z544⟩,⟨(R Z1490 u21 21),Z5129,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 (R u42 Z2243 42) 48),Z5816,(R u48 (R u42 Z2243 42) 48),(R u48 (R u42 Z2243 42) 48)⟩,⟨Z3138,(R (R Z6979 u21 21) u85 85),Z3138,Z3138⟩⟩,⟨⟨Z694,Z4417,Z694,Z694⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6134,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3572,Z7477,(R Z191 u67 67)⟩,⟨(R u82 Z1031 82),Z4866,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1954,Z5526,Z1954,Z1954⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6465 u21 21) u85 85),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3771,(R Z7702 u89 89),(R Z347 u67 67)⟩,⟨Z1372,Z5027,Z1372,Z1372⟩,⟨(R Z2130 u106 106),Z5670,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6733,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,⟨(R u32 Z1532 32),Z5155,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2292 u106 106),Z5879,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3190,(R Z7057 u89 89),Z3190,Z3190⟩⟩,⟨⟨Z742,Z4557,Z742,Z742⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5303,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z247,Z3639,Z7605,Z247⟩,⟨(R Z1171 u21 21),Z4923,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z2002,Z5574,Z2002,Z2002⟩,⟨Z2833,(R (R Z6489 u21 21) u85 85),Z2833,Z2833⟩⟩,⟨⟨Z378,Z3832,Z7851,Z378⟩,⟨(R Z1409 u89 89),Z5060,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2198,Z5712,Z2198,Z2198⟩,⟨Z3052,(R (R Z6820 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z634,Z4124,Z634,Z634⟩,⟨(R u32 Z1574 32),Z5191,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,Z6002,Z2329,Z2329⟩,⟨Z3249,(R (R Z7110 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨Z777,Z4645,Z777,Z777⟩,⟨(R u34 Z1821 34),Z5372,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u112 Z2472 112),Z6244,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3428,(R Z7276 u74 74),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,(R (R Z7339 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z941,Z4763,Z941,Z941⟩,⟨Z1873,Z5438,Z1873,Z1873⟩,⟨Z2645,Z6314,Z2645,Z2645⟩⟩,⟨⟨Z291,Z3684,(R (R Z7656 u21 21) u85 85),Z291⟩,⟨(R u32 Z1216 32),Z4981,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2030,Z5606,Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6606,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨(R u96 Z1451 96),Z5104,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2231,Z5764,Z2231,Z2231⟩,⟨Z3109,(R (R Z6934 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z667,Z4273,Z667,Z667⟩,⟨(R u32 Z1627 32),Z5242,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2352 48),Z6090,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7152,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z178,Z3534,(R (R (R Z7423 u21 21) u85 85) u89 89),Z178⟩,⟨(R Z1015 u18 18),Z4818,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R Z1918 u117 117),Z5497,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6440,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R Z322 u3 3),Z3741,(R (R Z7675 u21 21) u85 85),(R Z322 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5006,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u112 Z2070 112),Z5646,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u114 114),Z6664,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,⟨(R (R Z1514 u85 85) u89 89),Z5138,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 (R u42 Z2253 42) 48),Z5837,(R u48 (R u42 Z2253 42) 48),(R u48 (R u42 Z2253 42) 48)⟩,⟨(R Z3153 u117 117),Z7014,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z707,Z4468,Z707,Z707⟩,⟨(R u96 Z1648 96),Z5267,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z6160,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,(R Z7201 u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3595,(R (R Z7569 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4903,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R u118 Z1966 118),Z5538,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2791,(R (R Z6470 u21 21) u85 85),Z2791,Z2791⟩⟩,⟨⟨(R Z352 u67 67),Z3794,(R Z7720 u89 89),(R Z352 u67 67)⟩,⟨Z1380,Z5035,Z1380,Z1380⟩,⟨Z2135,Z5678,Z2135,Z2135⟩,⟨Z3031,Z6741,Z3031,Z3031⟩⟩,⟨⟨(R Z612 u74 74),Z4069,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1546 96),Z5163,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2310,Z5956,Z2310,Z2310⟩,⟨(R u118 Z3204 118),Z7062,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z748,Z4576,Z748,Z748⟩,⟨Z1765,Z5309,Z1765,Z1765⟩,⟨(R u112 Z2436 112),(R Z6205 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3394,(R (R Z7245 u74 74) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z261,Z3645,Z7611,Z261⟩,⟨Z1181,Z4929,Z1181,Z1181⟩,⟨Z2009,Z5580,Z2009,Z2009⟩,⟨(R Z2838 u115 115),(R Z6502 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z383,Z3855,Z383,Z383⟩,⟨Z1413,Z5064,Z1413,Z1413⟩,⟨Z2205,Z5720,Z2205,Z2205⟩,⟨Z3075,(R (R Z6825 u21 21) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z643 u9 9),Z4160,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1578 32),Z5203,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z6018,Z2333,Z2333⟩,⟨Z3253,(R (R Z7115 u21 21) u85 85),Z3253,Z3253⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4708,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1830 34),Z5379,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u112 Z2476 112),(R Z6250 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3434,(R Z7281 u74 74),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3498,(R Z7344 u89 89),(R u65 Z62 65)⟩,⟨Z967,Z4775,Z967,Z967⟩,⟨Z1881,Z5442,Z1881,Z1881⟩,⟨(R (R Z2649 u50 50) u51 51),Z6324,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z296,Z3703,(R (R Z7660 u21 21) u85 85),Z296⟩,⟨(R u96 Z1229 96),Z4989,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z5616,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2942 u89 89),Z6629,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z531,Z3877,Z531,Z531⟩,⟨(R u96 Z1458 96),Z5116,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨Z3120,(R (R Z6959 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨Z671,Z4320,Z671,Z671⟩,⟨(R u32 Z1632 32),Z5250,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2362 48),Z6109,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,Z7161,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z183,Z3553,(R (R Z7428 u21 21) u85 85),Z183⟩,⟨(R u82 Z1019 82),Z4841,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R Z1923 u117 117),Z5508,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u49 Z2698 49),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z330,Z3760,(R (R Z7683 u21 21) u85 85),Z330⟩,⟨Z1330,Z5012,Z1330,Z1330⟩,⟨(R u112 Z2076 112),Z5654,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,Z6700,Z2999,Z2999⟩⟩,⟨⟨(R Z560 u67 67),Z3985,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),Z5143,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2260 48),Z5861,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3157 u117 117),(R Z7046 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z723 u74 74),Z4508,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1652 96),Z5277,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),(R Z6172 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3355,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3615,(R (R Z7574 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u118 (R u82 Z1139 82) 118),Z4910,(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,⟨Z1989,Z5543,Z1989,Z1989⟩,⟨Z2801,(R (R Z6480 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z357,Z3821,Z7779,Z357⟩,⟨Z1394,Z5049,Z1394,Z1394⟩,⟨(R u42 (R u34 Z2145 34) 42),Z5685,(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨Z3038,(R (R (R Z6752 u21 21) u74 74) u85 85),Z3038,Z3038⟩⟩,⟨⟨(R Z617 u74 74),Z4085,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),Z5178,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z5966,Z2314,Z2314⟩,⟨Z3223,(R (R Z7070 u21 21) u85 85),Z3223,Z3223⟩⟩,⟨⟨Z763,Z4588,Z763,Z763⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5330,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),(R Z6212 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,(R Z7259 u74 74),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3658,Z7629,(R Z268 u2 2)⟩,⟨Z1194,Z4936,Z1194,Z1194⟩,⟨Z2016,Z5585,Z2016,Z2016⟩,⟨(R Z2861 u54 54),(R Z6522 u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z403,Z3859,Z403,Z403⟩,⟨(R u32 Z1420 32),Z5069,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2211,Z5731,Z2211,Z2211⟩,⟨Z3081,(R Z6830 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z650,Z4192,Z650,Z650⟩,⟨(R u32 Z1582 32),Z5214,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2339,Z6030,Z2339,Z2339⟩,⟨Z3261,(R Z7120 u89 89),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4733,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1850,Z5409,Z1850,Z1850⟩,⟨(R u112 Z2480 112),Z6272,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3441,Z7294,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3506,Z7377,Z158⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4798,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1891,Z5459,Z1891,Z1891⟩,⟨(R Z2653 u51 51),Z6343,(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z300,Z3710,(R (R Z7665 u21 21) u85 85),Z300⟩,⟨(R u96 Z1238 96),Z4994,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z5624,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u42 Z2962 42),Z6642,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3881,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1479,Z5125,Z1479,Z1479⟩,⟨Z2239,Z5788,Z2239,Z2239⟩,⟨(R Z3131 u57 57),(R (R Z6974 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z679,Z4392,Z679,Z679⟩,⟨(R u32 Z1638 32),Z5258,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2377 112),(R (R Z6121 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3326,(R Z7179 u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z187,Z3561,(R (R Z7433 u21 21) u85 85),Z187⟩,⟨(R u82 Z1027 82),Z4858,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u34 Z1937 34),Z5517,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2780 118),(R (R Z6458 u21 21) u85 85),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z340,Z3764,(R (R Z7687 u21 21) u85 85),Z340⟩,⟨(R u82 Z1351 82),Z5020,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2121,Z5663,Z2121,Z2121⟩,⟨Z3018,(R (R Z6719 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z565,Z4004,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5147,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),Z5870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,(R Z7052 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z737,Z4524,Z737,Z737⟩,⟨(R u96 Z1656 96),Z5286,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),(R Z6184 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3373,(R (R (R Z7232 u21 21) u74 74) u85 85),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3619,Z7597,(R u65 Z231 65)⟩,⟨Z1166,Z4916,Z1166,Z1166⟩,⟨Z1996,Z5551,Z1996,Z1996⟩,⟨(R Z2813 u51 51),(R (R Z6485 u21 21) u85 85),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z372,Z3828,Z7795,Z372⟩,⟨Z1405,Z5056,Z1405,Z1405⟩,⟨(R u42 Z2159 42),Z5704,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3047 u115 115),Z6787,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z626,Z4109,Z626,Z626⟩,⟨(R u96 Z1560 96),Z5184,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z5986 u89 89),Z2319,Z2319⟩,⟨Z3234,(R Z7096 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z772,Z4628,Z772,Z772⟩,⟨(R (R Z1815 u67 67) u115 115),Z5359,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2465 48),(R Z6228 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3422,(R Z7269 u74 74),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z276,Z3665,(R (R (R Z7637 u21 21) u85 85) u89 89),Z276⟩,⟨(R Z1198 u85 85),Z4957,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2021,Z5589,Z2021,Z2021⟩,⟨(R u118 Z2867 118),(R Z6532 u89 89),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z5077,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2218,Z5743,Z2218,Z2218⟩,⟨Z3099,Z6872,Z3099,Z3099⟩⟩,⟨⟨Z656,Z4216,Z656,Z656⟩,⟨(R u96 Z1602 96),Z5225,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2343,(R (R Z6053 u21 21) u85 85),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7127 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u82 Z921 82),Z4742,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1854,Z5418,Z1854,Z1854⟩,⟨(R u112 Z2484 112),Z6290,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3449,Z7323,Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3456,(R (R Z7335 u21 21) u85 85),(R u65 Z20 65)⟩,⟨(R (R u82 (R Z933 u81 81) 82) u114 114),Z4751,(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R u82 (R Z933 u81 81) 82) u114 114)⟩,⟨Z1869,Z5434,Z1869,Z1869⟩,⟨(R u113 Z2518 113),(R (R Z6302 u21 21) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z287,Z3677,(R (R Z7652 u21 21) u85 85),Z287⟩,⟨(R u32 Z1209 32),Z4974,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z5599,Z2027,Z2027⟩,⟨Z2891,Z6580,Z2891,Z2891⟩⟩,⟨⟨(R u42 Z475 42),Z3870,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R u96 Z1445 96),Z5091,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2228,Z5751,Z2228,Z2228⟩,⟨Z3105,(R Z6902 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z663,Z4236,Z663,Z663⟩,⟨(R u96 Z1607 96),Z5236,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 (R u42 Z2349 42) 48),Z6076,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7145,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3528,Z7415,(R (R Z163 u2 2) u3 3)⟩,⟨Z999,Z4811,Z999,Z999⟩,⟨Z1899,Z5471,Z1899,Z1899⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6404 u21 21) u85 85),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z314,Z3733,(R (R Z7671 u21 21) u85 85),Z314⟩,⟨(R u96 Z1247 96),Z5001,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z5641,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2979,Z6650,Z2979,Z2979⟩⟩,⟨⟨Z545,Z3886,Z545,Z545⟩,⟨Z1502,Z5132,Z1502,Z1502⟩,⟨(R u48 Z2247 48),Z5826,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3143,(R (R Z6980 u21 21) u85 85),Z3143,Z3143⟩⟩,⟨⟨Z695,Z4429,Z695,Z695⟩,⟨(R u96 Z1645 96),Z5264,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,Z6142,Z2401,Z2401⟩,⟨Z3335,(R Z7195 u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3575,Z7485,(R Z192 u67 67)⟩,⟨Z1040,Z4868,Z1040,Z1040⟩,⟨(R u118 Z1958 118),Z5529,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6466 u21 21) u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3773,(R Z7708 u89 89),(R Z348 u67 67)⟩,⟨Z1374,Z5028,Z1374,Z1374⟩,⟨(R Z2131 u106 106),Z5671,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3026,(R (R Z6736 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z591,Z4032,Z591,Z591⟩,⟨(R u32 Z1533 32),Z5156,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z5943,Z2295,Z2295⟩,⟨(R u118 Z3193 118),Z7059,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z745,Z4560,Z745,Z745⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5304,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z6190 u74 74) u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,(R (R Z7239 u74 74) u89 89),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z249,Z3641,Z7606,Z249⟩,⟨(R Z1172 u21 21),Z4924,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2004,Z5575,Z2004,Z2004⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6490 u21 21) u85 85),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z379,Z3847,Z379,Z379⟩,⟨(R Z1410 u89 89),Z5061,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2199,Z5715,Z2199,Z2199⟩,⟨Z3054,(R (R Z6821 u21 21) u85 85),Z3054,Z3054⟩⟩,⟨⟨Z638,Z4148,Z638,Z638⟩,⟨(R u32 Z1575 32),Z5192,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,Z6006,Z2330,Z2330⟩,⟨Z3250,(R (R Z7111 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4676,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u34 Z1822 34),Z5374,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2473 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3430,(R Z7277 u74 74),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z7340 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R (R Z959 u3 3) u51 51),Z4772,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1874,Z5439,Z1874,Z1874⟩,⟨Z2646,Z6315,Z2646,Z2646⟩⟩,⟨⟨Z293,Z3697,(R (R Z7657 u21 21) u85 85),Z293⟩,⟨(R u32 Z1218 32),Z4982,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z5611,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z6618,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z518,Z3874,Z518,Z518⟩,⟨(R u96 Z1452 96),Z5107,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2232,Z5767,Z2232,Z2232⟩,⟨Z3114,(R Z6935 u89 89),Z3114,Z3114⟩⟩,⟨⟨Z668,Z4276,Z668,Z668⟩,⟨(R u32 Z1628 32),Z5247,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 (R u42 Z2359 42) 48),Z6092,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,⟨Z3319,Z7155,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z179,Z3536,(R (R Z7425 u21 21) u85 85),Z179⟩,⟨(R u82 Z1016 82),Z4828,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1919,Z5499,Z1919,Z1919⟩,⟨(R Z2679 u115 115),Z6444,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨(R Z323 u3 3),Z3756,(R (R Z7676 u21 21) u85 85),(R Z323 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5007,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u112 Z2071 112),Z5649,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2996 u106 106) u114 114),Z6668,(R (R Z2996 u106 106) u114 114),(R (R Z2996 u106 106) u114 114)⟩⟩,⟨⟨Z554,Z3980,Z554,Z554⟩,⟨(R Z1515 u89 89),Z5139,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 (R u42 Z2254 42) 48),Z5855,(R u48 (R u42 Z2254 42) 48),(R u48 (R u42 Z2254 42) 48)⟩,⟨Z3154,(R Z7038 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R Z718 u74 74),Z4473,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1649 96),Z5269,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z6162,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3596,(R (R Z7570 u21 21) u85 85),(R u1 Z201 1)⟩,⟨(R u82 Z1133 82),Z4904,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u118 Z1970 118),Z5539,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,(R (R Z6472 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z353,Z3799,(R Z7729 u89 89),Z353⟩,⟨Z1381,Z5042,Z1381,Z1381⟩,⟨(R u42 (R u34 Z2138 34) 42),Z5679,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨Z3032,Z6742,Z3032,Z3032⟩⟩,⟨⟨(R Z613 u74 74),Z4080,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1547 96),Z5164,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z5958,Z2311,Z2311⟩,⟨Z3207,Z7064,Z3207,Z3207⟩⟩,⟨⟨Z749,Z4577,Z749,Z749⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨(R u112 Z2437 112),(R Z6206 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3395,(R (R Z7246 u74 74) u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z262,Z3647,Z7615,Z262⟩,⟨Z1191,Z4931,Z1191,Z1191⟩,⟨Z2010,Z5581,Z2010,Z2010⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6506 u89 89),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z392,Z3856,Z392,Z392⟩,⟨(R u32 Z1414 32),Z5065,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2207,Z5723,Z2207,Z2207⟩,⟨Z3077,(R (R Z6826 u21 21) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R Z644 u9 9),Z4168,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1579 32),Z5208,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2335,Z6020,Z2335,Z2335⟩,⟨Z3255,(R (R Z7116 u21 21) u85 85),Z3255,Z3255⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4717,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u34 Z1831 34),Z5380,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2477 112),(R Z6252 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3436,(R Z7282 u74 74),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3500,(R Z7346 u89 89),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z983 u67 67) u81 81),Z4778,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1885,Z5444,Z1885,Z1885⟩,⟨(R (R Z2650 u50 50) u51 51),Z6328,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z297,Z3704,(R (R Z7661 u21 21) u85 85),Z297⟩,⟨(R u96 Z1232 96),Z4990,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z5619,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2946,Z6630,Z2946,Z2946⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3878,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1466,Z5117,Z1466,Z1466⟩,⟨Z2236,Z5785,Z2236,Z2236⟩,⟨Z3121,Z6963,Z3121,Z3121⟩⟩,⟨⟨Z676,Z4381,Z676,Z676⟩,⟨(R u32 Z1633 32),Z5252,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2363 48),Z6111,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3323,Z7162,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z184,Z3555,(R (R Z7430 u21 21) u85 85),Z184⟩,⟨Z1022,Z4843,Z1022,Z1022⟩,⟨Z1924,Z5510,Z1924,Z1924⟩,⟨(R u118 Z2774 118),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z334,Z3761,(R (R Z7684 u21 21) u85 85),Z334⟩,⟨(R Z1331 u18 18),Z5015,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2083,Z5658,Z2083,Z2083⟩,⟨Z3005,Z6710,Z3005,Z3005⟩⟩,⟨⟨(R Z562 u67 67),Z3988,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨(R u48 Z2261 48),Z5862,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z7047 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨(R u96 Z1653 96),Z5279,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),(R Z6175 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3357,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3616,(R (R Z7575 u21 21) u85 85),(R u65 Z221 65)⟩,⟨(R u118 (R u82 Z1140 82) 118),Z4911,(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,⟨Z1990,Z5547,Z1990,Z1990⟩,⟨Z2807,(R (R Z6481 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z359,Z3823,Z7780,Z359⟩,⟨Z1395,Z5050,Z1395,Z1395⟩,⟨(R u42 Z2146 42),Z5696,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3041,(R (R Z6753 u74 74) u89 89),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5181,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z5978,Z2315,Z2315⟩,⟨Z3225,Z7076,Z3225,Z3225⟩⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨Z1796,Z5336,Z1796,Z1796⟩,⟨(R u48 Z2459 48),(R Z6220 u74 74),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3413,(R Z7262 u74 74),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3660,(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z269 u2 2)⟩,⟨(R Z1195 u85 85),Z4942,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2018,Z5586,Z2018,Z2018⟩,⟨(R Z2864 u54 54),(R Z6524 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z404,Z3860,Z404,Z404⟩,⟨(R u32 Z1424 32),Z5070,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2212,Z5738,Z2212,Z2212⟩,⟨Z3086,Z6849,Z3086,Z3086⟩⟩,⟨⟨Z651,Z4197,Z651,Z651⟩,⟨(R u96 Z1599 96),Z5217,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2340,(R Z6034 u74 74),Z2340,Z2340⟩,⟨Z3262,(R Z7121 u89 89),Z3262,Z3262⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1851,Z5411,Z1851,Z1851⟩,⟨(R u112 Z2481 112),Z6284,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3445,(R (R Z7295 u21 21) u85 85),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3509,Z7384,Z159⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4800,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1893 u33 33),Z5460,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2671,Z6344,Z2671,Z2671⟩⟩,⟨⟨Z304,Z3713,(R (R Z7666 u21 21) u85 85),Z304⟩,⟨(R u96 Z1241 96),Z4996,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z5626,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u42 Z2965 42),Z6644,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z539,Z3882,Z539,Z539⟩,⟨Z1482,Z5126,Z1482,Z1482⟩,⟨Z2240,Z5805,Z2240,Z2240⟩,⟨Z3132,(R (R Z6975 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨Z680,Z4400,Z680,Z680⟩,⟨(R u32 Z1640 32),Z5259,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2378 112),(R (R Z6122 u21 21) u85 85),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3327,(R Z7181 u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3564,(R Z7443 u89 89),(R Z188 u67 67)⟩,⟨(R u82 Z1028 82),Z4859,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u34 Z1942 34),Z5520,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R Z6460 u21 21) u85 85),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z341,Z3765,(R Z7697 u89 89),Z341⟩,⟨(R (R Z1356 u74 74) u89 89),Z5021,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2122,Z5666,Z2122,Z2122⟩,⟨(R (R Z3020 u51 51) u57 57),Z6723,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4009,Z567,Z567⟩,⟨(R u32 Z1523 32),Z5148,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5871,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3182 u54 54),Z7053,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z738,Z4532,Z738,Z738⟩,⟨(R u96 Z1657 96),Z5287,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3375,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3620,Z7598,(R u65 Z233 65)⟩,⟨Z1167,Z4918,Z1167,Z1167⟩,⟨Z1997,Z5554,Z1997,Z1997⟩,⟨Z2821,(R (R Z6486 u21 21) u85 85),Z2821,Z2821⟩⟩,⟨⟨Z374,Z3829,Z7804,Z374⟩,⟨Z1406,Z5057,Z1406,Z1406⟩,⟨Z2189,Z5706,Z2189,Z2189⟩,⟨(R Z3049 u115 115),Z6791,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z628,Z4113,Z628,Z628⟩,⟨(R u96 Z1561 96),Z5185,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z5994,Z2326,Z2326⟩,⟨Z3235,Z7099,Z3235,Z3235⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨(R (R Z1817 u67 67) u115 115),Z5360,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2466 48),(R Z6230 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3424,(R Z7270 u74 74),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z277,Z3668,(R (R (R Z7639 u21 21) u85 85) u89 89),Z277⟩,⟨Z1199,Z4964,Z1199,Z1199⟩,⟨Z2022,Z5590,Z2022,Z2022⟩,⟨(R u118 Z2869 118),Z6570,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u65 Z450 65),Z3864,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1431 32),Z5078,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2219,Z5744,Z2219,Z2219⟩,⟨Z3100,Z6873,Z3100,Z3100⟩⟩,⟨⟨Z657,Z4220,Z657,Z657⟩,⟨(R u96 Z1603 96),Z5227,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2344,(R (R Z6054 u21 21) u85 85),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7138,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u82 Z923 82),Z4743,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1865 u98 98),Z5423,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u112 Z2485 112),Z6292,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3451,Z7325,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R (R Z7336 u21 21) u85 85),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z4757,(R (R u82 (R Z934 u81 81) 82) u114 114),(R (R u82 (R Z934 u81 81) 82) u114 114)⟩,⟨(R Z1870 u98 98),Z5435,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R Z6303 u21 21) u85 85),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117)⟩⟩,⟨⟨Z288,Z3679,(R (R Z7653 u21 21) u85 85),Z288⟩,⟨(R u32 Z1210 32),Z4977,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z5602,Z2028,Z2028⟩,⟨(R u113 Z2921 113),Z6589,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u42 Z478 42),Z3871,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u96 Z1446 96),Z5097,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z5752,Z2229,Z2229⟩,⟨Z3107,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3107,Z3107⟩⟩,⟨⟨Z665,Z4252,Z665,Z665⟩,⟨(R u96 Z1608 96),Z5238,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2350 48),Z6080,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7146,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3531,Z7416,(R (R Z164 u2 2) u3 3)⟩,⟨Z1008,Z4816,Z1008,Z1008⟩,⟨Z1901,Z5472,Z1901,Z1901⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z6408 u89 89),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z320,Z3735,(R (R Z7672 u21 21) u85 85),Z320⟩,⟨Z1255,Z5002,Z1255,Z1255⟩,⟨(R u112 Z2065 112),Z5642,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,Z6652,Z2985,Z2985⟩⟩,⟨⟨Z548,Z3934,Z548,Z548⟩,⟨Z1508,Z5133,Z1508,Z1508⟩,⟨(R u48 Z2248 48),Z5831,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3150,(R (R Z6981 u21 21) u85 85),Z3150,Z3150⟩⟩,⟨⟨Z697,Z4432,Z697,Z697⟩,⟨(R u96 Z1646 96),Z5265,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z6146,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,(R Z7199 u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3579,Z7487,Z194⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨Z1959,Z5534,Z1959,Z1959⟩,⟨Z2787,(R (R Z6468 u21 21) u85 85),Z2787,Z2787⟩⟩,⟨⟨(R Z349 u67 67),Z3774,(R Z7711 u89 89),(R Z349 u67 67)⟩,⟨Z1375,Z5030,Z1375,Z1375⟩,⟨(R Z2133 u106 106),Z5672,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3028,(R Z6737 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z599,Z4033,Z599,Z599⟩,⟨(R u32 Z1534 32),Z5159,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,Z5951,Z2305,Z2305⟩,⟨Z3194,Z7060,Z3194,Z3194⟩⟩,⟨⟨Z746,Z4568,Z746,Z746⟩,⟨(R u42 (R u34 Z1723 34) 42),Z5305,(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u112 Z2434 112),(R (R Z6192 u74 74) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3392,(R (R Z7241 u74 74) u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z251,Z3642,Z7608,Z251⟩,⟨Z1173,Z4926,Z1173,Z1173⟩,⟨Z2006,Z5576,Z2006,Z2006⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6492 u21 21) u85 85),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z380,Z3852,Z380,Z380⟩,⟨Z1411,Z5062,Z1411,Z1411⟩,⟨Z2203,Z5716,Z2203,Z2203⟩,⟨Z3060,(R (R Z6822 u21 21) u85 85),Z3060,Z3060⟩⟩,⟨⟨(R Z639 u9 9),Z4149,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1576 32),Z5197,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,Z6008,Z2331,Z2331⟩,⟨Z3251,(R (R Z7112 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4688,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1824,Z5377,Z1824,Z1824⟩,⟨(R u112 Z2474 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3432,(R Z7279 u74 74),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R (R Z7341 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R (R Z960 u3 3) u51 51),Z4773,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1875,Z5440,Z1875,Z1875⟩,⟨Z2647,Z6319,Z2647,Z2647⟩⟩,⟨⟨Z294,Z3699,(R (R Z7658 u21 21) u85 85),Z294⟩,⟨(R u32 Z1219 32),Z4985,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z5612,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z6622,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,⟨(R u96 Z1456 96),Z5110,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2233,Z5777,Z2233,Z2233⟩,⟨Z3115,Z6943,Z3115,Z3115⟩⟩,⟨⟨Z669,Z4297,Z669,Z669⟩,⟨(R u32 Z1629 32),Z5248,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 (R u42 Z2360 42) 48),Z6094,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,⟨Z3320,Z7156,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z181,Z3539,(R (R Z7426 u21 21) u85 85),Z181⟩,⟨(R u82 Z1017 82),Z4833,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨(R Z1920 u117 117),Z5501,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2692 49),Z6448,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z325 u3 3),Z3758,(R (R Z7677 u21 21) u85 85),(R Z325 u3 3)⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨(R u112 Z2073 112),Z5652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2997 u106 106) u114 114),Z6672,(R (R Z2997 u106 106) u114 114),(R (R Z2997 u106 106) u114 114)⟩⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,⟨(R Z1516 u85 85),Z5140,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 (R u42 Z2255 42) 48),Z5856,(R u48 (R u42 Z2255 42) 48),(R u48 (R u42 Z2255 42) 48)⟩,⟨(R Z3155 u117 117),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z4476,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1650 96),Z5271,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z6168,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,(R Z7220 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3613,(R (R Z7571 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z4908,(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,⟨(R Z1972 u98 98),Z5540,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2796,(R (R Z6477 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z354,Z3800,Z7770,Z354⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨(R u42 (R u34 Z2141 34) 42),Z5681,(R u42 (R u34 Z2141 34) 42),(R u42 (R u34 Z2141 34) 42)⟩,⟨Z3035,Z6746,Z3035,Z3035⟩⟩,⟨⟨(R Z614 u74 74),Z4081,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),Z5167,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,(R Z5962 u74 74),Z2312,Z2312⟩,⟨Z3211,Z7066,Z3211,Z3211⟩⟩,⟨⟨Z761,Z4584,Z761,Z761⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5314,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6207 u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3397,(R (R Z7247 u74 74) u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z263,Z3649,Z7616,Z263⟩,⟨Z1192,Z4932,Z1192,Z1192⟩,⟨Z2014,Z5582,Z2014,Z2014⟩,⟨Z2840,(R Z6510 u89 89),Z2840,Z2840⟩⟩,⟨⟨Z400,Z3857,Z400,Z400⟩,⟨(R u32 Z1418 32),Z5067,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,Z5724,Z2209,Z2209⟩,⟨Z3078,(R (R Z6827 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z645,Z4172,Z645,Z645⟩,⟨(R u32 Z1580 32),Z5209,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2337,Z6022,Z2337,Z2337⟩,⟨Z3258,(R (R Z7117 u21 21) u85 85),Z3258,Z3258⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4720,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 Z1834 34),Z5381,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u112 Z2478 112),Z6262,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3437,(R Z7290 u74 74),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3503,Z7370,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z984 u81 81) u115 115),Z4779,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1886,Z5445,Z1886,Z1886⟩,⟨(R (R Z2651 u50 50) u51 51),Z6336,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z298,Z3706,(R (R Z7663 u21 21) u85 85),Z298⟩,⟨(R u96 Z1235 96),Z4992,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z5620,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u42 Z2958 42),Z6632,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3879,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1473,Z5118,Z1473,Z1473⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨Z3125,(R (R (R Z6971 u21 21) u85 85) u89 89),Z3125,Z3125⟩⟩,⟨⟨Z677,Z4384,Z677,Z677⟩,⟨(R u32 Z1636 32),Z5253,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2364 48),Z6112,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z185,Z3559,(R (R Z7431 u21 21) u85 85),Z185⟩,⟨Z1024,Z4849,Z1024,Z1024⟩,⟨(R u34 Z1931 34),Z5515,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2775 118),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z335,Z3762,(R (R Z7685 u21 21) u85 85),Z335⟩,⟨(R Z1333 u18 18),Z5016,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u42 Z2084 42),Z5661,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3006,Z6712,Z3006,Z3006⟩⟩,⟨⟨(R Z563 u67 67),Z3993,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5145,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),Z5865,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3179 u54 54),(R Z7050 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z735,Z4516,Z735,Z735⟩,⟨(R u96 Z1654 96),Z5280,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2410 48),(R Z6176 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3359,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3617,(R (R Z7576 u21 21) u85 85),(R u65 Z225 65)⟩,⟨Z1148,Z4912,Z1148,Z1148⟩,⟨Z1992,Z5548,Z1992,Z1992⟩,⟨(R Z2809 u51 51),(R (R Z6482 u21 21) u85 85),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z365,Z3826,Z7781,Z365⟩,⟨Z1403,Z5053,Z1403,Z1403⟩,⟨(R u42 (R u34 Z2154 34) 42),Z5700,(R u42 (R u34 Z2154 34) 42),(R u42 (R u34 Z2154 34) 42)⟩,⟨Z3044,(R (R Z6767 u21 21) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4100,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5182,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2316,(R (R Z5981 u21 21) u85 85),Z2316,Z2316⟩,⟨Z3228,Z7081,Z3228,Z3228⟩⟩,⟨⟨Z767,Z4616,Z767,Z767⟩,⟨(R Z1812 u115 115),Z5337,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2461 48),(R Z6221 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3417,(R Z7263 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3661,(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z270 u2 2)⟩,⟨(R Z1196 u85 85),Z4953,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2019,Z5587,Z2019,Z2019⟩,⟨Z2865,(R Z6526 u89 89),Z2865,Z2865⟩⟩,⟨⟨Z405,Z3861,Z405,Z405⟩,⟨(R u32 Z1425 32),Z5071,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2214,Z5741,Z2214,Z2214⟩,⟨Z3092,Z6863,Z3092,Z3092⟩⟩,⟨⟨Z652,Z4212,Z652,Z652⟩,⟨(R u96 Z1600 96),Z5220,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2341,Z6038,Z2341,Z2341⟩,⟨Z3264,(R Z7122 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4737,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1852,Z5414,Z1852,Z1852⟩,⟨(R u112 Z2482 112),Z6286,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3446,Z7301,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3512,Z7386,Z160⟩,⟨Z989,Z4802,Z989,Z989⟩,⟨(R Z1894 u33 33),Z5462,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2672,Z6348,Z2672,Z2672⟩⟩,⟨⟨Z308,Z3715,(R (R Z7667 u21 21) u85 85),Z308⟩,⟨(R u96 Z1242 96),Z4997,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z5630,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6646,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z3883,Z541,Z541⟩,⟨Z1485,Z5127,Z1485,Z1485⟩,⟨Z2241,Z5806,Z2241,Z2241⟩,⟨Z3134,(R (R Z6976 u21 21) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z692,Z4405,Z692,Z692⟩,⟨(R u32 Z1642 32),Z5260,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R (R Z6124 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,(R Z7182 u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3566,Z7467,(R Z189 u67 67)⟩,⟨(R u82 Z1029 82),Z4860,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1948 u54 54),Z5521,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6461 u21 21) u85 85),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z342,Z3767,(R Z7698 u89 89),Z342⟩,⟨Z1360,Z5023,Z1360,Z1360⟩,⟨Z2125,Z5668,Z2125,Z2125⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6731 u74 74),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z587,Z4012,Z587,Z587⟩,⟨(R u32 Z1530 32),Z5151,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5872,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u54 54),Z7055,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z739,Z4536,Z739,Z739⟩,⟨(R u96 Z1658 96),Z5298,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3632,Z7601,(R u65 Z238 65)⟩,⟨(R Z1169 u21 21),Z4919,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1998,Z5564,Z1998,Z1998⟩,⟨Z2822,(R (R Z6487 u21 21) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z375,Z3830,Z7816,Z375⟩,⟨(R Z1407 u89 89),Z5058,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2192,Z5707,Z2192,Z2192⟩,⟨(R Z3050 u115 115),(R (R Z6806 u21 21) u85 85),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,⟨Z1572,Z5186,Z1572,Z1572⟩,⟨Z2327,Z5996,Z2327,Z2327⟩,⟨Z3236,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3236,Z3236⟩⟩,⟨⟨Z774,Z4633,Z774,Z774⟩,⟨Z1818,Z5362,Z1818,Z1818⟩,⟨(R u48 Z2468 48),(R Z6232 u74 74),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3425,(R Z7271 u74 74),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z281,Z3670,(R (R (R Z7640 u21 21) u85 85) u89 89),Z281⟩,⟨(R Z1200 u85 85),Z4970,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2024,Z5592,Z2024,Z2024⟩,⟨(R u118 Z2870 118),Z6573,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3866,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1432 32),Z5083,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z5745,Z2223,Z2223⟩,⟨Z3101,Z6888,Z3101,Z3101⟩⟩,⟨⟨Z658,Z4221,Z658,Z658⟩,⟨(R u96 Z1604 96),Z5230,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2345,(R (R Z6056 u21 21) u85 85),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7139,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z926 82),Z4745,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1866 u98 98),Z5431,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2487 112),Z6298,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3452,Z7330,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34317 ok34317)
