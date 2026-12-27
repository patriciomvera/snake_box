import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s25426 : Store4 := (node (node (node (node (node (node (lf 1335435) (lf 1135024764781297750) (lf 1335435) (lf 1335435)) (node (lf 103915996881045) (lf 7748542329347709157414) (lf 103915996881045) (lf 103915996881045)) (lf 8389369933) (lf 3522881)) (node (node (lf 1187857) (lf 13288611910) (lf 1187857) (lf 1187857)) (node (lf 8523341883) (lf 9076707919149887209540) (lf 8523341883) (lf 8523341883)) (lf 8389484621) (lf 3277175)) (node (node (lf 86322065875085) (lf 882783596854001678) (lf 86322065875085) (lf 86322065875085)) (lf 50033081294923) (lf 9298262528114529304756) (lf 783715955963707422)) (node (node (lf 128105521160357) (lf 130852219371546) (lf 128105521160357) (lf 128105521160357)) (lf 1744981) (lf 140204310388927) (lf 927848737702264884))) (node (node (node (lf 10403029131) (lf 8043465042451602014224) (lf 10403029131) (lf 10403029131)) (node (lf 16577388711) (lf 108864805060676) (lf 16577388711) (lf 16577388711)) (lf 2900074) (lf 3342667)) (node (node (lf 99516339658901) (lf 90169349013516) (lf 99516339658901) (lf 99516339658901)) (lf 96718788214909369626001440) (lf 69826572574767) (lf 3441023)) (node (node (lf 105014032031887) (lf 9002956941965119864846) (lf 105014032031887) (lf 105014032031887)) (lf 51132458688581) (lf 1117028513516011702) (lf 1134996726899245086)) (node (node (lf 61026049777679) (lf 9076870025646728658970) (lf 61026049777679) (lf 61026049777679)) (lf 134154714382484) (lf 3293453) (lf 954865386523361338))) (node (node (node (lf 112709673787531) (lf 9150296712871999160344) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711622809) (lf 127556905664586) (lf 16711622809) (lf 16711622809)) (lf 15369543845) (lf 3318163)) (node (node (lf 14362787998) (lf 7453151216593801478158) (lf 14362787998) (lf 14362787998)) (lf 178126521434181) (lf 7584161873) (lf 981891930814890000)) (node (node (lf 99517413531813) (lf 7748380189865518874644) (lf 99517413531813) (lf 99517413531813)) (lf 61028197556239) (lf 13946297033705294348346) (lf 810742501865848876)) (node (node (lf 3288719401) (lf 891802890870865956) (lf 3288719401) (lf 3288719401)) (lf 5973401673) (lf 3326235) (lf 1080973872671359048))) (node (node (node (lf 43433863553039) (lf 9371783745845017919518) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107757) (lf 137454926381166) (lf 8389107757) (lf 8389107757)) (lf 136904835670185) (lf 3178861)) (node (node (lf 1270064576834289691) (lf 8781388847497343172622) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 113263121064130) (lf 66528305913909) (lf 756694358065217564)) (node (node (lf 26940786663461) (lf 90170288537626) (lf 26940786663461) (lf 26940786663461)) (lf 5436465225) (lf 139105000128700) (lf 918829992434565166)) (node (node (lf 16174686377) (lf 130853024677926) (lf 16174686377) (lf 16174686377)) (lf 14698569931) (lf 3506473) (lf 1080977171206242382)))) (node (node (node (node (lf 581647) (lf 1144034163059310682) (lf 581647) (lf 581647)) (node (lf 846777897163456660) (lf 9002956955159259398182) (lf 846777897163456660) (lf 846777897163456660)) (lf 1794255) (lf 3260741)) (node (node (lf 10035389090458612408332) (lf 15570108449) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 8523341855) (lf 8781560015069509140550) (lf 8523341855) (lf 8523341855)) (lf 8389533741) (lf 3187075)) (node (node (lf 846763051944411276) (lf 1044913185855258638) (lf 846763051944411276) (lf 846763051944411276)) (lf 1486246156383649867) (lf 69827109511223) (lf 878304192522305566)) (node (node (lf 8560118009301034123428) (lf 891797393312727066) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734814781461) (lf 1056889) (lf 981883685752750132))) (node (node (node (lf 13624369291) (lf 8043492064049366286352) (lf 13624369291) (lf 13624369291)) (node (lf 3825639449) (lf 130855037943876) (lf 3825639449) (lf 3825639449)) (lf 1876131) (lf 3195219)) (node (node (lf 98966516727957) (lf 107761535320076) (lf 98966516727957) (lf 98966516727957)) (lf 1548473) (lf 13503584177088541573166) (lf 734170311808974864)) (node (node (lf 1564831) (lf 9076870019049658892302) (lf 1564831) (lf 1564831)) (lf 44535388872717) (lf 113643749955258445950812216) (lf 837761900606865448)) (node (node (lf 131403519221903) (lf 91270471270436) (lf 131403519221903) (lf 131403519221903)) (lf 1540279456911474758) (lf 3490065) (lf 981891933633462330))) (node (node (node (lf 95118293082253) (lf 9150566928849641881624) (lf 95118293082253) (lf 95118293082253)) (node (lf 11585104751533025091610) (lf 137452510462026) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 66528037642281) (lf 3473761)) (node (node (lf 10330573028833030774804) (lf 9002677718788222386190) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 125908377247941) (lf 16175186096) (lf 734173610880778264)) (node (node (lf 1026915284316102818) (lf 108861583835156) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 13893198023) (lf 139105067032763) (lf 918841537910636588)) (node (node (lf 7583703085) (lf 7453376408669798318116) (lf 7583703085) (lf 7583703085)) (lf 8120901717) (lf 3359007) (lf 927853686511222860))) (node (node (node (lf 43433863667727) (lf 9298113888429124780108) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685107357) (lf 909834881834975282) (lf 12685107357) (lf 12685107357)) (lf 1117024664621220008) (lf 3285391)) (node (node (lf 120407060603019) (lf 7748380186566983991310) (lf 120407060603019) (lf 120407060603019)) (lf 48933166964805) (lf 1675407238955171892) (lf 837759151358033948)) (node (node (lf 10920724719606218145828) (lf 8560027925209495666714) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 7583965257) (lf 69827243729007) (lf 954870335063883822)) (node (node (lf 168229171789875) (lf 909818389160411174) (lf 168229171789875) (lf 168229171789875)) (lf 14698504347) (lf 3162419) (lf 1135020368882270286)))) (node (node (node (node (lf 13490266257) (lf 1135043456478969976) (lf 13490266257) (lf 13490266257)) (node (lf 1098981675319459988) (lf 13288128562) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2089175) (lf 3293511)) (node (node (lf 96766755192972) (lf 16778215457) (lf 96766755192972) (lf 96766755192972)) (node (lf 17114325179) (lf 9224317901636362715206) (lf 17114325179) (lf 17114325179)) (lf 1639378441600843820) (lf 3309947)) (node (node (lf 103364630315148) (lf 1125977980355887118) (lf 103364630315148) (lf 103364630315148)) (lf 120410416439435) (lf 1684415537923153974) (lf 927848736225869854)) (node (node (lf 97318390243469) (lf 7453367395972985421850) (lf 97318390243469) (lf 97318390243469)) (lf 134704470319301) (lf 3318163) (lf 1144013272338382900))) (node (node (node (lf 42333143965709) (lf 7895909108658213191704) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 111063962566726) (lf 12416639145) (lf 12416639145)) (lf 1990851) (lf 3342675)) (node (node (lf 12282224793) (lf 127552744914956) (lf 12282224793) (lf 12282224793)) (lf 1614019) (lf 132507191861423) (lf 774708755769425936)) (node (node (lf 270353) (lf 9224065672569438814228) (lf 270353) (lf 270353)) (lf 13758972100) (lf 136905708437688) (lf 954870334661230632)) (node (node (lf 131404458745999) (lf 108862657576996) (lf 131404458745999) (lf 131404458745999)) (lf 1761491) (lf 3293461) (lf 1144016570873266234))) (node (node (node (lf 774704907479523466) (lf 9150296715071022415900) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 137451705696443) (lf 135254024044626) (lf 137451705696443) (lf 137451705696443)) (lf 1621361844068098088) (lf 3195235)) (node (node (lf 1269787) (lf 7231817309306648477710) (lf 1269787) (lf 1269787)) (lf 1630279) (lf 16846332147) (lf 837759151089598488)) (node (node (lf 30239724216359) (lf 130851816718356) (lf 30239724216359) (lf 30239724216359)) (lf 13893197967) (lf 9298289549712696230074) (lf 981891932693938220)) (node (node (lf 11879702701) (lf 9002956954059747770404) (lf 11879702701) (lf 11879702701)) (lf 1794139) (lf 3490079) (lf 981896882039767116))) (node (node (node (lf 113811198713999) (lf 9932382228) (lf 113811198713999) (lf 113811198713999)) (node (lf 16980091061) (lf 1098987168514752562) (lf 16980091061) (lf 16980091061)) (lf 876619) (lf 3539313)) (node (node (lf 837756402579759242) (lf 108861181181966) (lf 837756402579759242) (lf 837756402579759242)) (lf 12101532535098593321030) (lf 139104933028021) (lf 954852741669879836)) (node (node (lf 11342766245) (lf 7748380193164053757978) (lf 11342766245) (lf 11342766245)) (lf 185823237144659) (lf 14093889002893577404478) (lf 1080959579020197934)) (node (node (lf 33538661834789) (lf 7453367402570055188518) (lf 33538661834789) (lf 33538661834789)) (lf 138003407855771) (lf 3309875) (lf 981901280086278228)))) (node (node (node (node (lf 13423149200) (lf 5829855753602429288464) (lf 13423149200) (lf 13423149200)) (node (lf 12416639143) (lf 15972810802) (lf 12416639143) (lf 12416639143)) (lf 2089119) (lf 3195211)) (node (node (lf 10182981059645553180693) (lf 81373255860236) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 12819226783) (lf 69826572574827) (lf 3506557)) (node (node (lf 10551816850933027127310) (lf 8781559984283183562766) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 8634058124478159274122) (lf 140204444672183) (lf 981874339568369694)) (node (node (lf 96768634421388) (lf 7748524308352129875994) (lf 96768634421388) (lf 96768634421388)) (lf 134154714497220) (lf 3514795) (lf 1080963977066709046))) (node (node (node (lf 1207006484530069517) (lf 6346391613663047041048) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12416622745) (lf 134153707094086) (lf 12416622745) (lf 12416622745)) (lf 15638241477) (lf 3473751)) (node (node (lf 12215107736) (lf 137448349712396) (lf 12215107736) (lf 12215107736)) (lf 1613893) (lf 1080995317913600174) (lf 837759150552727568)) (node (node (lf 29140078370853) (lf 7748371182666264117268) (lf 29140078370853) (lf 29140078370853)) (lf 1695823) (lf 69827377979483) (lf 1080956280485314600)) (node (node (lf 1071961176731410574) (lf 130852890460196) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 1761479) (lf 3522841) (lf 954873083104755784))) (node (node (node (lf 1171471) (lf 9297933718055750565916) (lf 1171471) (lf 1171471)) (node (lf 4094124085) (lf 135255500439656) (lf 4094124085) (lf 4094124085)) (lf 136904835899561) (lf 3342691)) (node (node (lf 50031738740763) (lf 8781343811501069385742) (lf 50031738740763) (lf 50031738740763)) (lf 5839118407) (lf 16846315731) (lf 954870333587488792)) (node (node (lf 95668787273890) (lf 891794094777843732) (lf 95668787273890) (lf 95668787273890)) (lf 131405532684431) (lf 114852675792889672658288700) (lf 810743601377476654)) (node (node (lf 11879686313) (lf 108862791794726) (lf 11879686313) (lf 11879686313)) (lf 67626072694811) (lf 3260709) (lf 954876383787122766))) (node (node (node (lf 927828394321764490) (lf 409633) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 9298010295745849426076) (lf 8781541999571487998020) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16846282987) (lf 3342709)) (node (node (lf 1286173) (lf 130851414065166) (lf 1286173) (lf 1286173)) (lf 15638012103) (lf 9298276040563618513108) (lf 1134996726765027356)) (node (node (lf 12416524455) (lf 108861986488346) (lf 12416524455) (lf 12416524455)) (lf 981902380739748034) (lf 17114816751) (lf 837768497676632116)) (node (node (lf 64324987297813) (lf 9076680881059448520742) (lf 64324987297813) (lf 64324987297813)) (lf 8389369947) (lf 3350935) (lf 1144030864524427348))))) (node (node (node (node (node (lf 1597579) (lf 1144031964036055126) (lf 1597579) (lf 1597579)) (node (lf 134702859460773) (lf 8781559997477323096102) (lf 134702859460773) (lf 134702859460773)) (lf 6241755165) (lf 3547567)) (node (node (lf 10035244966473436872716) (lf 13556596769) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 4228309023) (lf 9224281871739832057924) (lf 4228309023) (lf 4228309023)) (lf 8389484589) (lf 3309943)) (node (node (lf 103914386186389) (lf 891790796242960398) (lf 103914386186389) (lf 103914386186389)) (lf 58829979623499) (lf 9298276040562678857908) (lf 810737553727979550)) (node (node (lf 15637749925) (lf 134150754304026) (lf 15637749925) (lf 15637749925)) (lf 64327403610195) (lf 1148555360443678910) (lf 954862087988478004))) (node (node (node (lf 13624254603) (lf 9150269686876188377104) (lf 13624254603) (lf 13624254603)) (node (lf 1107989974287311014) (lf 111063828348996) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 1925349) (lf 3408207)) (node (node (lf 117108525703317) (lf 91268860657676) (lf 117108525703317) (lf 117108525703317)) (lf 1564861) (lf 62129856700463) (lf 3473791)) (node (node (lf 10671579279) (lf 9224317870850037137422) (lf 10671579279) (lf 10671579279)) (lf 5167996997) (lf 1144050111280234678) (lf 1144003926154002462)) (node (node (lf 11142328850567594819598) (lf 9224443978236673507354) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1761367) (lf 3326221) (lf 954870335869190202))) (node (node (node (lf 95118293049483) (lf 9297870665461944008728) (lf 95118293049483) (lf 95118293049483)) (node (lf 1531963) (lf 130855440597066) (lf 1531963) (lf 1531963)) (lf 1099005867796758692) (lf 3375457)) (node (node (lf 1253401) (lf 7748299121773691174926) (lf 1253401) (lf 1253401)) (lf 178126521466949) (lf 111225898279995991730552880) (lf 1144003925214478352)) (node (node (lf 125906229469349) (lf 9002758786880050085908) (lf 125906229469349) (lf 125906229469349)) (lf 61028197523471) (lf 13946306040904549089338) (lf 837764099630121004)) (node (node (lf 3288719377) (lf 1098968476816916516) (lf 3288719377) (lf 3288719377)) (lf 8120901719) (lf 3375389) (lf 1117002669690388552))) (node (node (node (lf 3154370575) (lf 8043618181331607306286) (lf 3154370575) (lf 3154370575)) (node (lf 8389107741) (lf 135256305746036) (lf 8389107741) (lf 8389107741)) (lf 1117024664621449384) (lf 3244397)) (node (node (lf 87421711769739) (lf 91268994875406) (lf 87421711769739) (lf 87421711769739)) (lf 117661167575234) (lf 68727329169461) (lf 774708756574732316)) (node (node (lf 31338833174565) (lf 7305649328194964455450) (lf 31338833174565) (lf 31338833174565)) (lf 7583965263) (lf 16980590780) (lf 927837191689322542)) (node (node (lf 16174686353) (lf 134151559610406) (lf 16174686353) (lf 16174686353)) (lf 16846119123) (lf 3522857) (lf 1080977173353726030)))) (node (node (node (node (lf 581671) (lf 1117024659922944112) (lf 581671) (lf 581671)) (node (lf 1098981675520925860) (lf 9224317884044176670758) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 2089179) (lf 3293509)) (node (node (lf 9731956877) (lf 15972810785) (lf 9731956877) (lf 9731956877)) (node (lf 12819325111) (lf 9002920943954426413126) (lf 12819325111) (lf 12819325111)) (lf 7583932461) (lf 3219847)) (node (node (lf 86321998758028) (lf 1071934784022134798) (lf 86321998758028) (lf 86321998758028)) (lf 1486246157188956235) (lf 66528440148023) (lf 900809546275553310)) (node (node (lf 1417261) (lf 945840589646479386) (lf 1417261) (lf 1417261)) (lf 64327135158293) (lf 1056881) (lf 981891933230809140))) (node (node (node (lf 909811796654784651) (lf 8043618164838932889616) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 8120639541) (lf 134153572876356) (lf 8120639541) (lf 8120639541)) (lf 1990891) (lf 3227987)) (node (node (lf 116558702772373) (lf 108861046964236) (lf 116558702772373) (lf 116558702772373)) (lf 1548465) (lf 13503521126143666798638) (lf 878285499884830736)) (node (node (lf 270367) (lf 9224443971639603740686) (lf 270367) (lf 270367)) (lf 6241755205) (lf 136905775554793) (lf 900812295390167080)) (node (node (lf 105015105872015) (lf 7453232293481722200100) (lf 105015105872015) (lf 105015105872015)) (lf 1540295949653041234) (lf 3178773) (lf 1080966176089964602))) (node (node (node (lf 112710479126669) (lf 6641539521041959993372) (lf 112710479126669) (lf 112710479126669)) (node (lf 138001394393243) (lf 127557442535506) (lf 138001394393243) (lf 138001394393243)) (lf 62129453998121) (lf 3490145)) (node (node (lf 1253525) (lf 6051225688587089690638) (lf 1253525) (lf 1253525)) (lf 1026932878649893058) (lf 132507124957360) (lf 878288798956634136)) (node (node (lf 1026919682362613922) (lf 111060607123476) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 131405532717255) (lf 140204578857179) (lf 927836092177694764)) (node (node (lf 3288670225) (lf 9002902910864219226148) (lf 3288670225) (lf 3288670225)) (lf 8120901705) (lf 3408159) (lf 954875282128011340))) (node (node (node (lf 87420906365067) (lf 9395511308) (lf 87420906365067) (lf 87420906365067)) (node (lf 16980091067) (lf 909835981346619442) (lf 16980091067) (lf 16980091067)) (lf 1925227) (lf 3457393)) (node (node (lf 120409073885339) (lf 8781397854696597929998) (lf 120409073885339) (lf 120409073885339)) (lf 57729259987013) (lf 139104933028083) (lf 900809546141335580)) (node (node (lf 10920940896786848227366) (lf 9224110711864247484442) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 7583965201) (lf 14093889002893577470062) (lf 963865988708352046)) (node (node (lf 168229171806259) (lf 945847186716246054) (lf 168229171806259) (lf 168229171806259)) (lf 16846119067) (lf 3195187) (lf 1144027565989544014)))) (node (node (node (node (lf 13490266265) (lf 1144050655733727352) (lf 13490266265) (lf 13490266265)) (node (lf 1499191) (lf 13556596786) (lf 1499191) (lf 1499191)) (lf 1761439) (lf 3457353)) (node (node (lf 1220629) (lf 108856349179937) (lf 1220629) (lf 1220629)) (lf 12819292335) (lf 1639371844128178220) (lf 3391869)) (node (node (lf 1302559) (lf 7453367389375915655182) (lf 1302559) (lf 1302559)) (lf 8634058124478226456770) (lf 1684412239320891446) (lf 954852741804097566)) (node (node (lf 103915460010125) (lf 7748515301152875118618) (lf 103915460010125) (lf 103915460010125)) (lf 117112149942421) (lf 3350935) (lf 837769597188259894))) (node (node (node (lf 42334217707533) (lf 8043483061248158040088) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 115462009143366) (lf 12416639129) (lf 12416639129)) (lf 1990819) (lf 3391829)) (node (node (lf 14429708441) (lf 130851279847436) (lf 14429708441) (lf 14429708441)) (lf 1630403) (lf 140203773255855) (lf 783715955024183312)) (node (node (lf 1351843) (lf 90169885884436) (lf 1351843) (lf 1351843)) (lf 13758972044) (lf 136905708339384) (lf 963862690173468712)) (node (node (lf 855780697969049742) (lf 111061680865316) (lf 855780697969049742) (lf 855780697969049742)) (lf 135804116164807) (lf 3326229) (lf 918844286085726280))) (node (node (node (lf 918820095555379338) (lf 9297870667660967264284) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 137451571470490) (lf 137453047332946) (lf 137451571470490) (lf 137451571470490)) (lf 1621357445551554600) (lf 3228003)) (node (node (lf 32437673631771) (lf 7305604285601620901902) (lf 32437673631771) (lf 32437673631771)) (lf 47834058006599) (lf 16443662547) (lf 878304192119652376)) (node (node (lf 3691323431) (lf 134150351650836) (lf 3691323431) (lf 3691323431)) (lf 131405532717199) (lf 9372076526007534436538) (lf 1080958479508570156)) (node (node (lf 11879702697) (lf 9224317882944665042980) (lf 11879702697) (lf 11879702697)) (lf 51133398278219) (lf 3522847) (lf 1080976071694614604))) (node (node (node (lf 96217938911371) (lf 10335035418) (lf 96217938911371) (lf 96217938911371)) (node (lf 12684992669) (lf 1071967769371164722) (lf 12684992669) (lf 12684992669)) (lf 8255299691) (lf 3178869)) (node (node (lf 981871590655615114) (lf 111060204470286) (lf 981871590655615114) (lf 981871590655615114)) (lf 12101532535098593321028) (lf 136905641205973) (lf 963859940924637212)) (node (node (lf 128104447402149) (lf 9224119719063502241818) (lf 128104447402149) (lf 128104447402149)) (lf 185823505580115) (lf 14093889002893308969022) (lf 1116988376039227438)) (node (node (lf 29140480991253) (lf 7748515307749944885286) (lf 29140480991253) (lf 29140480991253)) (lf 1126020317460381850) (lf 3326259) (lf 1117009266760155220)))) (node (node (node (node (lf 13423149208) (lf 6641512492847125954576) (lf 13423149208) (lf 13423149208)) (node (lf 16577405111) (lf 16375513138) (lf 16577405111) (lf 16577405111)) (lf 1144034166482518174) (lf 3244363)) (node (node (lf 1243039680132481045) (lf 7231790286609372577804) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 17114325167) (lf 62129856929871) (lf 3359103)) (node (node (lf 1288063580436160526) (lf 9224281842053018107918) (lf 1288063580436160526) (lf 1288063580436160526)) (lf 1679437) (lf 136905775308983) (lf 981891931754414110)) (node (node (lf 103365905588364) (lf 9224263834251578359834) (lf 103365905588364) (lf 103365905588364)) (lf 117112082825364) (lf 3547567) (lf 1144014371850010678))) (node (node (node (lf 1207006484530167821) (lf 6641539518842936737816) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16711622837) (lf 135253218738246) (lf 16711622837) (lf 16711622837)) (lf 15638241445) (lf 3490135)) (node (node (lf 14362591384) (lf 9002893890470824935436) (lf 14362591384) (lf 14362591384)) (lf 46734412161093) (lf 1144045712696787118) (lf 927831143100301328)) (node (node (lf 160531650773029) (lf 9002749779680795328532) (lf 160531650773029) (lf 160531650773029)) (lf 44535523139655) (lf 69827377979451) (lf 1116985077504344104)) (node (node (lf 1071961176664227982) (lf 134151425392676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 2023639) (lf 3244315) (lf 963880282359513160))) (node (node (node (lf 5301739535) (lf 7822338307344378200092) (lf 5301739535) (lf 5301739535)) (node (lf 4094124077) (lf 137454523727976) (lf 4094124077) (lf 4094124077)) (lf 136905372803273) (lf 3178857)) (node (node (lf 1270046982769180699) (lf 9076491716680959082510) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 1468220762757857351) (lf 2007157) (lf 1116982327987077144)) (node (node (lf 100066833784994) (lf 7453367392674450538516) (lf 100066833784994) (lf 100066833784994)) (lf 16040714383) (lf 139105067245757) (lf 819750800632234030)) (node (node (lf 11879686289) (lf 111061815083046) (lf 11879686289) (lf 11879686289)) (lf 67626072629275) (lf 3309861) (lf 963883580894396494))) (node (node (node (lf 927837190414786698) (lf 13153894433) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1564735) (lf 7748542345840383574084) (lf 1564735) (lf 1564735)) (lf 16040943819) (lf 3162487)) (node (node (lf 15944730714125) (lf 134149948997646) (lf 15944730714125) (lf 15944730714125)) (lf 15638012101) (lf 9298276040563618513076) (lf 1144003926019784732)) (node (node (lf 15637749927) (lf 111061009776666) (lf 15637749927) (lf 15637749927)) (lf 1089988771796639938) (lf 140204578824383) (lf 900818892459933748)) (node (node (lf 101716973625493) (lf 7453376409769309945894) (lf 101716973625493) (lf 101716973625493)) (lf 6241820749) (lf 3375425) (lf 1144030866671910996))))) (node (node (node (node (node (lf 13020446858) (lf 1117012565295038554) (lf 13020446858) (lf 13020446858)) (node (lf 134702859460757) (lf 9002920926362240368678) (lf 134702859460757) (lf 134702859460757)) (lf 8389369885) (lf 3178821)) (node (node (lf 82209907429036952849072140) (lf 13557047370) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228243487) (lf 9224317900536851087428) (lf 4228243487) (lf 4228243487)) (lf 7181279277) (lf 3424633)) (node (node (lf 103914386186381) (lf 909805195020877838) (lf 103914386186381) (lf 103914386186381)) (lf 58829979639883) (lf 2023543) (lf 819744752982736926)) (node (node (lf 15637815465) (lf 135250265948186) (lf 15637815465) (lf 15637815465)) (lf 64327672045651) (lf 1056895) (lf 954870335466537012))) (node (node (node (lf 10403045515) (lf 5829873768000938803216) (lf 10403045515) (lf 10403045515)) (node (lf 1515577) (lf 115461874925636) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3457359)) (node (node (lf 117110136316053) (lf 8781397853597086302220) (lf 117110136316053) (lf 117110136316053)) (lf 1564857) (lf 69826438094895) (lf 3506559)) (node (node (lf 12819095695) (lf 8781695092272004923406) (lf 12819095695) (lf 12819095695)) (lf 42336231399437) (lf 2039929) (lf 774711505823563816)) (node (node (lf 97318524477583) (lf 9076897047244492931098) (lf 97318524477583) (lf 97318524477583)) (lf 65426781003847) (lf 3375377) (lf 963872585778118714))) (node (node (node (lf 112710479093899) (lf 7895981166252251250712) (lf 112710479093899) (lf 112710479093899)) (node (lf 67624059232307) (lf 134153975529546) (lf 67624059232307) (lf 67624059232307)) (lf 1908841) (lf 3408225)) (node (node (lf 10330573028833030774804) (lf 8559955861018387841038) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 117111747322053) (lf 132507192074417) (lf 734172511369134104)) (node (node (lf 125906229502117) (lf 9932521492) (lf 125906229502117) (lf 125906229502117)) (lf 12322920481182758551566) (lf 140204713140443) (lf 900814494413422636)) (node (node (lf 7583703087) (lf 7748515306650433257508) (lf 7583703087) (lf 7583703087)) (lf 5973401625) (lf 3391773) (lf 1135017068199903304))) (node (node (node (lf 5301854223) (lf 8855419042361449857082) (lf 5301854223) (lf 5301854223)) (node (lf 12685107381) (lf 137455329034356) (lf 12685107381) (lf 12685107381)) (lf 1080992018976014504) (lf 3211631)) (node (node (lf 102815008792731) (lf 7305658328797149446158) (lf 102815008792731) (lf 102815008792731)) (lf 117661570228418) (lf 1675407239156768852) (lf 783715955829489692)) (node (node (lf 57727112241189) (lf 7453223280784909303834) (lf 57727112241189) (lf 57727112241189)) (lf 5436465169) (lf 16980541628) (lf 927848737299611694)) (node (node (lf 1378133375436881971) (lf 135251071254566) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14698569883) (lf 3506477) (lf 1117005968225271886)))) (node (node (node (node (lf 11342651537) (lf 1135039058432458864) (lf 11342651537) (lf 11342651537)) (node (lf 1098981675520925844) (lf 9224416963235979001894) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1794207) (lf 3342661)) (node (node (lf 11879456911) (lf 16375513121) (lf 11879456911) (lf 11879456911)) (node (lf 12819325103) (lf 9076707920249398837318) (lf 12819325103) (lf 12819325103)) (lf 8389238829) (lf 3244411)) (node (node (lf 103364630364308) (lf 1098956382189010958) (lf 103364630364308) (lf 103364630364308)) (lf 1486246157188972619) (lf 69826975031351) (lf 918823944785068062)) (node (node (lf 3020201997) (lf 1098962979258777626) (lf 3020201997) (lf 3020201997)) (lf 64327135043605) (lf 3187075) (lf 1116991674574110772))) (node (node (node (lf 1155085) (lf 5829873772398985314328) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 135253084520516) (lf 8120639513) (lf 8120639513)) (lf 1925315) (lf 3277139)) (node (node (lf 116560313385109) (lf 111060070252556) (lf 116560313385109) (lf 116560313385109)) (lf 1515697) (lf 13503584176538449985582) (lf 734173610343907344)) (node (node (lf 270365) (lf 84672327663636) (lf 270365) (lf 270365)) (lf 5167947789) (lf 136905641238713) (lf 918826693899681832)) (node (node (lf 131404458746023) (lf 11006263332) (lf 131404458746023) (lf 131404458746023)) (lf 1540295949653041222) (lf 3227925) (lf 1116994973108994106))) (node (node (node (lf 112711552868493) (lf 6862900449926877265948) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001528610971) (lf 130855977467986) (lf 138001528610971) (lf 138001528610971)) (lf 66527500509225) (lf 3514795)) (node (node (lf 1515673) (lf 6125012664882062114830) (lf 1515673) (lf 1515673)) (lf 1026937276696404162) (lf 16175136944) (lf 783715955561054232)) (node (node (lf 1026919682631049378) (lf 115458653700116) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 113813078204559) (lf 9372081034555501134042) (lf 954870334929666092)) (node (node (lf 7583703081) (lf 7748542328248197529636) (lf 7583703081) (lf 7583703081)) (lf 5973286937) (lf 3440927) (lf 963882481382768716))) (node (node (node (lf 96216999387275) (lf 738668412871671822) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058221) (lf 945864778902454322) (lf 12685058221) (lf 12685058221)) (lf 909419) (lf 3482023)) (node (node (lf 102815008776331) (lf 9529868302) (lf 102815008776331) (lf 102815008776331)) (lf 57729796874311) (lf 139104933028069) (lf 918823944650850332)) (node (node (lf 97318121824421) (lf 91269800181786) (lf 97318121824421) (lf 97318121824421)) (lf 1728595) (lf 115457138711704186634747966) (lf 981880387217866798)) (node (node (lf 1482805) (lf 1125991174495420454) (lf 1482805) (lf 1482805)) (lf 138003407855819) (lf 3227955) (lf 963886879429279828)))) (node (node (node (node (lf 11275534480) (lf 1144052854756982908) (lf 11275534480) (lf 11275534480)) (node (lf 34638307680295) (lf 14093533234) (lf 34638307680295) (lf 34638307680295)) (lf 2089167) (lf 3539273)) (node (node (lf 1243022086335823893) (lf 108860308766770) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 12819292319) (lf 1639378441197944876) (lf 3416479)) (node (node (lf 1288047087694594062) (lf 8781541969884674048014) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 8634004080183119200394) (lf 1684415537855774774) (lf 954870333990141982)) (node (node (lf 846773498580074636) (lf 9224254827052323602458) (lf 846773498580074636) (lf 846773498580074636)) (lf 134704470319253) (lf 3449251) (lf 927841589735833654))) (node (node (node (lf 1206988891270283277) (lf 9297861658262689251352) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 16711622839) (lf 127556637229126) (lf 16711622839) (lf 16711622839)) (lf 1089999767986520226) (lf 3359063)) (node (node (lf 14429905049) (lf 134149814779916) (lf 14429905049) (lf 14429905049)) (lf 1663171) (lf 1144046262788374734) (lf 810737552788455440)) (node (node (lf 1368227) (lf 7231862348601457147924) (lf 1368227) (lf 1368227)) (lf 112713499443340) (lf 136905574121656) (lf 981877088682983464)) (node (node (lf 1071961176731410598) (lf 115459727441956) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 14430134471) (lf 3424537) (lf 918844288233209928))) (node (node (node (lf 918828891648401546) (lf 9297915703657241051164) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 137451705688218) (lf 130857453863016) (lf 137451705688218) (lf 137451705688218)) (lf 1621361843598065704) (lf 3260771)) (node (node (lf 50029859676187) (lf 7748326143371455447054) (lf 50029859676187) (lf 50029859676187)) (lf 5302198343) (lf 16846348531) (lf 918823944382414872)) (node (node (lf 100617059377319) (lf 135249863294996) (lf 100617059377319) (lf 100617059377319)) (lf 16040714439) (lf 2072701) (lf 1135001675037114412)) (node (node (lf 11879702673) (lf 11140481062) (lf 11879702673) (lf 11879702673)) (lf 67626072694859) (lf 3178789) (lf 1135019267223158860))) (node (node (node (lf 113811198697611) (lf 11006148641) (lf 113811198697611) (lf 113811198697611)) (node (lf 16980091053) (lf 1098989367538040882) (lf 16980091053) (lf 16980091053)) (lf 7449960523) (lf 3277173)) (node (node (lf 981886983818403978) (lf 115458251046926) (lf 981886983818403978) (lf 981886983818403978)) (lf 128106595147973) (lf 136905641074869) (lf 981891931620196380)) (node (node (lf 11879653543) (lf 10335174682) (lf 11879653543) (lf 11879653543)) (lf 185823505596499) (lf 140204578889967) (lf 1135002774548742190)) (node (node (lf 64324987412517) (lf 8560172046994641551398) (lf 64324987412517) (lf 64324987412517)) (lf 6241869909) (lf 3359035) (lf 1117009268907638868)))) (node (node (node (node (lf 109962438312080) (lf 7822104113566684741648) (lf 109962438312080) (lf 109962438312080)) (node (lf 12819292327) (lf 16509747250) (lf 12819292327) (lf 12819292327)) (lf 761945) (lf 3260747)) (node (node (lf 1243039680132513813) (lf 6051225687487578062860) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 17114325151) (lf 62129856929839) (lf 3383707)) (node (node (lf 10671579279) (lf 8560235084195285319694) (lf 10671579279) (lf 10671579279)) (lf 44535388921925) (lf 1144050661371822294) (lf 1080953531370700830)) (node (node (lf 103365704188044) (lf 8560235090792355086362) (lf 103365704188044) (lf 103365704188044)) (lf 134154714497172) (lf 3178765) (lf 900822190994817082))) (node (node (node (lf 86321394720907) (lf 6862900447727854010392) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416524441) (lf 137452242026566) (lf 12416524441) (lf 12416524441)) (lf 16443547845) (lf 3391835)) (node (node (lf 14362787992) (lf 81373390077966) (lf 14362787992) (lf 14362787992)) (lf 1459212463857270853) (lf 1974385) (lf 927848735286345744)) (node (node (lf 160532187643941) (lf 91269397528596) (lf 160532187643941) (lf 160532187643941)) (lf 61028197556295) (lf 68727731871803) (lf 1144006675268616232)) (node (node (lf 1450033) (lf 135250937036836) (lf 1450033) (lf 1450033)) (lf 16577650887) (lf 3277083) (lf 981894680869027912))) (node (node (node (lf 25840603766799) (lf 9298077833243826683932) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124061) (lf 134156391448686) (lf 4094124061) (lf 4094124061)) (lf 136905372803241) (lf 3211625)) (node (node (lf 1270064574955225115) (lf 9224065669270903930894) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 118211393167559) (lf 68727597867093) (lf 1144003925751349272)) (node (node (lf 100067236438178) (lf 9002902902068126203924) (lf 100067236438178) (lf 100067236438178)) (lf 1071970524325265550) (lf 16980590836) (lf 837765199141748782)) (node (node (lf 16174686381) (lf 115459861659686) (lf 16174686381) (lf 16174686381)) (lf 12765696388745191374874) (lf 3326245) (lf 981897979403911246))) (node (node (node (lf 927837191354318991) (lf 13154394180) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4228341807) (lf 8560199085085080240196) (lf 4228341807) (lf 4228341807)) (lf 16846250187) (lf 3211639)) (node (node (lf 85837127663781805736280084) (lf 135249460641806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 127556839325892) (lf 9298276040563618382004) (lf 756694358199435294)) (node (node (lf 11879653541) (lf 115459056353306) (lf 11879653541) (lf 11879653541)) (lf 1089990970819895490) (lf 17114816703) (lf 918833290969448500)) (node (node (lf 134702591025317) (lf 7748524314949199642662) (lf 134702591025317) (lf 134702591025317)) (lf 8389369941) (lf 3440961) (lf 981902377450422358))))) (node (node (node (node (node (lf 319503) (lf 1135026963804553306) (lf 319503) (lf 319503)) (node (lf 134702322458773) (lf 9224281855247157641254) (lf 134702322458773) (lf 134702322458773)) (lf 1794263) (lf 3227973)) (node (node (lf 10035389090458612408334) (lf 14093533217) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 8523341871) (lf 7748542346939895201862) (lf 8523341871) (lf 8523341871)) (lf 8389533773) (lf 3449251)) (node (node (lf 103914386137229) (lf 945833992576712718) (lf 103914386137229) (lf 103914386137229)) (lf 12175328519692063703115) (lf 69827109511255) (lf 837759151492251678)) (node (node (lf 15637881001) (lf 137449289236506) (lf 15637881001) (lf 15637881001)) (lf 64327135158341) (lf 1056893) (lf 963869287243235380))) (node (node (node (lf 13624270987) (lf 7895918111459421437968) (lf 13624270987) (lf 13624270987)) (node (lf 3825639465) (lf 127556503011396) (lf 3825639465) (lf 3825639465)) (lf 1876163) (lf 3162451)) (node (node (lf 117110136348821) (lf 9395650572) (lf 117110136348821) (lf 117110136348821)) (lf 1564849) (lf 13503584177088541573198) (lf 3539327)) (node (node (lf 1302671) (lf 9003083042754686468110) (lf 1302671) (lf 1302671)) (lf 5167996941) (lf 66528440393833) (lf 783718705078321192)) (node (node (lf 131403519221927) (lf 9224480007033692536858) (lf 131403519221927) (lf 131403519221927)) (lf 12618104419557713788998) (lf 3457297) (lf 981886984287633466))) (node (node (node (lf 112711552835723) (lf 9150548914451132366872) (lf 112711552835723) (lf 112711552835723)) (node (lf 67623924949019) (lf 135253487173706) (lf 67623924949019) (lf 67623924949019)) (lf 66528037642313) (lf 3440993)) (node (node (lf 1261056277933719577) (lf 8781316789903305113614) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 125908377215173) (lf 16175186152) (lf 878287699444989976)) (node (node (lf 810742502202319010) (lf 107762072190996) (lf 810742502202319010) (lf 810742502202319010)) (lf 12322920481182758518798) (lf 140204713140411) (lf 918828892922937388)) (node (node (lf 3288703017) (lf 9002893903664964468772) (lf 3288703017) (lf 3288703017)) (lf 5973385289) (lf 3490077) (lf 1144024267454660680))) (node (node (node (lf 5301985295) (lf 9371927876426256826426) (lf 5301985295) (lf 5301985295)) (node (lf 12685107373) (lf 137455463252086) (lf 12685107373) (lf 12685107373)) (lf 1117020815994978472) (lf 3244399)) (node (node (lf 102814874558603) (lf 7453232281387094294542) (lf 102814874558603) (lf 102814874558603)) (lf 1646665) (lf 1675405039931916340) (lf 810737553593761820)) (node (node (lf 57727649128487) (lf 7748371185964799000602) (lf 57727649128487) (lf 57727649128487)) (lf 5436448841) (lf 2089087) (lf 954858789453594670)) (node (node (lf 168228903354419) (lf 137450094542886) (lf 168228903354419) (lf 168228903354419)) (lf 16846119115) (lf 3506479) (lf 1135020366734786638)))) (node (node (node (node (lf 13490135185) (lf 1144046257687216240) (lf 13490135185) (lf 13490135185)) (node (lf 1098979476296204436) (lf 13153894450) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1761487) (lf 3211591)) (node (node (lf 11879456909) (lf 16509747233) (lf 11879456909) (lf 11879456909)) (node (lf 12819325087) (lf 9224281872839343685702) (lf 12819325087) (lf 12819325087)) (lf 1639378441600843852) (lf 3277179)) (node (node (lf 103364630364300) (lf 1107963581577969678) (lf 103364630364300) (lf 103364630364300)) (lf 120410416455883) (lf 1684415537923154006) (lf 927831144039825438)) (node (node (lf 11068316686594672459788) (lf 1125984577425653786) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 102762974726248130400518164) (lf 3252619) (lf 1135006073083625524))) (node (node (node (lf 24740957921293) (lf 6862891440528599253016) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 137452107808836) (lf 12416639157) (lf 12416639157)) (lf 1925283) (lf 3293523)) (node (node (lf 116560313417877) (lf 115458116829196) (lf 116560313417877) (lf 116560313417877)) (lf 104466222612656) (lf 140203907735727) (lf 756694357259911184)) (node (node (lf 270361) (lf 7305604288900155785236) (lf 270361) (lf 270361)) (lf 112713566560397) (lf 1121531563521933496) (lf 927833893154439208)) (node (node (lf 131403384938639) (lf 107763145932836) (lf 131403384938639) (lf 131403384938639)) (lf 14430134471) (lf 3277077) (lf 1135009371618508858))) (node (node (node (lf 112711552966797) (lf 7379409283991684235292) (lf 112711552966797) (lf 112711552966797)) (node (lf 104466222637210) (lf 134154512400466) (lf 104466222637210) (lf 104466222637210)) (lf 1621361844068098120) (lf 3162467)) (node (node (lf 12416393365) (lf 84671925010446) (lf 12416393365) (lf 12416393365)) (lf 1026937276964839618) (lf 16577896691) (lf 810737553325326360)) (node (node (lf 1368103) (lf 127553281785876) (lf 1368103) (lf 1368103)) (lf 16040714443) (lf 9372081034555501134010) (lf 963864889196724268)) (node (node (lf 7583703057) (lf 9224281854147646013476) (lf 7583703057) (lf 7583703057)) (lf 8120901657) (lf 3473695) (lf 981896879892283468))) (node (node (node (lf 113809185431691) (lf 9529729038) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058205) (lf 1071965570347876402) (lf 12685058205) (lf 12685058205)) (lf 1007723) (lf 3506545)) (node (node (lf 120407194820747) (lf 107761669537806) (lf 120407194820747) (lf 120407194820747)) (lf 57730333745223) (lf 139104933028053) (lf 927831143905607708)) (node (node (lf 101716168335525) (lf 7453232287984164061210) (lf 101716168335525) (lf 101716168335525)) (lf 50033618231379) (lf 14093889002893577470014) (lf 981891932828155950)) (node (node (lf 31339638579237) (lf 7305793449980110340134) (lf 31339638579237) (lf 31339638579237)) (lf 120410684874907) (lf 3277107) (lf 981901277938794580)))) (node (node (node (node (lf 13423018128) (lf 5756068777307456864272) (lf 13423018128) (lf 13423018128)) (node (lf 65424633258023) (lf 15570108466) (lf 65424633258023) (lf 65424633258023)) (lf 1695903) (lf 3162443)) (node (node (lf 1243039678521868309) (lf 78074720927756) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 17114325175) (lf 1957999) (lf 3441021)) (node (node (lf 1288063580436160538) (lf 7748542316153569624078) (lf 1288063580436160538) (lf 1288063580436160538)) (lf 8634058123378647646346) (lf 140204444672215) (lf 963859941058854942)) (node (node (lf 103365905588388) (lf 7453376403172240179226) (lf 103365905588388) (lf 103365905588388)) (lf 134704470204565) (lf 3482023) (lf 963870386754863158))) (node (node (node (lf 1207006483456327693) (lf 6198817661073102192664) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 12416622761) (lf 130855172161606) (lf 12416622761) (lf 12416622761)) (lf 16443580645) (lf 3424599)) (node (node (lf 14429905055) (lf 135249326424076) (lf 14429905055) (lf 14429905055)) (lf 1728707) (lf 1144046262788374702) (lf 819744752043212816)) (node (node (lf 1351717) (lf 7305649324896429572116) (lf 1351717) (lf 1351717)) (lf 13758922892) (lf 2056315) (lf 981891932425502760)) (node (node (lf 1071953480082833550) (lf 127554355527716) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 16577650899) (lf 3490073) (lf 927851487487967304))) (node (node (node (lf 918828892453707914) (lf 6641602571436743295004) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1548349) (lf 134155988795496) (lf 1548349) (lf 1548349)) (lf 136905372803301) (lf 3309923)) (node (node (lf 50031738724379) (lf 8559982882616152113166) (lf 50031738724379) (lf 50031738724379)) (lf 5839069255) (lf 16577880275) (lf 927848735823216664)) (node (node (lf 819750800968704162) (lf 137448886583316) (lf 819750800968704162) (lf 819750800968704162)) (lf 13893165199) (lf 8389615733) (lf 1144008874291871788)) (node (node (lf 16174686383) (lf 107763280150566) (lf 16174686383) (lf 16174686383)) (lf 50033349713947) (lf 3227941) (lf 1144026466477916236))) (node (node (node (lf 783713206245908618) (lf 11140382753) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16980091037) (lf 7748524331441874059332) (lf 16980091037) (lf 16980091037)) (lf 8255266891) (lf 3309941)) (node (node (lf 981886983952621706) (lf 127552879132686) (lf 981886983952621706) (lf 981886983952621706)) (lf 13490512069) (lf 139104664330421) (lf 1116982328255512604)) (node (node (lf 128104984289447) (lf 107762474844186) (lf 128104984289447) (lf 128104984289447)) (lf 120410953392339) (lf 17114816759) (lf 1144009973803499566)) (node (node (lf 64324987412501) (lf 9002893904764476096550) (lf 64324987412501) (lf 64324987412501)) (lf 6241869901) (lf 3506491) (lf 1135023665269669972)))) (node (node (node (node (lf 9597722763) (lf 7895891089861657165840) (lf 9597722763) (lf 9597722763)) (node (lf 16577454263) (lf 16778215474) (lf 16577454263) (lf 16577454263)) (lf 12987084339227268874272) (lf 3293515)) (node (node (lf 10182981059645553180693) (lf 84671790792716) (lf 10182981059645553180693) (lf 10182981059645553180693)) (lf 1056831) (lf 69826572574799) (lf 3408255)) (node (node (lf 1302683) (lf 8781596013080202592270) (lf 1302683) (lf 1302683)) (lf 5436448843) (lf 1144050661371822262) (lf 1116982328389730334)) (node (node (lf 1433647) (lf 9076843004048964386842) (lf 1433647) (lf 1433647)) (lf 1098995421161226388) (lf 3244301) (lf 927843788759089210))) (node (node (node (lf 95117487743115) (lf 8043492068447412797464) (lf 95117487743115) (lf 95117487743115)) (node (lf 16711622825) (lf 115462277578826) (lf 16711622825) (lf 16711622825)) (lf 16443547813) (lf 3440987)) (node (node (lf 117659959279768) (lf 666610813532012558) (lf 117659959279768) (lf 117659959279768)) (lf 178125984563269) (lf 7584211049) (lf 954852740864573456)) (node (node (lf 160532187676709) (lf 7231871355800711905300) (lf 160532187676709) (lf 160532187676709)) (lf 43435743043599) (lf 13946306041455445885018) (lf 783720904101576748)) (node (node (lf 3288719405) (lf 137449960325156) (lf 3288719405) (lf 3288719405)) (lf 5973401685) (lf 3293467) (lf 981894683016511560))) (node (node (node (lf 43432789811215) (lf 9298113862040845713436) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094074925) (lf 135255903092846) (lf 4094074925) (lf 4094074925)) (lf 132506789159081) (lf 3309929)) (node (node (lf 1270064576834273307) (lf 90169483231246) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 963883583378350274) (lf 68727597867061) (lf 734173611149213724)) (node (node (lf 1384489) (lf 9002920916466635718676) (lf 1384489) (lf 1384489)) (lf 5436465229) (lf 139105000128700) (lf 900815593925050414)) (node (node (lf 11879653521) (lf 127554489745446) (lf 11879653521) (lf 11879653521)) (lf 12765696388745191309338) (lf 3424553) (lf 981897981551394894))) (node (node (node (lf 927837191354310794) (lf 13288128545) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4228341791) (lf 8781560013969997512772) (lf 4228341791) (lf 4228341791)) (lf 137454927306954) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 137448483930126) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1663051) (lf 9150688575524852891828) (lf 774708756708950046)) (node (node (lf 12416524453) (lf 127553684439066) (lf 12416524453) (lf 12416524453)) (lf 1089990970954113218) (lf 17114783983) (lf 927840490224205876)) (node (node (lf 134702591025301) (lf 8781541983078813581350) (lf 134702591025301) (lf 134702591025301)) (lf 6241820701) (lf 3506497) (lf 1117010366271782998))))))
set_option maxRecDepth 524288 in
private def p25426 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc321e6c3d706e903261e680c88b8b04b42e240c5825e031207ec12d01f903fe09680fe8adf16142b745718b0a15c22b5c5850ad515b62c2856c810704c404145298b1214a2044c131011102160988084818f04bc06345598b0e15622fcc64d0c75174632685d08be717e42f945c18bf217022d9c5f90b65168e2fc85a28b7f19042df45b18c8216c22d0c6410b41189633686248c6f1a1c31b463d8d2a18f232ec6690ce916f633485bc8b5f19a42d7465b8cfe198a2cfc67f0b3d195e345865c8c931a2433946478d12196a210c6570841107e324841e8c8b191c20f46438c8a107a2ffc643083d0a862ff82a096bb0ac455141158256045208bc12b022d04660958118810f04c4043411b8256046a595c13316552c661588b18828308dc0a042cb85620b2a18ac2b506290b3e15882ce86f70adc1bd4379856e0de2549c58b15250b8e15982e285c30acc170437d856e0df21bfc2b706fd0c4e15a831286330ad418c4159826a056218bc2b5062d056e09a815a82bb04d40ae4157826a055a0a4c1330291052e099814a828f04cc0a3414d82660532325c2b116b9180e139864a8bfb05ac15085fd0bbf1a1c2ef45fb8bf60a82300c2a10c0618025c4c11d00f11a3600f808b00a9194e1e88b9e85cb0acc1ac82e48c5f108455d86570ca6190433f862f0d1a2e241ba4b8d804a2e3255ac3a507aa2a6e1868667961e0dd2332c4211536199a0ddc1a113b106de0db82a7037519461918ac0895b11cc256460f8c1e1a2c3288ab48bab175409d44ab88421944345866509552e7e08e8b40968b149c28946398c4a19b431c46818cd21a02347c6690d1d2ade23a8ab6959b2b340f445d588422d142ea4b9d87a20dd25cdc67f0ccd2e5e2398569172d2e6623b83db06192e5e2a1858f8b1e1a325cac3d9171d2c162a18b0506e92e4e08e80c097230e945c7c65506e912b62b484ac971b047403f4b8b8d16199232cc65908412e2628685428c2b0bac15f45b987b60bc623b8ab28193032417886150b712e1e0ed8090819f033c0564b8584ee158a261c58b0985158627b8560970708ec27885309703076c0cd4b5d88722d722d3c45b08ba00621e2c41f0b4e046a062c3c5018925660fa81f912b119be26982b7072a0df230ac6030c2916a6337864d0b512dfe21b843495ff10fc57f4b7585662dd25bec1330009171e32685c696f7133c21a4b7985ee006a5bbc43d08692dd617b82ca953b0acc21a45d38566134c54e459b8b36174a166c2b305ee0b325b9c2f7002d2dc622082cc96df0a8406385fd0b6b1a1c2da4b6d8bfa0a822dbc64d0b6d1a7601380048b4f172432145978b2e169a2e4c69d0b912dae2f5867d8d1619f25b4c17116bd2d9e1b88b6595be079a5b1c43f09f52d8606580bc85af0b5c1604b5385622d4a5a4cb4905812d7e099843f02952d4e1cb8b5296bb0bec1654b5b85862d665a4813c96af00840024b558c0a0b0a327c64f08412afe2108abf061119ae15f8b490275184e2cb866a807f00fc00245038cda184a27ec503084a13f22f1c59b0bc52d4e21e82ce96a3008c0024047808e0012349c6950d252d365a682c2969f10842c6864e969b18345a5c593027d2d262ed860b8c82182a5a3c2bf0c0b10843028b458d12193a5a1c0cb01712d0601280f6967f0ed459a4b3d804a001259dc1f9027d2ce6074810e966f117429a4b3585660b922e2c5c501fd039e07380049663107c598856e9667107c2b98b318d36190a597c269165b0a2c1574a95855a0a9454a4b2b8876052a594c1d1033512ae25f84aa964f0ac416649d393a60a82592c2b300092c8e01080508d0b135428e45958b2a1a122e2c41f0b8a1a54322464b809e043a319c6950c6516662cc864b083d274e2fd869b8d3a1a6a4e7c9d307ae273a590c24710792c7e0708b1d8c5616ee33f85ba9637091c5074b1988720b3258bc4610a692c5642184df10812c4e26a843482830504136820a96230a2c1274b0785622c1a587c61b0c552c362ba85228beb1a742fa4b0b88f210d216fc2b305bd15ce2c2857296131a542e24b0787260df2582c62b160719fc3464b01887e10d231ac69d0c69164631784e90b2219da330c6890cc12bfe103814c95fb194421046118c82184257cc33f15f12bee2388aba95f311c4558461b8cfe186a57bc6050d1217a22eec38715c9164e2c985dc95eb0ad419782ce8b1b16342ea813e95e70e1c578c37315df0b0c576caa90c4d16ae34485aa95d703ec06f4ae983d22b7c1b94ae78c8218ba32ac65508412b9621083730cab1954316c6690c592b8e32a8ab495c30dd40f58adf8c5e19042f84add842e2aee2108abb03d52b6e1938ab295b30c9c5604ad781f6027256ac21703d52b4e32a842095a32b14567c13f159b17a4565c6890ba92b265628ac795761082562c1f503d11676344859c95870e4c0574ac188e22aca55fca9b0c352af621081e9157719542f7c6690bdd2ae618d8ab295632ac41864ab788420cf432b861f06192aae55582be8c3f190430f4ab588da1082559c30b1563163c30d4aaf86462ab618582c31557185c554c6890c092a9e00f808b00f52a960c6832701f600ea551c01f00092a86345860e8b1f163c54fc65308412a761da837e953719fc3294a9981160cca54bc33d06192a5609a81b295270da40e6844b0985) (q (ReplayFast.packedGroup 6 0x15d425a4d6d848607a26b5c46d191135a61d180ba960b11cc5824abd83e62af26b3c1f303d1359629584fa9ac7155c61645c381fa045c2e485c29ac30a2408c426384c615626afc237045e056a0cec3d906e906660cc82ab0339357615682a9045e066c0a34c8188ea32026adc1cf06d6130a6acc05d050a046a6abc2b105660bf26aac31d064219126a9c2b1056a0cc26a8c3d906e5353e0c88193055d35361c38aed86e22bb4160456184e215826a5c027069a0c526a4c47b06a60c526a3c21d02b9350e0b88bdf178e2f340a581ad1a8631b20b9c171087605cc0a58bdf02b60a4c1178c6c9a8b11040a54d439a8229ce0488014920b2414537ca6f06820d0c5354a6f94e60cfc5374d418466056a482c90b12060cf44824d3f887e2dea69ec1d500e2024269dc2d306e934e625a8d378976075c2664d35897e124a699c325057d34c62ab84e8983b0f5460e4d2f87aa0dca696c17f029134ae1b98cfd17cd34a60bf814a9a4f17043104d2582e23482691c1af02b934860a4826d0295347e132814c9a3b08f405c4d1b8812103c1bf4d1985d60b0268bc3ed185134560f184c8861b0d041864d13882e106425d4d1183b2099c1574d0f8b6618c2686c39915fe0e6a685caed06e534262ba851c9a0f12dc5e281589a0b0c8c1844d03896a01c425b4c418a363102680c3b709ae0dea58bc23f162d1e8608380a884ab11e42b14253884e118a108c25305460952107c2110552083a378c6f10fde035c3d04cff874a0b6a67ecae70ced33ee18d8c2c96b32d641604cf98116014267bc38b15c92cc61448b3099eb0a242b84cf383ee2b1a678cafd0cae304a677c08b002d33b60af84548a27195c33e845517d2144a661c323198533ae07c85ab013933a60128b8899cf198430b45d5831a1752672c429084e0012671c3d706e533862f781e699bf0084080805699bb11c42104cdb889604ea66cc1ed19af04040574b058ad22c1265ec029197933562388abe99a711c460f4cd18c160b02667c65715f933361d28686999704d421a4cc983ea2b1a616cc2d0929331e324864e998b07e409e4cc38c0a0af2332c66509593306293850e997f0ed41bf4cbd856a001265dc473084132e60af818b027532de1d18ba4996b0e1c3434cb388ea32c61928abe995f1ce439e84a10e4d32b63bb849f0ee132ae2e4811a995318141604ca787aa0dd2652c3d5171d2b1e56381e699470ef459a4ca1877a0b8a64fc01105c1327623a8abe993707d45ad45b78b6e031a03ec0b700f932661758b46992f022c00c4c95846a14ca649c09103be006a648c10b021e09bc0564c8f84e6066a646c1d70991322e0db81b903a6056a644c4bf185a124a1f8c4d907e20df2643c52708a132161498c838466088a640c33d061131fe17382e298fb168c3104c218426308263dc4bf089e141c2534c37864630da63cc21302b531de1d1838106f531d61f88c2898e7093c2a949ef801227ba618cc3117f131c615b8b5698df0adc59e4c6d84da07441574c6b9886153a634c4d109ee1542633c18308760522632c38709d1318e10b81e692870e1c4a14c61819602b262fc33f061105ce0b9815893a7274c2b84bc187ae2a7c210861b15ce2f0262ecb010799316e1d18b3498b312e40f1807a98af07ec0a541fd83fa2d7a62ac61715521a52629c38107a20dca628c3a306e1313e21d818305f21192626c37105ce0e8c1714c4b876a0f8c6144af795ee07a2624c4d907c60df2623c5510816153a622c5530a9a09ac2b24c4384e21592620c2350a6130fe0298273032d30f61218adc98770c8c61cca9f0842186c3058c3786160f441be8381058530d617b8c33876a0b8a618c339167d30be1918c26985b19843274c2b87220dea614c4d906fd309e210860b17732fe419c8bb8984b11e45bf4c23820a03c2610c1ed03cd307e19e8abe983b0c3460dcb0f06e530660d78c1782f6056260ac47916ed304e25f845282ef069c0bb815898230e2c1b84b7f89a22dfa5dec3d717792c6617d8b18981f168c3064c0d85ea0b82605c31b0c95302619e82da980f0be41704c058ba20a822fbc5d10bed300e17c82e29803189420f4bff85ea0b8a5fec31b17f70e041674bf986462afa5fbc2b1087210d25fac1f503cd2fce1118bf1846602ea5f7c2f705c52fb6065801a97d70bdc1704be98426057c0ad4be78a4e139a5f2cbd317b51a1e343842097c705c40ad4be187020dc25efc17102912f7619183d715652f4e1258bd297b7134423c85530aa215ec2ad82ae97b307f40b78b5e97af07dc0f34bd5864e2afa5e9c24d055d2f46100814c979f15e425a4bcd834e05b40ac4bcb89ce19242f44bc982e2051a5e3c17102b12f160f084cc97870c8c1c482c297830f341868b0187462c025dfc3d705c20b8c19c83a3177b0c3458783cc977706bc0ac4bb985c20b9c15f4bb786b20b825dac2750ac92ece0f98ace97630b9c19c82e0975f0e243394bad83ea2b3e56781e695572aac1844bab80422ea6158800496ef0ac42688b76974f11e4336c2b30cd92e961c383709747032c0554ba188820b3a580c33916691a5619182c28d1704cc5ab468986720c22343cae706e119fe32a83cc8ceb2c3c185467395de0dc2336c13309a22c02334c021020203d2331c2b316ad193619383088c8317cc310463b87ae) (ReplayFast.packedGroup 6 0x41c1574ded8b2617cc6f64ebb88ea196275cc38d12993a1e2388e86985f11c4617492f925e395e0f98e569ceb07cc73a4eb783e611b472b4c5d87ae3172742c3250585317623a8c5c9cbb39740f54e4f9d0a393a75ac2a7032d3ace23a8341156131767578ae718ba2ac2758c35516693abe23a84209d5b0634607c32d01f6303c1614eab84ea153a754c47112953a9e0458052993f11b44a842dd85ba300a2fec2270bf901f61728359035e348c5dd8c9f00f92efe17c8bbe9d4b2b9c3414191832208345e44ea3852606ca750c1ed158d3a7e318860d18993a161c48e189b9b0e2474282e71b993a7618d8d6a9d37091c51e4e998092005274bc32d1ad53226236832d031a322274aca39086e28d26ddc34d1b7519d623886749d27078c0f080188ceb0c8c33a4e91864e2a94747cc7d06153a3611a85349d17285c21b8a1a9d1311c473f4e7588e2395e32c8ac70b2639d25f4ce570cb107965f481e49d0f11b45214e85871232a2741c12d025e0252740c2d5057d39fe1eb842115622b9c73ec2d9079939ee5738de48ceb0f5c33a8ce3870e338a73cc43f148939de01d85a10bb539d65f48e549ce7030c6774e71870e1212737c47106463262607cc0f007539b60c68b4a9cd715d42a94e698b5617a2733c32d16a939961968c989cc7077c0484e5f87b2091c2c7c46f0b1e1502338c3891cbd178e0fb8ad682d72a4c0b585e30ce11856196861492a707d40f989529a330e1c68c4e61831a228a72fc38712a539760708e5b8b7e17c272cc2131a45395e2c98e5583e604f2729c22f0411115629284549ca311bc2104e4f83e63792726c46d1451392e0ae823102b12c7e1238b1e9c9305c45dd4e4784422f8a722c17f03f6051a721c0c3013539062368a1889070e1c0fa84829c7f08dc0c44de1870e378271ec01505ce057c3354cdb88422a7c327860b0cb62b2c66d82be8baf175c2494e3b8442056a71cc38903e62d6a71bc1f3158d38c60fc838b1c6138d60fb809a9c67091c2378ac89c63026c6ba8cc49c5f11c432c4e2d87120b02715c1d5055d38a62368a3699b7336c2494d37884615d469b8d6e9c4f0f5c67b4e258aca311a711c38b0d0d114e1758acb1552191c09d86150916114a710c10d00a1387e0658b611c3b104c05c4e1b86362d5216ecc0702f605640ad8c4105b938663058ae7189b31341604e17876a300a70ac1dd03c60152709c26d032d3846105826f0155383e6af82ae9c1b03e406f4d9b8aae11bc6cd4e0b84ca082a704c3d71835381e0af813c9c0b11c447945418aae15026f4c3d10ca1373e09f84950baf196c2eb4c65884a37a2241cdcf18ca120a701cb6b168938060758e009bf30a2c6fc4e0184d204326ffc8f308ea23e260fc46d0646307a6fec40f063137ee10c8d1d02b537e6146815c9bef15d42a64df582f2056a6f8c3a106f524360bd815a919311b42104469921607d449342dd85ba37c423448bf917e23240f9890c88d30b7423484b1099137ce09e8ce199c217626f8c1d708d137be3068c798b2617cc63c48bf83ea07e445f4ded83ea31e26f5cacb1552192409e82c1089a139a6f4c5750a3d379e1eb830a9bcb176c2f88c7998f204f26f1c48d0b1937860fa83710b22189c5658aa9027e12341614c7982be31e40f3460588e218145e14ddf884a08842ba815b0a3e116411f85349bb7376c4754ddd88da23e26e6cdcd05c5376e00589149bb3176c09e4dd78a4a139a6eac1f518c535f61f68d7d0631374e3068c7e9ba30b9c6544dcd87461a1a5eec47117b931fe63f82c09837306c185448588e20c8c5aa44819b9e1204241c2c30c1a18242c9865d090604fa240c485090204fc6e684e89b9f2b4c32c8b550cba164c274848d027d34ee1ea83231a7531962428481027e31946e6c65d0bb134ee210861f0c162b4c31683071a760afa6e5c2eb19513726237847112352abe1ea8477155d371e1ea847715c937161d182130a4a14826e1c00b11c537060f585430426159c2914dbf848e0f645704cfd99fa139a6dec24707b22ba26ddcb351b73101c18c4db788de23fa6dac1d7036536ce0b88a72895711b42554b6f825e2dba598c12b166133c62368cf09b4711c45fc40c9825e0322686c1331a1930ae2698c2a838b07146d14d5d846235726c1c1331b052c4e23c8b129a0b11c46824263880a098a6d8c43d072e2c9a6b7c4791add2c3626a8b0c9a1313546844b37847e2cda6c6c2731b1936be12085349b5b11041654aff82662bfa665c2b3199536ae00488de9b5308840ae4da784e2157a6d2c1d10365368e25184c29b43074c149815503652dbe1e7822d16dd367e2e8811a9b3b136421a459183ea16441b84d9b8c9e192427445138a4e144a332c4730cc9366626b83b706fd365e1a98d769b2b15a428a4d93886e14ac23144a9971612a2333c667061536461ea8ab29ac711bc6b146458c8a271e31b83aa92770e946084935926a24ec1c489c6926b0e1c1c58934909f04b4098812b104a003c4274d8f84ee028c0884d8d809e04426c5c2211a45362659d81f90842120e24184e8963f06741ec8b1e9b0f11041c982ce9b0b0e040574d8383321d1a6c0c38717cd35fe23e8c449afb103c6144d7b87120dca6bcc46d0c9d35de23d831896e30ac45b84d758b5e17626b9c409062d35c60c6813a9adf))) (q (q (ReplayFast.packedGroup 6 0x275409989a908660004217826d04de09c4132840b081a153c07889e707e625b41978247114606343a146f1826a10cc1bd89dd13aa04cc4d489e303ea000421786f11dd21e2471f820b04de09c413280f50aa21e9c7bec96d1eeb091c4f34ee986de3ba2378c13513aa04cc4d489e303ea1e0c3788f099c7e082a378c135000209bc13280f50de225b2774c13513aa04cc4d489e303ea00043c38e3f041609bc13286f301ea1e9406b896c9c7f08bc11c80bc85db05041c08135026626a44f189d503ea10cc17d89df1c7e084c17685e90bde192456984e717ce14944f2851d0afe15dc7844e3f886603045b0840d06fe0e7254cc40b06fd1ee61c08135026626a44f189d503ea00045658649027e13a40c5848d031a1df4451820f014e015a176c13513aa04cc5fa89a88283050409a89d5026626a44f181f50852000421782ed13ae0b2c3dc840f0826101c170877f063227644ed833f11c62a6403c47b9885204d417689d7164e0e040a081331352278c4ea81f508660b8c3c389d91f0237844ee83a513ca3dfc10981e70bd2192427385251dd10bb60a08135026626a44f189d503ea10cc3dc82e313b23e0417689dd1bc310241bf42ed826a1ee40a089d5026626a44f181f505da1e0c15c836d073e2d8406582130036057c6f947b9826a275409989a913c60e8c3dc8de113b91ee609a89d5026626a44f181f502820bb43c18001085e0ddc3dc801b02be2d6c18d8deb862e3dd23dcc13513aa04cc4d489e303ea1e0c15c80cb07410bb609a89e308660e0471f41418266083c09a89e30f72275c0658133041e04d417689df13aa26a44f181f50002006c0af8141030e082c13780ab07022d6c18d8057065a228a3dcc135026626a44ea81f508522c9c1c080a50726006c4ee815f027a176c2ec8ae70bde0dc41d18f7c85db04d44f18433085237ac17089d905da2c9c4eb82eb0f7238fe1c389dd060b0dec177c40706f90bb609a8deb05c2276422289d5026626a44f181f5070238fc3bd8f8105de0bb409a89d5026626a40fa877f000210bc2088413080e1e4438183190f12276c182864f0c9213a45f3853907f22cc27c0c77b0efe0b4c3c34deb826a04cc4d489e313aa07d42198429081e37ac4eb8b2707023e0432484e717ce149477489e49f0304d420789d513c617a47be893d17ae084c7bfc41701813df609a89d5026626a40fa8f7e9c7f04d4099820f014a005c00d81df1c7d37ae20781351efa27644ea81331352278c0fa82eb0ef6083c6f585e91eff079c1098b609bd704d409989a913aa07d42198aa91bd634641c0837b13b93df620782e29ef727647bcc00911c53dde2148135000210bc18d82cb062a275c7bac32313b53dce06580169ee303c420680f49edf0cbc1654f6d945206844eb47758ee21cfc24487749ed704d40024eb9870e3ae27b4c18d027d3d9e0d08a189ecb081c5af4ed180522582598c5851661367615a8d9c9afb11f46be4d65886e35926c4c47d1da107161b181c4986f11c461b46778cee36227b1c02912d93d8608080f09ebf04040544cb999721a327aec3e906313d6e1598aa29a7f04cc69f4f5984ce093a7abc2f908cd2dfe15a813508fa2dfa7aac9b3040e252a7a9cc791d3d37161c381f509ce0dc46e281e69ea304d434ec2b50d393d3e1a682e09b77009c6dd4d65899e35927a6c3a51e9711d419e84210d0e184460482bb157d3d2600589d49e8f002c4ed4f45801626a27a1c4751cfd3d0618c854b096917d62fa82489e7b04b479e4f3f87120b5a79ec12f012d2abe1c48aae9e77052c0a6816f1a9d3ce6061801a9bdb37b43184f3783c2132279ac5250a3d24ae495847512353cce23d8b7a9e630e94582454188de1502797c32515653cb600389d89e570f5c52442d78c9e1a1c55482d69e5328f423b8a30951f0f645474f27874a067423b86549e4b11dc5694f238ad214fa790c00711d93c7e32a8d7a9e3b11d450c4f1b800e23d278cc38115ad3c5e7648bd69e2b11d45264f13800e237a788c23104453c3e00d801703be06226cac4731b29374e1c38dd29a972c745754aef87120d346a5831906360f445774f0d800e233a577caef1af53bf62f98efc9e17091c6a88adf15a93c264f3847313c1343e68783709e0f0e6c2804e699cd2079a782ce6901353c0e529847314993c0651f847714a53bfe524847314853bf61c38e9e88ab07b422a84fe989b0e1c6264efb8b76037a77cc1f51de13bde31a83ac9deb054c0f34a0787ae281a779c1f71b79175e2eb813a9db3084c76c4ce199c23952778cc790cb13bbe2378ece9ddb0d3459a4eeb949213445224dd383ea378463c83a31ba53ba620a851c9b2b2b4c3408d949dcf11f418c4edf899e3b7a772c24703d53b8e2b98ee18236166e2cd86a69dbf14ac27f4edd8a56147276dc39b09fd383e6928bc702e22f7c0ad814b03a20a4c707435986b2301a76cc3a31b2931b66af8c6c9daf080c0a64ed58a0213e411d8532817f02fc20b8ca29da7062c5ef4ed188f2290a767c24715b93b3612389be9b3b11f46ce4ecb800e240a4e5c1f713953b262f4864917cd3b1e1c483d715593b161de82e496df16245b74ec382ca39526fac2191be9336e196818d19b502fe11083bd1942056c00980be9d83001c45e4ebf811e0aba682ceaf1499315662a8d049d7b) (ReplayFast.packedGroup 6 0x14041918135086603141be89dd052210a416789d7000210bc18b89db0f961f3c1c483d7127a1ef44b640c5826a00042178291062e276c0a084db13aa04cc4d4838109de13d418187cf0faa1df41fc81f303de07c449e8397072a275c4ee867307aa0f5c2ac86970d3216d42e380fd0dda028c06286d48607050427a84ef026a00042178291062e276c181893d06ef0e5c19189d6860704d44ea8133135207cc3c4878f05da07a46f185e885df04d4000842f05220c5c4ed84290596275c17789dd06460dda177c2ef074604d414884290596275c2928001085e0c5c4ed814113aa10cc18189e50f760f541eb89e712da1ee41b88381071224f428783230f79143e280854d0aa207b42b382430a1e2dac0f447bd828204d409989a909e2335c451818d1b051ee609a8001085e0a4418b89db0c5a1ee23ddc135052210a416589d70d230004217831713b60c8c3e74303826a0a4421482cb13ae050429589df06061ef41758ca113b10c0e09a81410a56277c1778517026626a414884290596275c000842f062e276c21983d507ae279c4b6854d09de13c4238860519b624f466b88a285df04d414884290596275c000842f062e276c0a0843306fe0b8c4ee89d905de279429589df05d61ef43dd87b306de0c0c16b42ef874a1ff43dd87cd05760c0c3434291826a10cc177837f13ba0a444f2869113b6201c09a869113b60bbc219837f13ba0a444ea8001085e030405d823304460a5c14580f70aa625b44f383d7048e1e9a403c135082e049c59a88e313b20cfc1d287da8d230004217831905de04d4219837f13ba0a444f28abd082e0d241a780c1017627644f0821304660e941118d950516154c4f3453f852a088a148c135000210bc14889db06320d441a48f7a860f00244ec4291826a10cc17783070a46084c4ea842f0522154c1218afa8523050421982ef060e1474148813506fe27744ea81331352279c1ea880709de13c43c481f318c224f2183c291026a10cc177837f13ba0c6c000842f0ace2af44ed857713ce14fc1ea84770d22187c1838339166a276419e857f13c114fe1ea84770a7d37161328e52957b105418c4291826a27542198001085e1554148824305da15444f382470a7625b455e88088523155409a843305de0dfc4ee8001085e0a442a887a713ce0f6429c896d0f622af620c80f68523155409a8abd13ce10cc217854d05220bbc0a084291b8a386c111822f046a13ea70dc419018137162aa8135157a279c219842f0aee153255ec2ef000214dc1088abd01e609a4587c2510516030255ec53708660504214828f04a209942808381026a27540a08133135211bc58789d7072e2af449e4b0f88de386a562c251051e03ca402c13513aa000412182470fdf03d44b647b988e22b4a177c141026a275409989a9000210bc17787b903e624f46d88dfd06611ee609a89d506360bbc1bb89dd074605042148001085e1ee44eb8db1164e24f41c083710c4e18c42d585f3013a07a407c824301ea25b412380d713ce31a43c447b9826a000421787b90cb211c423689db13c20c641a583531ef51ee6177813506360ddc4ee83a3026626a45d7893d0b2604f40af8bec86ef050409a89d5026626a4219837d0cde0e041c8893d13ae07cc1618b5b0c1a057c2d98f3901350bbe1d1831b026a0bbc1c082c513ae0b0c304862d06e20ec44ee42ef826a10cc1be89dd026a0004217840f0632276c20983a306360ccc23882ef12da03cc025807911c600241dc89d885df0f345878de684db000408080f2828304d44ea8133135210cc000842f13c609b41d182ef13ba101c0a08ac50be22b9c1ba837713b60f541e689e712da16442088553049615922c8c4110a990dde2038dfc8283050409a826d080e275409989a913c607d4219842f04860ddc3c48591100e154426e89e7100a14ec11d88090a2e14c22c8c2710abe142e208855286ef090c09a826d080e0bbc4ee8433000210bc20784110632154c4ed83d513cd0bb61218433026a10bc2aa82ec828304d41368141080e275417789dd0746278c09989a9086610bc1b885910fde18c42aa85f3158a090c176c53d0aa2279a0a0c13505de277417689d704da0e8c0a08381058a0dc43dc862685df04d417689d704da05044ea81331352278c0fa8433000210bc17782c506ee0e4c18b840f041e276c3bf878906021df2176c14104da0e8c173813513c610cc6a689dd05da0e0417742ed826a04cc4d489d513c60504173826d074635344ee81f50582183430485f30cba13a42858ac504da0ddc2aa813513aa04cc4d489e303ea10cc21782430aa2279c29e878905da083a285c26d08660bba176c243026a27542198001085e029c1bb80f50aa23df2136c14105ce04d409989a913c627540fa826d13ae0bb44ee838715da0b0430686090be618b432e850b09cd0bb609982ed041e10cc1bd837f014a1bc620680ba85db04d409989a904da275c0a082e713c627540fa84330f0e0bb41c082c10c1a18242f9862d0cba139c292850b13ba0dfc20587910a3a141c4f2450b826a04cc4d489d503ea10cc6e281e70a162792176c13513aa04cc4d481f508660dec3c1838713b909b609a89d5026626a44f181f508660bb41bd89dd04da083c49e838b0f0509b61768c6105da1bc4219837b02663c2421482cf026a)) (q (ReplayFast.packedGroup 6 0x21fc314c4171669037606e837087e322341c08387015a02ac43d826f04160abc220817117be03b60ed801481bb18a4318867d0be62d140f3888903ea05cc43a40db98fa00da052c0db014a21e406e887103ee07cc446887502662da443b80ed18de03be003886e81db036c43c80dd10e207cc43a82b70266001405281f7111a10fc694814d16be04bc0968131025621cc07680ef104a003441640ef84e6010c08440ed8316134c14a80b71a9e0dec615886b0702303c43d40dd81b6029443c82b7019602b40548395111a07d443a813316fa03740768295016e03bc087803d00860054722817d055d03be139814d084a10341bf40ed815202b409781310256206405d803d188217ac13b87cc81bb31bc071886f01760ed4004887e81b7084c43c80dd10e2029415b81e70be216fc0768891025e04b409580cb0d9e02a441d800501c621cc12380da81db084c43c80dd10e2029415b812f026204ac06586cf015220ec40d800500d600f405b80e31a2e00aa052c879042607b405280dd10e1039e009881681bb39a474140a5856e04bc096812b014a032c06e80a70d8a20b400280b701da03bc63a882f106622442b0853d1069037605280cb045e0fc4055889104de02ac1f8812f0256340406e81350a7e1b2206ec101056e04bc095800501ce038c59c883d107e19bc29e855f108502960f68879025a04ac10988730fde0294050880507a203742dd85ed03cd20164398879025a04ac1be837909b202dc1088891048e21323f7c87910e607b4097812d0256084c3f7882d016e079c2f885bf01b6037412383d1185222423f7c879056e029c1378b11100a043c206812f026204ac36487ee900b21cc097812b06fa0de426c80b7164222423fec0cb0bd51fbe40c87cf807a00123e6c12d02561f34051884b10a6137c42847cd825e04ac58a883a8f7b09bc08847bb850a04623dcc025015209cc2f546d5845e2cb234cc38b03ee3c145eb469787163bca348c1ad1a8d19ce1c080ac8bd7043c05445c791aa245c1ed89228a1f143c2e383d707b22a0a2e3ca8507b629ea287c99513260f544c8449d893a25ac4b383d512c912764e783db07b2273224dc49b141625c41ed8a008937126c1ec83d512dd126e503897287f30fe44f989f7071624fa1fcc3f9128625021fcc38d071228221f4c259044e17ea1bbc0a102190c5e0f180908523134c1be41418526075c15740fd86aa2f3a06bc4791bed0316148838101fa03141e88141026a101c20680d713ae0e5c1c8893d13ba0dcc31385ab0136030c05d40d781ae04d4062840708122cd44ec89d507c60f944f3821112da091c3d282d90f3d035e15c829101ae0e6a181c32511450a46062840705210bbe27c827104110a4609a89d508660dec4ee80fd018a0f44204840d166a276417789e5074a0a4406042ef826a0314204840d08160bbc4ea843306f6277407e83d102820004217851d0a461494295821313be079c2f585f1158e195c573837306060b9c227800f097a01e425a89e1036e126c24e876286070bbc09a843306f627742148b2713ae032c1c4893c85df1bc4062429186ea084c5b240fd852204d407e89e7018a2754203840905de0fa459a896d0422276412387a50f3a0b4c3cf4291826a03f44f389db08ee04cc4d4829113ae27540f9893d03da03141e88433080e0c0c1bd83f3153e335c30d88a306170c941854303826a031409989a913aa07cc49e83d102820e041ca8ae513b90bbe0628135026626a414889d713aa07cc49e83d102820b9c1778381072a0b0468589dc85df04d409989a913aa07cc49e82ed83da3182148c13513aa03f409989a903e624f40f68141086610a41cb8501170a02ba07ec135026626a44ea81f3127a03141e8842901ae03f44eb82cf06360f9c56089da81fb04d406280fd07ce276a07ecde90189035e06283d1028204d41c08397072a275c4ee837315e2189c55482c105ce03142048f76818b050409a8001085e0a4418b89db018a0e0406b893d072e12144eb40d7826a275409989a9086610bc0f982ed13ce035c2d885f101fa35b42a940fd826a0bb44f38133135227540f980fd018a00042178291062e276c0a082ef048631a43be8301082a1dfa177c0d70b6217c409a81331352359c4ea40d7826a04cc4d489d503e603141c0809d01ae2b3409a8133135227540f980f9052204fc09a8133135200040c580571cc1035e07c80fd026a000412180d70fdd0bb609a8133135227540f980c507020bb42d785ef013a0bbc0f442ed826a00042178291062e3c944ed40fd818a0e040a0813513aa04cc4d480fd127a07cc17689e70606275c1c889dd06e62ba43138ceb10090c0e09a82910d210bbe07c880485db05040628135026626a44ea80fd127a07cc3c484f7085e10cc634854d04ca08242088e3e81fb0a443e780c5026a0004217831713b60ddc0a040c5826a00042178291062e276c21482cf13ae0c8c09a813313520a4421482cf13ae10cc062814109fe07b427c855506fa2774000842f062e276c3e587cf07120f5c49e896d08e2373c0c5818d19be228a062c291028204d44ea842905de0b9c06282cf13ae03f40f684f106061f3c3ea82bf05da2bda181c135052210a406282cf13ae00042178dea81fb04d421980c5052210a416789d7000210bc18b89db0282) (ReplayFast.packedGroup 6 0xe2c4a349658ce228aa4a1c95f03e629d2029c001001a014a4a0c275026607740cb493f800204cc133884700a6076c0cb434586be0c041a24853826a07440da484990922582428cf2b14a5213e4bd83d512f9213608e80f09097002c3554849831a227a423c133033108b629b8250818f08b40634845839e021a106c2ab055a0832084c3930609010e06580a9008609cc0844843823a02ea420c0f304d20942254c4bf09522bf241fc0cb017520f60ba8179055d20ee13b810c9073135423c8e6a906f134c1c88304807f0acc0998c67030600fc41ac2f9003120ce15482370bd520c61ea8ab0905f11bc2388a48905b28fc2428a249053002c413c00711e11ed605480ab03da0e045b3468388fa36ea15ec2eb0579197e3d987b5086914862128511997e0ed441044f3870e306a22cc22102b6148422c823f09e614d224cc6830cbe149c2888499190e113c0af82e702b60b8c10983a31689144629386830cbe330428883a304260b8c0ad82e719d9199e23b83d50ccd208e0138d969043102459a481d8882052240dc33d1731201e23883088fdf009c6a447cf872e0b3a3dec4d50a411ee60fa8df28c9b11c4326471595963312384c3410c7711d431d470783e6338236dc0ab03da0e045ad40d789aa035a289c51314591b2e21d86ca8da71b240ae8299055d051e220817d028e0072365cb2b1a220532364c15b03a60572363c175034a0562362c8e711d60cf447246ab8d56265c5478a868d571aac54883db13311aae1eb83d51335190e32186a98c7a0f7a1a3c2d3068d16860ea81b8821317ac08445518da21b4c00243f1852638aa0cac1db032903a6074800481df134c28040ed8e2a1c4c00240e78e0e1c2400240e580922e1a06ec04b066502961378208813304c409580a5110e037404c838101ca032c05a80b110e20e2443d82b1087a2c9c16782e7001e213c3568827000a0dbc022882901d2042a072c0dd01320e04097812d026204ac10980e5015a07b4103887510f2079c2f885a101ce2064362886b031a00d2073c213014a221c06e80e501320e04056887903da079c2f8860b040e21d4117829501ce21ec6f9815f0036005417386c7057e0cb443540e7815610f407382ce81cb029444380dd01320e04097812d10e20e2443d843d164e0b3c07280b701ce20c41b7840d1065039e0978131023e324402586a90d550396097812d026204ac41688190096363400887bd029220e441b883b027221d204cc0ef0432084c43c80a5110e039c447809910ea039443880cb0f7202a410e80ed0db621ac1f880b70aa20e943f74551825e063442243f1825e04ac0c6883881df084c052888701ce21e404c887501ca21c406e80cb0f7202b41cb887b0db621dc1f8855101de088c15482310bd6006c173809115da04746b440ef825e04ac15182950bd61b243658b3d01dd1ee61098879014a221c073888f03da079c2f8860b15ce0dc41d183a510fe0b8c5f782e7058221ea04cc0dd025e04b410988790f7207b410381e7013221c23dcc0dd0db610fc099886b025a04c45b4814d10ee062c005887f056600143dc88711e7a00d42cf85ac8f731b6c07380cb0f722e1c1f846db8db621e2355c12f026204ac40c86ab000a2d5c0118873110610341eb88208db70374097812d0262084c36d8219043a1f3c43a80e510e2032c3638015102e05d475e47cf82e210fc3e6cd4f02911b6e10988770db6032c43880e510ea04cc005887f1eb603ba36dc0e710ee0fc404580ee8d8b04bc096812b0d921b2c3e7882c87e304bc098812b1032005410dc2951e21039e06e82130442086c10f887910ee039c43883f10d8a03ba363c08f0d8e081415746c5819604bc098808b003e1aa4355800487e321dc0738871019604bc096813107e20814157800710de023440e80a7102d0fc606583f110ea21dc097812b0152154415782771aca22240c48165002a20dc09380908aa3032c054812f026204ac15585eb0aa2077c35488190d56038c0024551802a023407740ed84e60abc0ec80ec87e310fc1038aff029602a46a782c783b2323a073c0e510ea10fc79e812f025a04c42d885f103ce07b4005814b029a21fc0be8d4f1942323c00880e681cb07cc7348f3c81bb2234052888701ba0e041c5838710e221ec06580ad01560ac4117826f16322224072888f043e082c157844102fa00540a3c1db02910396065812f026204ac282852f0a4e210441186db016e0014423803d16720dbc42440dd911a084c43c83f110e2032c07281ed015a02a406e80bb188220143e640dd8426223443c80a507e221c406580e503da02a40fa88750d8a02b406e8877052a051c00b801502fa0e6415782c704e605320a3c0a9028e0abc139814d084e15445be414783b6077c0a346c78f423afa362c2311aba3a6472240e58426223443c80a5110e0fc443880cb01ba21dc0f385f10bd22b9c324837106e60e8c072888f074a2f9c43f8c031111039605d812f025a04c407286c7102e1b14002855180d603ba072c3d101ca15445cf80ee8aa30f4443983d707b2220c448847d09aa1544402c2770ac90396072826916210fc6097812d07e1037644680a5110e04bc09682130432088410e887901ba21c41c583f197ae07dc04cc5f10b62026206ec88f10f2223406583f101ba0e8c1d280bb0fdf)))) (q (q (ReplayFast.packedGroup 6 0x115e275825508ae2c4c2654819827224d2275c4cd0556158a12ac819103e14bc2758435099a131c1558254903f0ab4266481989da115c156852e89e308ec278820a902f0a242b745ad87c613642d646278812103403f45ad87620dfa260c3910521123e2368c7a8857009c6be431f89b2320a097c423085613fa06dc47109820c7c247409789b2042201ac03510d6011c44382b7001600240628aa310dd00d601a887b00160024062887710de0264691888b012e1a744414097825a04c419280db190100d601a800910dd00d6097886b012e011c443812d026216b4212842908820df434e887507a2220c0c6832708e23a3c01a45ad812e0b3c18d8047110e0c1421984d918de1a7444888730b72220a097c00b001203145ae886e813f10941bd4097812e21d40998627008e221c1c98099056e04b4098812b0016002443b886f02e2349459e8157021a0014039806d1049025e0238887072222341c98871070204bc096813103f2027c2d685af0b62167c2ec8cc5102e222432582fb0636378c3138096902f057c04c8de88c4f011c4438391111a0e4c4388381013204bc09684390882222443a81f9013e16bc2ec8deb1989025e7b78cdd1105011e712887f008e37da04ac4771061011e04c80471c3e21c2023c817012e16ac3138be1012e16b42cf8c7f10f6025443a8441026a0ac4096813117420c6c01b886b008e2f7a04bc09510ea3cf41c08c7f10f6024c04b8b70812b20640ad812f025a084c43c81f31cd2025240cc8171a1e0e0463f887b025e04c4095815f1c62223421e8b270026004440f84131031205e712887f074a223c40b8e3b02be35144388d8d1aea21d26c6c8171c4a21fc1d28e47111d3516712887f074a223c40b822107462d8240bce251bee21fa04bc441025e04b40988e83012e07b41c08d45029a0b3c00980111b1a205a6bac12f025a38fc09e8d75012938fe0f988789c572fbc20782e09c4b0ee463f8bef10f5343e097812d1a1e025a70ec32719a9384623b833f1061378e01b886a98ff026463f887f1bc638441c08387111a37dc369c0cb015a08140ff86d29c2302646f18b6107460dc43138aa91bc6032c63f887f05820b9c175801b111205ec6fb4de390e231fc43f83891bc616bc304809905820bac444890d1bef002c43b4c7f81320ee45b088710712378c2d7860918fd37ae0af8de982ca056c43b4de387123cf26e7cd210335369e23c8d6f0976075c7514af7884a056c0a5815915ee05226a3c1ab1a8d06b60d68d07052e0572648c32319212c2e26c82b71615365e1ec83db147d19d65188a3312f228e433a8a209b07108c7124d6182f63582186c475061935b60e881969847044c1d180c092e30abc5e98c2287670ecc4b846d5838e097c150463584ca1b521d4c5ff0c6a0ea26b4cc03081e301a6b3c4411c1d359623e8b7696f307dc7648c62813707e41b886270b562b2c04d8cc50186057c5bc4d6182b20ac417d864b00323dac036804117fd357e0d281569abb0a8c15581b296a30ad45a846778c4e2b9c565867686130d0423a8325061108be11782230546082a5b9c57508f234e2555c3251555051e16280cb16e6051c02080910772049c41f4d5b88fa1344665448183ea12026a4cd47043a0a6405c4d118196342a675c0cb015a02ac6af8cea9a170bf400d4ced9c2202b2675c26f041533860128e04998f0aac156820a9983032c05580ad0206038c105822f01712ee61928bb888b310941db84591a01324619f8cd489cf331c2734c8f88de336a546c3b7076a2a32642caa90c3e30da641c3ed06f931f61938d6298d3078411882ae8abf157c6d38277015d30a62ba8479096d0d1e1b08346983701a42528ee2981f0a8c15581b8981b2ca40e882a303712ffe0ea8090979f30342078bfe970b0a2c6884845856e0ac41cc80ae8b53356c2d4884496fb105c20780ba96d7134c1ca837a96cb13bc29a445788ae1332298c5070add1386277853087930f24270464586de19125afc2cb00323dbc06e4b5b848214c25a4c2d3075921161b58844967326c40c688aa965b28d425f8a369643068447f4b1584ca0a341574afb88ea063419384bf0bad2bde1498c6c8da71b4c05c467383da19ca3a9c1cd038e1d4a250c7630fc212843f544698d4a17446b0407b8e721abc3978135000210bc099873d096a127c0da872700f6018423488e0959b090411a80bd048208d470e4ac18e4e04e439f4abd8dd61bcc16986ee9523097406985c2951f0ee459a4a859c3a02f22cdc1170b3615ba53dc58b039a17ea270c4e1045614a253ac13301420822505c28b190528260008211051a2102503cdb5096927360628a09139a28b45f7899a939b28245038a51139a0b9c06284710c9e2aa416082bf07120c944aa88b7001628ec59a8bc10812105c13689849413031400583b91475281e06289731335274600380c4939b03144cd89cd018a001c1ab88fc939f04d421780bb132a030425d8233052e088a4e6c2e1132e28ea4e2c00711f9266e0058a3a932f002c0624995826a02ec64280c0932310cc1824973886614424b8cde1166920465a4813e8e7720443fb84e10f1d0bbe21984290266083c11c82ee888f1ce439d84470e5524e63d884a50eb924d649a89c513a20e3449c496f831a0c9c6c1496b83f2286a4b3ceb9144a) (q (ReplayFast.packedGroup 6 0xf041698601102d0ba636f86f3157a1bac40b83c10c0103ae075840084c71a1421784330a9e1534291828b159a02ec03d8409166a0b2c202812d04c2161428281350a6e0ba40aa8289102e1a7c35286930ba2098c08d84db00b214d46d380d1049e3d641558059085204d475184c90eea11940f0805d001a1aea174c7170e1e061438542cb959a10cc21483eb07ce093c13282cb0a6a0bf4162850085970cc41628b1884c310bc219854d0d0a148c2a7828b081214144018723102a1fac095858707d6093c7ac82ab04d21d5c37d8405030a1f1c244880f04ab116c266418587820b4c1b08ef70bfd01ee2198523085e153c145854d0a0a14dc3fb807b0556093c068818510f2055437c41858e1a1f5c0aac2890b3501ee03d8497085e10cc2a7854d0a460a2c09a81b509921024098c4a1195a1294251880e80f701ec217843307c6153203dc5370d0a10bc219854f0a460a2c2a687f70262055403d81851dba0fac12782ab099a21ea0c2cacd085e10cc2a7854d0fee14d443d845b0e8a12343e2407b8d0a2b3403d81850c9614d20c2c429059e0b2c29b8685085e10cc2a78523051615343fb813102aa02ec28281350002136c76e8397098e3804007840308120fac03c824f036e095c28c86930ab21d54245880c80f710bc219854f0a4610a4099807b107e3714783407b8a6e1a1421784330a9e148c1458acd0a9a1fdc0988155017604d429a839905e60cac155825704ca09a40da80af030a01ec43c418588c21eca03dc12b07322b3429a8505085214dc2328819001e0a24204851700f6089c3a9881e82ab2b342198429085e04cc32f870d0e8e1f5413086ed09b62c5c705872c82630fec1738429059604c441f83a082631a142198523159a10bc2a7828b017614d4174842905ce0b2c2a685050a6e0bcc2328155030a2cbc1fe800d145204c43e9836904a904c615d81310ff20a1c3b34185959a061429a42f38d7e1322174c42905ce0b2c2178685159a10cc2a7854d0a460a2c3fb8505000214dc17987cb0a5621c41578b2f0c6a21ec12b8057166e0ba439683e306ce0aec20183990e262cc43fc42f388520b9c1658685159a10bc219854f0a9a148c14587f70a6e0fec29a8871055e18d412b887b166e1cb41f18399078e2cbc1cc8367159a14d42228403015e026417985031032161420f481982661cf43fc875710321e421e3c3c707821fb243dc4091add21c621484c508ca074c61443fb885e10cc2a7854d0a460a2c3fb80bb0a0a0fea3fbcf5901d624fa1fdc4db085e10cc2a6854f0a6e21ec37683fb07822004246874e8ddb1f5c3ea828919ea1a7c35286930ba2098c08b86ed01a21006134824e87f721c41fd840108061fdc0518e0090f71bfc390848d0e191f2e34284330a462b34217854f0516141409a8001026614dc3e582af03122cbc31a825704ce015c396840305d221c443cc6ff091a1c82438c36716621be63ab848d10290ba617382e302660ba41e08b390e9d100e20084030df11cb638687d70e5a1df43a3812b0512089c0e3881e8f9710cc291842f0a9e0a2c2a686bf85560cae1f5824e84ab1f2c38688710fad04c61b382bb0fda1afc3fc83c102620cac12a47b38f661d1424587c090ef00042178d7306b921d614d828d0a9d21ce145822290e30f1c598486f8df61b940f086ee83bb0774265456d9dc215b2436c6b1041121ae20680c090d307d40c68ad090bf11b469a485d88fa0fb4189485b864e35aa412c60b15ce3132392c4d706fd1b861ec8d4b1aa113ce19184f28d9f0c947408abe82d7112c0b5456b88f615aa366c2eb182505560e9829302aa06d2358c10116451a9e6ef8b1280771674554803b058603e46c246018d4218dc1d643fd8c021a9c1fe83ff10b91a9e300885b080a21a2300c3fb0802100c42f45f98496153a28dcdf9055d00be5e2802f05660ac417e851a8bbf087c58642558b0a2cca017c255026600bc278c27109e100be0178acd16ca31822b5c34f1a71146e26681e30031146634f85cb0ad61c8c3bb8d590d85145e3c8877f0e0607843ac42a1958204e437f87570e9607861428c1a805f00bc56685330a2e146470d402f84aa00bc06181e0845b21ac28d8a84805f0954435822d1b5e0eec017422d84aa07860998135159a020c26681e30029020e0f08188805f10cc43585230a0a13bc10f84cd03c6075c01786b50f0e1e0c3c886cf0eb20efc05882870e06356460d85cd0efe18dc20483ab06de1e22017c4cd03ae07840f181bd12820004099802f0eae1cf43bb86c30dba097c09c8227026202c403b8723050a356402e85c910da17ea017c585099a07840f181bd128200bc560873f0ed61c9c3b386b30d9a097c1df8227026202c4380828905422db42fc85df075a002c0b4402f8b0a13340f182ab037a25040008133050e21bc058809900ee00bc1138083045a097c09c88250c02177c35381690ae6068446f422d8dfe35643584083844e16142e485d107d21a9436a856f045a1d0a017c1e103c60aac0de872510e21abc37e85cf00ba165c041802d005e0444370487183c607843578d590df921be21780bb1a26131a435cacd0a6520c62178d39098d20962c2828716d9207e2c289d289db090429944eb936a26ec1c389ae88af259c4b28a4e84ab115c155856509d609542768b13098d) (ReplayFast.packedGroup 6 0xa8c153882104160974278819704fe0a840f7875d0eb2096412480d101a620fc08686e483df04b43bc874104b6092406880d305961b9a096c0c5025a07c43a1824901a2034c41f810d0dc504b60f785850256097c0df812d0bf6068465542a1826626c41d289b484ff1ec43ab879104be092406880d305961bea12ec0bb104209fc1508a7504ba096412480d1059720fc0864249822e17dc12442a184fe0004078822b01a61bec28386f684ff1ec428387ac845725e41d2897c841704d403d80c1017608cc11182a7054609ec217843301fe153c4ca8155010e04ac099853718ea0dec270827f0b12141c3d88777041613dc5b5825d032e043412c822b0eae1bec0df80d3050f17d42fd427f80f610cc1bd80c1026a02ec119842f01fe153c27082230546021c3d6820b08660dec1c08d1718ea2dac615810d0dee034c4bd848512ed082e03d80bb018204d4105426384c607cc0fa895c84c7272c49b425d8f22141c3c6420b8466088c151842f086603fc0edc5650a9d072e4cb807b086610bc06080bb046603fc2a981c5904228420aac07b139a291c06289d111fa1a0c4cd412d83de07c440f40eb851a35741274087810e1c4c391871700f610cc2178537132a030405d8701042608cc14380ff0a9e154c27083d10e3e141c1e185310d42165431b83ab143a04cc1b986310be6079c115852903ea26f2043c07b086610bc096808701d6154a096c07b086610bc075854e81ff04d443940eb826a02ec50580c0810f1c5c1df87230b0a000429b854901ce0a04043871f0a0e14c434f86a10d4a2c24319859507921c0c05d8271070204cc17782390126028410586df09b604b412e83ff0b3203fc1c7802d06520ae419b870c810f10cc1c0837b0e2e01ec09984f10e06021c05d84ed019603ac50a89b503e62532075c3a50702300c58c80cb14420e244a44087818214dc39180010a92039c140856f0d46184c09984f10e062b3403d81350446265415182a70e0210240cb89cf0e1e03ac25286fd054226e203dc4330a0a148c03d808702aa1c5c0e2871308120efc219842f0a6e154c38c826b0516093c1fa836f01a20f744e3863e838b021c03d86850866148c000842f09de10242a9872504d60a2c127839d01e6028c05d4155810e102428284330a461a14566807b010e071414980bb03b6072c000842f0a6e154c392826b049e0344079815504c5076e1498433085e14dc204855304d6093c1f8814101a20554407836b0d85072e21985230d0a2b340e28293025601ec282842f0a6e072c2a9826b049e050406881551006202440783bf07ea162c32241cb8812021a0e2c08700f610cc21781c504d60ba20e2c08700f61a1456684330a4614140008537038a072c0ed85490516093c15780d101e602ec0de827f02aa20243bb873d050a31a40ef8117101e01dc36185cb0b9e0d7402e836b0c7a165c17f808507be00b41fa8d8f0ff1076e0438433085e0ba20e5c68500f6021c0e2813309e22b3421985230a0a0004217853704fe072c02c807705963b7401781db05d310242a942cb8aca01ea0edc12b0516093c15780d103b6055408a87910eee203c3ab85d1044e0a142c586d4838b0714614427f810e01ec34284330a461414000842f0a6e0b444b984090aa60a2c12780d101e602ec0aa88030eee0a1408b85cd0c6e0eb41df82638ff213bc051839c83971a1403d8087038a0d7443b812b010e04cc342807b09e210cc2918505000210bc29b830f0aa60a2c12780d101e605543c88777101e089c142858b022e174436a8757009e06620e2c02f0a561592043c41b0866148c10f808681d72b3409a81330312111422e81c50e39021e03d854902661a142788acd0866148c28281350a6e021c075812b0396098c2c28289102e1a9434d85d1023601646d381b710de145c13b82af037a09fc0f0879f07d21cba13fc75d07d21c9a131c505000204cc3d887eb0f221bec39e827f04b209dc1138263128205043bb807f054201a446f42638fd604ac09a8d6f101e29ec2e4811b00b201a40db8776839703ac03d8685159a10cc29180010a6e072c3f586fb04ee0abc63481d31ade04c43bb807f04c301a447c41cb8866148c28281550512205c06886a50ba2046c02c8da110de20fc41d40eb82661a1403d84f1159a10cc2918505000214dc07387230dbe1c3c381828104ee15bc157869b01d61bf463481d303be35bc03f81310e021ab403088f881d706f42c2828101320fa2043c4330a4602ec03d85490a0a000429b80eb04c2072c0438505026a14dc144881701a61a943cf85d103c2046c3ae80591b4e06da0e5c5370a0a03ac05d84330a4600040aa808781ce0a042b786a30b2e1c3c09a80010026003c37e86ad00f20d940e58da7036e021c030870084c3141403d85490d0a2b3429b80eb10061c8c3d887eb04fe09740698261083a0efc2e187f9012613bc5b282fb074109862a487b101a609fc40181170b9a18dc28282d9075903ae07588030e461ec43f587c704fe034c16983c1022e0eb431b85cc81d7098c075879d04c21c2a131c7170f4a0986069815481d700041e080eb01ce1c3c14082d30c0215ba075c3c102aa205c06986a10f3e18dc5a4407b8d0a10cc2918505085e14dc2a7854d051601ec2048b3504c203ac16582e904c61f1440087210fce))) (q (q (ReplayFast.packedGroup 6 0x9c476f40878332076461f40858d3a0ad400280170046324a03dc1f311c1018614c82930171014e0058902809f013c1c7808500b209fc03d842f04be014c0f7836a80a704d4030404f871e021402c80530112013c13f807b026a10bc29b841107ba06dc39387010ec61dc419481310eee1d4c1b18cf50d46184c54984c30ebe11142248773001e08b2042c07b081e09fc03d8001010e0214208825f01ba01fc14681ca81bb04d40db8314810b021c029827f00f6000421784070822097c1e38dfd191a1324380807f0ec61ddc15381bd03c60a2412786b301a20d9408c85cf0b2e021401683330689021e13f807b026a000421780870386101c208825f050607bc6fe828d01ba075c1b481b2838701ec21783dc810f01ec21783dd000209fc043807f03620ba424b807b0a6e12bc203825f078e093c15780d1159a0922043c07b026a10bc12f83dd03de01861468db480a701ec217819f03de000413f819f071e01fc030808900f610bc20384110656097c1e38dfd03860c5402983c7009e10a400084c9054e385404381c90f9e04420e1c053000209fc0cf807f009e10cc214813306660cc40e182c511f204c426484c7054e0ab40f1845b049e21b427f41c388522c9c27784671062070c47b43458266237c479896f112d01860cf807b085e01840f7c40f082212ea030c08900c105460c688b280c303141d082cb033e013c13f807b081e097c0f7815100c20d1437f80690e950d16194818d116604e40aa808f0c69022613f807b00020d14044819f081e104403f8f37026223e4194801105c2002451b43a185960d7e09989b883930ddc0e483ab031a1d1c193832d1225072648c896f1165022603d8001085e02241f38dfc811309fc1af8701009e1cfc1a2807b0a6e103c20887630eee0a2479b8771026207241b185710d46165c30984c3088a0efc09a8133078e0ccc01680890d66077c0258189054a021a1afc345026a074c0da828d04bd0d1603d840f074210bc25d81d304be0f1c14682af030e34e214fc3df0e7613743c6428380f610bc20783c70792021a124c2490e1a1f5c2348cf484930a0c12481190b9e174431286a50ae21fac1a2880885071c3c38c83f7068a0c043548622849304ac14f828905061fac40988090f360d7c1248233079e1b721efc4e30e750f7620784110969021e13f807b0002101c04343c9851a12ea1e3c32b04d6097a1e1c77f094a1d62043c08704bd0efe245876087570b2c44b43778266237a1b5cd1506510d861378376862b04c447c405380a6097a13ac00d0171097e03d8433085e101c28541cf865223e20aac7590efe01a4381405380a609ac19540538aca0caa027c27f00f610cc000842f108e013c0248053080e1044195855301e609d4588800f01710186382879500d21d6a029c27f00a6006c12f81cf02a9014e423804f0092013412f8315011601ec2178053081e10441958061128212e409881c314a90c5603d8acd077614ca12fc04f085209fc03d8433085e097c232800d030e101c2088553170a02e213dc905025a1d8a12fc9410655018609a8061036d07be39780690df9073e11880b88387097c2234061886604d42178da510ea15ec4a084b4809f04cc195894104ea013c6b6842f0972105425b404f80f6103c0278445065609d44a0827f026a00040998079036e0ca41d0813111d6242c13d8197176a0ab40ec8d93044624a410b86b70b521e62027c27f026a04cc02781d9031208c468e404f84f60cac13a884704fe01ec2198001085e0e84030804f080e03cc639406186c2214c1958941039e0e3c423827f002a0e840988001005a01ec219842f062a101c2a98f5901a202d41dc836b038616942e480610ec61c3c02e87ba80c3000403b81350266018436281ef12490dae0008077026a1acc1d586ba8387070c1b2836b0fc10eae35b815100c21b121d0c41100f50e3e207807a86c30cac4a0827f00f604d4000842f06c20da46d2840f09710da61ad807886c30cac4a0807b085e15ec20784b4839f0cac13a8941108e00b409986af1ada1ce41b581cf04fe1bf429b872700ba02142d2869b0b920d842a385450e521cd406c87ba86c332bc67a873c865701ec219842f080e1642194c0610e1e1aec02e8762861f0a640da42f384c629c44ac89c085df156c2fc42e9800210bc0d48c5885970684062428f826a14fa03dc07b04ff10cc217840d083209fc2a6828f04d6047c12742a188ae1e0a13fc433085e103420c855284f704cc1518eb484bf097c405844b0f85097e224844d0f81070e04481cf03861dc212ec231047a02f212cc083003109261a283f718010186124870100c21ab2124c06900be1aca0f8cacd026a04cc22e808283df0594470407b80f603020e5c135000206d40db81d500f1055609a81331e1d01ee5f8807b052e04d42bb8222825b03147b388ec810f03cc127407b810e07bc401828902aa072c03d8433085e04cc06282170f2e02ec11980ff0a9e154c41081f10f0e04b4105c00b136107c609a823304460a8c07f87a5026608bc53a820909ee1bcc04987ed07fe2a42096c13500f607bc0e58155018a085c3cb80bb0466088c15382a301fe26543b5808710060a240998537032e04b20f7c1550396021c03d8433026a10bc09985370182265405d823301fe088c2a7855304f6) (ReplayFast.packedGroup 6 0x131c22d851d04460a9c26440d5878a129411a4069809e08443cf80d5000210bc18c82610eba101c3d28b3507c2102c20687b1097624e40738069122a247c1d281e084c310bc00080d50632102c2038001085e035418c840d06f9035618e80d5080e102c130837d82820302130c0d5009e102c20388210002084418e80e70f3e04d4217875d097624e40348dda81ab0e9c2088061009e08443d3879f00020c7407381350f62098414481b7152a050424b8793022e1a942e880d4822f013c10887a7025a10cc09a85710ae614e428282170a121ebc24d87ad09c20df206ac1351aba0a2402782110236045c02f80d50d721ba4007800d17da04321d3c04f042210cc1bf82550f4d0c760278211081a1e9c0308255038710cc059837e80c3013c1088001085e070c1d383cb00c212ec18e879f01ce24e420687a714c2290c1ed898080c304d421781b700c2281a18ec3cb038610bc18e84bb05010f2e20c833b882202ea18ec12d009e031419d8247149223fc590831c874f070c096842f022602ec05c84070822050425d826105020c84123833b92f6233c165831c864303140278987164203643b6431d86821d8a0a0c135085e06dc6ae8a95028212d2130c04f04221e7c217875d097624e413042f3848e233a140c12d009e26041238a6084ab013c0e2884f130d07166cb804f10a1070e000842f063236e4378412d885e070c0e2819f04aa04b418e840b097509560e2819f0386000431341c58386101c0e18409009e084412a87a50f3e0b640e281c284ab070c219828105e60c74206832104aa14744ca42558b12013c09a8acd074e075c12a83cb005e15742b1852b0546088c19d43cb966a013c10883a9009e15941e2853b0a0e20021e2c80305a61f1a1d3c1c3085e103425a81cb0526030219dc86b03850c8602782f3063a2cd42b2876305b21daa18ec40903850bce20381c28503102c0e142358ec61dac169875e8387070c09a82811e9208d2140c42f00020d2418c4235838608d42c4804f042226242b28a6d07b21e9a11ac433000210bc6fe837e8387070c2048a13132e16240278211086604d4207837f0b4a1e9c2b2835706aa04b40db876c8387013c0e183f3142603140058589009e08442d287a7151e15920e1c4c10b1208d402782110386165c14082f30f4e0f6c4b9898885e710cc1be8381009e15946e882e0850310cc65f8a6a846b11dc50941c386da0f44205840d080e25cc4c88a13070213042c4804f042211dc0e188030f4a1f6c38b85850502159429d812b067e0cec400831d09de1ffc5aa8ca906420f2c1e241c38b1211dc1c084c105e6013c1088433000208d4282851d159a070c5b282fd0752141c2c3859b01ce1e7409582d307820e9c31b8d551559141e02782110f5e1f1416985648387162423b84c1009e08440e1831d0752165428387ae8b2b013c10885890752130423b85950aae29c22cdc04f0a0f16542b243a98f3e1fac29d87e6863b013c2ae4235870216240278211139a0c743cf87eb0a76143428387e70f2a1f9411a84e0863b162423b84c10b2a224c44a8ab319520c7419083a88b2b0b4c65444c1941e0bce2c4804f042216541798a13098216942cd87a68b4b0f541ed898a8b37013c09a89d500162fac2b2453d80161592260c589009e10cc099810909822514107859b0b4a1e2429e855d0f1d16964b589448b37162402782110f4e1de41ed81f913190bce027843307e6101c08489731856165c099820f009e08442b282f30ef1165e09a8f488b2b04cc4d6458b885e12ec13d4589809e287a2bdc51d1d1a148a189c47b069e0c4a2bbc24703d115be1a48bea813f0e4c04f82ce834323cc0d089da8adb27740d088f4875f013c58542df875e378416f456594223a6c4bc455987260de22a4cacb1ae1151e70680ae8a7f05941f54535833e305a298ce0317ad107e310841e8a53135c084434b86962a3a28cc32d057d145e5298557149d142e5178503963625da27ccc6d1b4905be44b818d11bd05b60b6816f055d13de0b6816f087e3cec10182ae89e30bd45db44dd86461252261c4d10ab613ea255c4711dfd0fee2b483fa89532e947528b448947109c7b544a181962f1c0b8848d802a01b45ff448b874a2e52244c1751abd11a60148d7c88cf20942104461809e2c4a22ec38705ad11361c08c608897057c539444987ae2bc2223c4711985107e3068c36849f0a34607824e84cb0994588441d809a2e1a1d4c2d307820ea2202c02500fd100e41e8158880300847b043ff884a108c62243f582b605740af819f07e9026e5f783a30716026a1fec23d1a810fee23684a887eb12ac5d88cf087d7085c38343e988e23bc21efc38b161a31941d1852519fa30421e4c3f100290f1e1eb8eb2877f317451443bd9c0a2f0216ec43705b90ece2388bc087573db447743a18816070a1c7cc9509f50dae1de8ca3082e20fa1b2c00711dd0d8e44f88a7048e22e20eac1d103aa38820ffc2210181033e0ff80ce84f70d7413d4345851215b2195c38b16f10ba623b8d90853f11dc60e428387020a7a13fc4731e45097e17b8e2a84930ad4799422d9c92350a0f1c4771569046e144811a839300a467041c3899e3b7207ec47901f906f626b83b2808f011c4434035806a21fa08cc4d11db5037623d8f40811314ac267843709f2)) (q (ReplayFast.packedGroup 6 0x12ec09a8dda806700040e280b100c20454078804f086601a409a823304461474038807f0282106c1f280cb085e12ec1ce852b006603940ee80b680670714065806100e2013c03480b108360f941cd8001022a03c403f8141085e12ec01982ab0222023c02a8329058a3a4c18a4033809e10cc0348135038a08cc111851d00c201c4058841b07ca032c1ce84f50a56000408a80f100fe050459a82770b1610bc25d8133055e132c0828131012222cc199828100f600ca08ac04f086601a409a81c50466088c28e807100fe050459a82770b160184058841b07ca0f44065842f097604cc12181170c6a04541c0839d0a56132c098828100f62ba448f4115809e10cc034851d00e201fc0a08b35038a09dc2c580b1019610bc25d812d085204cc280857b018a031c0aa80ff8502098c1658234818f07140658071085e01a403f81410976013c59a8377117e3e040638914818b01c403f806902820714058842f0976116c00780b78262073a034c1c50466018400080b1081603dc0798117165d013e03f8071085e10442038413009e018400080f7141212ec0348329022e132418a4069838a09dc03f84070826013c030800101ee2824038842f082212ec06282e104f601a4079826914ea045c2148133012200345af826d07760ec4264839b02620a0405b88e0818b07142038413009e018400080f7141201c4062800f0651031603f81c5080e104c030800101ee0ddc1d883bb00d203cc1348a75025a10cc21480cb016e0e741cd84fb05f613b205bc061038a104c000840701ee01a4079826914ea01c42178411009e282425d807f025a10cc214850116b622fc06280c7124d01fe0388061009e000403f8413080e101450480f680ff071403f800f04a901fe0e2812d00e2018400080ff00fe2b34169812304aa03dc202800d081626540388061080a065402c84330a0a148c0e183f1092e095c13782f30b0e04ac0e380b70e161f1c3ce853b068901fe07f8061086601fc28e840b173d01fe0388061000204540e5812100fd072e08a8293050504560e2828304660a3c0f040ff81fe01c4030804f086604745c689951412102c28e40ff822e01a402c812d00e20184068804f04e6048c0f88405051a072c2578b1504a2125c12b8267050603fc28282f30b0e04ac0e380b70ef61c2c3e3872b022a1d120e3c07100c203443f5870f0efe1cbc08a874a82570184068871710061e1c3a78733022b04ac08a8289044e071c60242f380e21f9c3e28801016f0f0405b42839726018208bc04f022d09ce0388061009e0004217812300f210141468a090396102c68141c5850607120cac13304e601240ca41c580c2013c00081c501e603dc1348251051602e2169c06100023dc2141c11f00c104b6027812d0ac50a06038815506be07cc4a8407b80f6231a13bc07100c200042178f5c84c30cf4658425580e201840008b88838b101c05d412d80c2000413b826b1ee101c62078071025a09a40e240338d6a1d04019877c838b0184000811f081203ca096c061009e047c5878070818b0a0c06287828237210407b4117854e0aac12840c585061cec26f87f280e301840008409082e03da034c04f054a0aa4128406180e2013c0308069018a01c40278a8f0a79039e61080ac818f0f0c3c8406986ae01a205bc2d3068e18e41d64071809e084403880c70f6215fc05b40c7816e0184027821100e2141424b80590002049c07382891dc501c6038812700c101c6027821100e21ec406384111329031e00080b7018e0182038c001016e018403880c786b601fa038c001009e0844073806100b204d40e280710f26046c2e685b50526265411180b5159a15443d683cf018d01c6000804f0422039c14480b7092e018402c850d0a12046c3d287ad0ba22b34352812d06d201c42038d77022d0716000804f0422039c14480b7092e018402c8ee2816f018409380b7038a030403081270385078609a8bf2838b013c10880b7086610241bf87a700c20d4412a41c3800201fc14981ca816f013c10884110f62104c20780b70eba072c153879f0386127c26487aa8387013c10880b70eba103c20981cb05261e4c15284110f6200040738289080e10bc6fe806100b2045c35280d98ba2046a05bc061033e036405b812c81b3067c030804f0422036436880b3025b0004207807e81b3030c54240a3801625e2030c061038501a64cb856480c304b4030804f0422031403480a3081207143d3824701ab001c47f40a3825a018420480a3048e013c47f8061026a105c1a781b705020b2c1908700814701840348409018a013c10881350f4e0d3c0db875d01460f645908a60814704d42b68a4c80d301842198d1a80c304b4027813300c201a406a81e104c23b3412380d907e610344c8870f01a61bbc1b080a30efe07cc4ab426183c20354027826107e609543ee4261809e261c0998961025a0844219899104c21dfc2b083a907622a62130c1f303ea24b41ca898283c301a40278a8f0aca035409681e1119e0cfc4bd41e1809e091c524833f11fd070e78680c481b31f7406a806900c2036412a81c30e1d035606a842f00020c64034812d009e102c20684070182050425d876305020b2c17988fe81ab10bc000831900d201840278433026a101c59a840b081a15940608233028212ec140813101aa) (ReplayFast.packedGroup 6 0xef619e863a85eb16b41de42df89b20bd416f44f59ad22522277c3a3107d13b60c48a7289bf0aac66385ea89af0ed441f40418c960bec02041db8aea135423c81da894b0f5c1b98adf0949132e1d98a20898335a451b43bd80160ef2150c479054107c623881f0895b084c61143bd9e36026c00388f311e2026c1de44a5942228e46ea8a3a893f0e64056448987120e1c4af445b92be250c56b44558702178a21ac00b146510ce1c38c9a885f28e42418a10885325e41a5898088370e240f98b4c87d326c41a589b88137002c04d83e888270e2456b409b88fa36ec04d89b088170e2473343e981363c4a1b7c38106de151a1f2c35316e50f1668b84111afd026e005809a859322f433788fa850f07b401d409b80f60c4c3418287029e0f142228165000e0b24477800105ee23ec07f809b11790b26341834b112e0cb416443c58d06001c6b488f68593225c16488f887732c7406f4345856a0b4a189c2b5104e0b6601380048593063425f846d0bad0a1e1438a330d063c6a143cc4b0856209a133c2c90625096e1c082668457062c74e41c584b60a1a0a0c53118ee2de2096c2b106520d12051c0a3028225ec4b0822112ea11c472b812d125905064c283e512f60b6411583c505b2028c4bd81c5028225844be89751cae0ee449643c585b20f94051897b038a05044b083e900d2108457383c5194e0e94497898887d3050441b897c878b24c472b898e84570db40e2822b194a261a16cc141014625ec1e283e5130a25844ba82d91cea24b216cc47112c20b641b683291b622604173822b12f2183c60443e592f625844ba80a302820f944c181f507d10f9623883e51cae24b21f2c43d08e20e5c1678a9f0636186c4038339151d0f160a080a312f625f441b897508e20b644b043b9872633aa16ccef9130505060a0897682ab11d41d4414185b205040aa80a312f611c479f892d075b088470f42d98282028c05f8978828305540a0896112ee25ec05183ad0772269c4bd83d508ee10845588ae705b2329a1dcc3a50412263c7a580091346237469181c5042633347788105070207b46308930875b028c4bd83b91cde267c60f83ac877311c41d284210c222b9c7a68ccd196a0dd41c083d1060226044ba8983077225fa180c2eb19320c0467f43b989a210dc0bb8ef103da13fc280852d0ab6146c5ed43ad934205ec5dd83ac87530cf47a582d706de2ac20a0c979028225da0e7c3d50ca102561a0809482ab25f40aa80a301cb0edc072415592f60ea40aa8993133a30bc737899882ab26144bb897b075205544bd80a307520f141dc8471056e25a4210860b1862258c6488615039e22721dcc1c50cb2164c28883b509a60ee47588980878b13641d4897b12ee14440aa43a992ee0f141d480a307ca26120f2c5db0be2079409e43e592f607144c3897908420c8c57e861f1716317c1f288cf183226021f2c33d079714d425643c59c2e25f21e1c17b1ead0ee64c3898312ea04840fa8e0687530ea44be43ad8012236a1d4c97712f611c40a343a7867a02521d0c31d1e190e76205857a86fb07d41c38ae886ef07cc0f3435f89ae0edc1d0837e800300046b24085800202121a3c00117510d1600086a68653000460a424980020922074c00101d10c860008cbc863b00047ad431580021a72182c00116f50bce0008d9c85a7000455142cd80023092165c00118e10b160008c6e854300045fb428f80022eaa144c00116790a0e0008b7685030004331427b80022d5a13bc00116b90016000800484e7000421a426d9972325a133cab9059d028e051896c84c70e0458c41e387020c120cac33d03c5028e0ca825f0145095623b8d3a846b025419c8c5b194d08be06580ad0702371a104c477074a32920f8c32318bd07861928b5483bb11dc61841cf80022a8c46541cb99520e0402741c78c9e10842698c84838b11dc4c340c7876a031a0e1c325187106564bb896d0282028a0aac97f1cde25e20a3c4d918750506617897a826b0e2c0fb8f1682670e041764131887e383a096c3bb16c104ae32c864f1952164c323838108aa04f2091c38703ea38646ec412182b2056c0cf82130cca2c046ca411f824a01da009c2071b62004c08741179ac6155c18d8bfb09d101a6000843d0562032c0028397059e2e8c056826f00d10456000844116ea0b3415881470009044617b80fe808301047b9410f872e02b201fc183180e00fc627883500de0c5a082c1f307122d9a07fcf7317da03fc0ef8231031103fe1dc8b60816f000405b40e589ae0884392840b0a4501ae2ac840d107d00f6000883f019600145b08295002a08bc111806b01520ab401e8a72818f20842e940c586ae0b8205bc43715390296314883e81230004592407f8442243203dc00116a101c60008b5d091220f47b582af02ae08e42464069808a043a030c08f02ea0052027c3b506f10006030804f000200ce08f80c0800301c4217806900fe050425d8001054e00cc26481308067071405880010466032c09982a3041201c403f80690282013c59a82770b1610bc25d828100f50006038807f00d205040278b35038a09dc2c580610162106c1f280cb085e12ec119812d086610a409a80010266088c28e811501e200cc04885010af62c6406282a101fe031a048c133014901ee03f8071009e2cd421780690282))))) (q (q (q (ReplayFast.packedGroup 6 0x7540ee834906b230d4517435988ee031c61a89af1df228aa0eec1dd186211d45308355167d0d262908e0e83ab06f46258e170692031c617835903aa149c2388b3f067230cc1738afd0c9e2ac455f86570c920f44227804f0702121c272435984be27e21a4ca0d08ee30d461889f483ab30d44fb403f856600fc00241cd855607520b5c1cd02d50bd611e883283f30d2459f401380263d92037c13700dd07162128d82825701bc4da40ff9d4a0f3205bc9b100df01bc04d80ff1482002c07f80b700de0bd452584d9056e28d41418c35197e0ed451383d103f23cba07fc5ad025605940e280b700de026c0a7800b06b2085c6f981ed129a28cc06580ff05ee02b41c0882c86b302dc528800b025602dc4a6836b14650b7e1598288811b023403b412b82ca071417a809b03e6395429f85db0b6204ac1ac800b151a31d416f80a286b304ac05b809b147d0b7e62582b714760b4c6808f1911550a1e2358272825707140b2812a84b70b4c45441c5801607146258a10838b02dc50a412b88e22fa2062c3d708e20312088c3d7018b096c57240b780160bd40958347004a031416f82b105a6044403781c505ee2edc22d8287016e22cc23a8370850f0bd40958165018a01bc0a7828709110716143894900d228e40fa847103890446062812b05be0594037809b029e28c417b81111942252c1f58a4685bf01bc062812b013629040a78287129e044451a428788e20dc20fcc475146a0b9452a412b82560b7c4548161063a0bd2095c00b06b204ac17a809b01220094143412b877e0d6416f82f51156007c0b280c505a633940fc80b70862032c67782e708e204ac21743bf80160bd403782df077e28d20fcc1f3071207e21acc2df05ea026c456831d0a350b7e00582df05ea026c1ac8a2105660a2426580a286b30b7c1ac84a489e3322451b44a580de28d46178a2685bf002c16f8165018a0bd404d84a50983288c5188bb705ca3b1417383a3148e2bb410b83eb070237cc176c2ed1295129616f809b1446322452142df80de026c520428385a622c2062c00b05be01bc17a809b1426284450b827702ca229c25285d508d63c7417282830746031450d44a58136284c17a8277114e01bc50b8165029e122617b8111176e2bec4a8445b829e044220fc3d701450efe18e88b085bf283c16f82f501362f740518025012228421acc47119b50b7e04d8a12818b0e2c33b8c1080df0bd403782c5018a01bc17a8263804a0d1a062c2f500de0314012809102c3002c51040c585be0bd4037802502c20014048809b00160314045833504c61ac2062cb390646031219ac02502023a9a073c11d0196039c5a142df80160bd4037802501361432131c31b0316032c19a41618016058417a83bf05be28940168a3306b2301c19c8262877f058417a806f077e02dc20f802506e211d422d831d011628dc1b4c11d06d1116e45583591165107e29e8a10877f0efc5078a2106b2301c17c8c0314520ce41d184751536047465083d1168230f451643bf864a0efc1c482c30c0e183430d85f3083e07cc77a8e38883f28441ac8c071e3a1a221dfc94906b2301c4a8833919650586037809b0a6e03440238a23142628fc442816112950b7e457831d146507e609e8b590bb60b9c2d88e4319dd02de4a4831d113101be00580b700de026c05182f505be28c415882d316320e0441b8439075e136408482df098222ac27a8a3908ea03ec0fc809d0b5e2b4a037c00b00de35a451940b7801602da19ac08b1c7a33ba062c33503321d2205bc2f5016e0be4062412383ea071205bca2105ea02dc03783bf02460d64603831d0672098c624838118a9048e03782f514660adc16984d9088a048c1d78e951672107c0fa8b4a877f02dc5088c4b180e0ce417a831d06b201bc131cf15196222ba091ca37115611d40e140b780de026c51f8c4b146101be04d80a300de02dc131800b08720ac417a812308c213c458c83810949098e005806f05620b3404d80a3016e048e13184c0816f002c04d852a80df002c037809b01460bd405b8122850f2f7405140b7816e0d641b68674816f11e426880b702a5048e0918287077e2882143c3d7050e11d42ee8bbf14710a1e51b8a5d063a2bcc19288b282471344091815397ba2882091cbbf08d602da037c00b01360bd40378359146101be04d8a2305ea026c2b888ad0a72026c05182f5050e15b460382f9024601bc04841238912386474f85f10b66116c091815317e915b62418a8a850f0a1c2b64571863a28c22b6c4d11b1202dc54442878ada11b40c6832d0c9e0a1c0e2456d89a228c405b846b06e2252a037c06f1ee5158626880b68aa30e9433f4547864a2bca29ec31d114d14ee1d182e71a9914e66b4853580162842298ca2d04ee22da131c47504c6302c704452b9ad228c228dc00b1461144600589488a1b024451843c187a22ada17ac00b0782001c04d82f5014623c447b81651c0a19642c98d710502225a1e0c0071ad223c20e2c659038a2b1a1b8c1f317d2054c56341c58b26054c09e416381963d7a0b0c1f3071208542ed85f11caa04fc0b18161038908563058ae705860b041b883c106e507160f381e9042a07121fbccd718a619a21e0c3f707820d9c321450985f2141e7b98e6317d913fe1c48e8483b711e426a85751d56076a27dc00711e5) (q (ReplayFast.packedGroup 6 0x6e477f40fd85d200e40e48a2313b6290c4d98e4f129603f403a42e98566018401c897b04f6288c4ed89b3115a0b746448a40839313b401cc25f0071029610384a480730ba41ab81c9014a00e4159827b000e024401288ff060a225a174c03d06ae0acc0e4827b014a22bc78083be839302941ab803900c207244c383a105d20c9444f41c9807a01844be40a586ae00e41598005014a09ec01283b5000e07221dac4210c16001c5dc8896814b11c4030803906ae104c1d084210c16029444f84ff12590296030803906ae0ed42098ad30bde032c1b580a5074632d43438381015a07b41038c631349104e01e897c876b00e403080a300de0acc1448f1286af0d5c01c82b3000a00941b2435780c225da1a4c32705d100e66178038860b0c94174403993ae30bc01c40759de210840f6844d1c31016e33883b48073016c01c8074837337d40658691034e038e0818205015101d60308e0f014626bc2388e0f02423bc404881ed019602b4054838101c613bc343405b80720d247078061014611c4159827b007a0efc45740398072016c6178061094600944bb403988e200e402dcc2f13ad00e6159807504f600e421f8171037a056c06580b5166a0ce45fc833902e2056c1098abf158e122419381f7117500e603a8039185e26ba01cc2b304f630bc454818d064e23bc54f8cd50b3e016c01c407580c237d40518bc702e2056c1498213094601d4015406184be01841ab8a1283230e2412386e0826b07b4209406180c206440dc83571446130427a835708ce0c14522813506d6031c4a586971491031e26a80c6826b13d41ab8a47095204d2182c2b3136611ac2638a49060a091c5238ad5042e3c2c2f88dbf071216fc4a58f5506dd131e235866c8983064426081b9832201841ab8a23037213321e1cbcb03d106e61ab84f508d6276c6658dd308de3baa0c8c061098e13f40c884f506ae119c4d983c3037104d627a8357148e029410b8135129506e63278aa9148a06e42958a4719420dac1738e2d129514ae5d38a430cb217cc0038c6311e607b418e814d115a062c74b44fd898e01841ab84cd93b6383c4d944c786ae13d427e806f032206e6524824707b22b74523836b1e3e252a091c0f917450186091806106ae13d451184c10372001c7438e05176e14ec17244a9842e0e8c25444c180de20ba091c12306ae288c1e181b888cf26cc01f8a408787119c27a41b99cf226ca091c061024601841ab84f503720b4452284371482059400384c111e506e61ab84f500de0344108812300de034401e83f3148629145248437048e0f6452084c7097e2192030c35700c2276c74380fd9bea1a440d382ab05ba20bc26680fc83230d5c511406186ae13f403089f1135613d41ab843f08ce281203ec1ed1791018616e842306ae0344030807d1366128c0b8802b035a056c1098df500eb353c7508bc880c30d5c4d9817102b62f1c25180d10566018401581bd00ea0f0a030cbc702e2056c14984a3087e007c0308c0f0372024c6fa819080c32f1c0b8815b05260acc0028357003e06e403085218196252a286cc61129513f627a835713b6288c77884211cae07b470c844d129513d61ab84ed807a28fa26bc34119390d5e12f8356878702d459a435986b20e8c5de43b592a63d4a1abc3b306ad0bd626f84ed05ea29ca1bccd4900c20aba1abcc2f069300f451243119c1e275a01ec3b5166a0d5c01e42e3855a06d2143c18d1351086e1ca853309f905f60be814883f30b741e141e594ca2fd44df41d5864a16e20e5c3db172d06f65e38171091a0012090c9af128e395c507403d83f200f40ea88f2818f0acc143404f929607dc522403d800e07544ed8349186a075401e834b142600f41a581d511e600f402781d5069626ca027c03d03aa013c1a582e2809f013c01e8537018e07541a58a4503ea20bc778404f83aa00f41a58c4b149100f601e88ed007a013c00389d4807b013c01e88df000e26a201ec04f007a23e400389e080cb07cc2bb403d809e086c625803d11fe11cc19081bd11c6233c76788fc807b013c10d8065056606f400284730cb2001c2f98f63048e07a40f9803d127901960278c4b000e279a027c21b1896013c50c82b3000a287c2398a0f18662cfc17383110395013e02788df009e23e4027821b18960c8447f88cf08e6091c0638ac911f5013e10d82d1009e0fa4027821b18960acc0de8321000a08444df8ed100ca26f2027c21b1896013c168832100f6298421482471166031c4348a5c809f086c62582b3037a0c84002821106f2135c0908985048e30cc59f80c705ce0c44531804f03ea0e0466881e4824311cc090865902be164c09e81f500ca031c4c1406588e615a41238abb042605740cf8c8b0cca0a6414d806510c1135e28584731592031c5154379818e29942368ef885c7001c4ed421b989607541da82e3166a0b9c20483790702288c160860b148632ec524403d876a0acc26b8b6116d6086c01e44e5848e0f6c72e41d59896075417f8dc9186a30c447744cb9ca228ba252c2c7015d12265ea889a858f052c163814c83f707ec595445b88ee28ba217c47508ee29821f5c2ff08ee24aa0eac00703a9069e15781a708050efe1928c2683ab312c0ea435987b62e64123861d0bde1a3c6e041d583aa07746188c35141d077623b8a1e83ab) (ReplayFast.packedGroup 6 0x39c04681a38d8e009408e8df51a8e25c2046c4210c3e182c131808d116628a432682d51a6502360128a9707a20474046806c81cf2b4c2f78263148e288c66683890702039c4a5406d823a01b45cf419581c6348c109803108f206bc7a889b308e2065468385670aea2b4c4de8681074a14520cacc1901c504161f3835081b3293475b894c80e72544644894e80db37ec5e94031806201b47a880c280db01b412880311ea2028c082853907e608440398d23042606bc24b8059029e294c50a8a3f048e13941ed81eb10c617b41428b030346150c06c85e680e7084429c83f300e60b4c5298a15147e091c1ed87a880e728cc03988af149a098451f407394a6289450a8247159201a4527406d936a00c60188f5100c100c61288f5107e600c40368d230422084c0398f290d5615943d482d31462284445581eb0c820c2a039cf5104a201b40518d23042601cc6c58195041213f42f88ee5143906565098195148d01ce7a88251014629244178e7e80db09447a883f30062084403686ab014615943d48a3d05a628c40ea88aa80db00c42568f510956094410883f3020a01b405183d900e60a7c00f80050f52091c10e8a18853f0f6410e8a1906ae290a10ec3a705ae17741c08a4503cb088436940738916291c1d48a5e80db3d4412883cd014500c61bb81e504a23d441f98059029e08440188497035e348c051821300da284450981dd1b52154450e406d87b2091c72e8863050a068c6cf85e680630414128853d1ea2143c10881e5014600c450c8a11074e284a018c24709560fcc10e829f06ae2884455834707b236a4039806d03fe20ac1d1819d0cce18ac0188efa86af091c1ab88b306b22b2426788b486af091c27e85db0be207ac109815b02be35c214fca23159201a4522421d848e0f642558357053e28dc10e8a3a853f091c27e85f103d207b414f855114bd0a7e12383d9067a206c54d829f0c3a16f41b743579462290c1ab8a4683cb04141288f51145e28f44c38a49143e0f5c1e68d231b16084c53383a506ea18c42f9806903c9143e10883f3003e09dc002850b0a1e1ea229ec3770a7a362c256453d84a226fc4d689bd136225841d280e31cb236fa10ec569160a219c1d184190b06087406045399ea23c02128c251020907760ee8a1284a3047412843fd87fa05e4685425184a214ae203883e820b04141bbc31500c106960328e5b15d504160828a33020a28f47a88a3107aa25244d88a1103e60694051856500ca36f42f883890b7e28845758277115506960828f511462252451e8aaf04c62882082cf51020a06940518377136a28fc4a68a53142a01942f8861f1036362c5264377820a3d440d280a306ee362c1e683d90a7a14ac55b89508a5713f42f880651d5e286227ec61f15ce39f45cc43cd94923d0c53043779b16038a0d2cf51034a3c044da84fd129906960828f51034a028c1e68d230a560ddc4aa8a6708ee395c50e452b948e2924417848a879b0f34217855114be0e9c53343cd948e292477f848a86ef0e941e686310be6084c793895706ee287a0d2c10501c625844de89bf1a460e941098dbf135906561d28dbe820b069429c8f510a5600941a3825107a2101c5c98213020a3c0c4a68e371429041629f810512a2255c0ca8954820b04142b683770be22b9c6538d7b074a28b22b6ca19032a2872082ca67143e0414517453f948e252c5098a23020b0e94082453d9dfe252c72b8a1284a304740128251173d069608e83bb03fd02360d2808c8a77022c00a453981c614ae0d78e4b1776348c3638025023a13b403b8407001a210a290c2d3115d13f672b8a1489f711bc53044f59cae2522128c25101e513b607b8b2f01e5137624b84cd095a13744da846d135e373449941f983f2300c5bf8c411219137612f84ac898f0f6c26344cd81c600f44d844c78616349c575427f8aaa09fa260c2b51ed512b607189b088d70adc16943cb870e399a1acc33d06b10bc61ea82f117fa2b921abc3d9048e3cc2071c9b908d6038c1ab83cb1366307c4d743cb885636aa1abcdab095a0d5c23580e31e8a0f2c07289bc879726cc19e89bf135e0adc16988a1064a320464c8619079626da256cdab01c612a615b82d887972e2c1e5425184d237e412844a587020f4414840e39372038c4da43a182f6325a071cf45074211d40718e7f12c1038e23589af074211d425280e31b55129623589af074211d44998389095212944de44a988ea3332070c4ad01c11226065890d02f6305c10e85a10029038e0658843074637d43638d49196a122415780e313850e861d089b2894b26bc11082d71e7e0e0427586d31265122608e80cb1686084c10e82190d8e1ed408182ae88d726e41d089b308ea0cf400488df04ee2f544504351804e0d44773446787023542084c4d30211113615882d888270ad413d43b5856a00a47b543a180120c5446f4357937e11cc4dc42e9870234aa0e4c55509b900e617f803880c30184509825f00c230bc50741b9807a030e50a8061807201844bd81b9018506f656386731951030e03a8061007225ec09b803d056609ec51f89db099a05c40de843f02b6030c52282130d32148203ac25f007201844bd807503730acc14484fa81fb0634567407581fa072401c8a2313b626cc01c806112f6393c4a58dd3148a01d42358ccb09a2))) (q (q (ReplayFast.packedGroup 6 0x141c17383f508da06f610981bc8187030c03d88ae839300dc51088ab0b5a28cc0bac07b1462032c0ba8a390102068e10287a082eb032c26d83871bda2e946718373074625e41e88b611ebe19a410c8e0a8103032c6fa8378806f00dc2d6806108fa02040658df51a92048c15586c902ea0f24201412389a20abc102855b188e09a40544081819637d41cc8cec806f16b45198a21006e0c840408a3916fe28d4065802d1bea352459c832d191228dc0d382ab040a29cc054815f01f239dc6b84081819600b426d81f509be29cc0af813d1be6176c1098ae7196e2d8201bca31064a23c401680cb006e28dc3488df5034e0aac539815f086628e410280a9015a040c1c08449014500de065832508ea0d041848aab0c2e0b9c2ce8aa9002e0b0c0408381024600da0cac03d146211a44bc4153804e284a097c03101ca01b2084cd8b00db01b42d6803080db0424018803d142201b417f810903ba00c415b8195025e2eec0af82d302a504be03682ff0212077409780a30842187c50f881b1431065608489ac82a300f4508410982a22eec0af8d230426042403682ff00620adc09780a3105e2aec12382d30baa22e20aec3c10cdd054603682ff006200f409780a302a228ec51e8a370aca072a0a8c03100da0bfc084812f01460adc0ca8151056e0b4c21784210c3e20dc337815d07a2206c0ff419580da10bc01882ff0212072432c859315a617bc09780a3056e06544a98577034604fa0cac8370329072603682ff006204bc051847f021200f415b81af02a228f47198a3882a310bc54f861b05a6072440d815083933be453241af856e134c21b82728347063416988b8832b10bc0908e571cde253a0a8ca5d1166054463e415d885e298445c8261145d0426036847105fe00c401e84ad1a46084c084812f858a00c2084c0a31d9a2aea036c12f142604245dd815f1a46084c03687b902b90426018806d025e00f40848a13032a3a1c32c41958b2600c415b81f505a6077a036c06d025e2912084c0e3139101b60e4810900da068c509410980da068c0848031056e08740d78d23177611e41668e4b0426057c68387071be607b40ca8ea90cde151410d421d80da068c743806d034604240cac031007a28c401886590b2610843058a9f0cb60adc16988ad065a18540ca410982120ca451141099d0e00c432c85931446042413b81f303bf3da445641c980da26cc0d1c42b006101b60e4806d1ea206bc018882f182e068a0e4cf51142605740368f511776057c691821300621c1c084ca230212252a0aecf51136501b6036815d025e00c425581a3807a0adc3278aa91462290416986151159067e23684fa82bb00c426982b7086e09cc23f812f895200c2036c06d025e12ac01881c9034629fc5418a69150229f472b83fb15fa256c0cf867d16d63b640ae41c9825e00c426982b7086e11fc13941a3906e00c2097c0310346358409741a38062393451681a3024104be26982b7087a09cc21e839109a63b542b18271055214cc09741a38cde0f441f7850b145e2e5c514406d899a00c603680310d0601820cac18d1ae21464520849302be0b9c21b84bd08c903f62c68d7880db01b450a80fd00da3d445198a3f035e06545128e6f182e292a0cac9b51776057c691821300620ca43dc8a4e81ff217c6738c8081fb01b47a88a331d0e03f45268a3f144a193c1918261155239bc15f88af14960b9c1d040fd9d0e09dc5268a3f115e0cf45ea40e7867a1932036c06d1ea200c40738a11142626b423880ff143603f45dd815f04ee054e2ea88a681ff2eec1948a0f1cde05ec50b40fd9ce2283a073c06d1ea2284c07380a314220f5c55b8a1881cf01b4508806d00623d445098a19067a232430f864d0346229a046cef9147101b60368f51011a00c405180e7146226c40a98d23042609dc19480f196722eb451c40e781463a1c518815307ae09dc56d88aa811b01b4018808d1776057c6918213035e392c23c8025023a01dc0ef8bd301e2039c4d887071291039e5dd81af004a047403b81df1c96040c157817b03590236036808d136228dc51c8d79090607d45658a2104ee2ce409f408d9ea23a1c012806d0062134451889b1146e023451a8e2f1cae25241a38a21090a322463c838119b222aa046c64f0cc238bc21b8e5712920d1c510848518f20e040f68cd70a022ce40e4406d832a3d44018806d1b16348c1098479035e023405180e707ae305c683856701fa11c43288ab3064e14c207ec3a501fe1452073cbbb02be348c1098479035e305c683856701ce291c5118a41074a114c33d851481cf348c10982770652291445681f501f902365dd8d23035e392c012811d00ee10140ef833909da0f44046800d017611c41d18a9a811b047401281af1c962eec03b81df17a603c469184ed02be084c23c8c171a0e06b4672854b0a8a069c6f9810304de07d41c7894280db06547a880311d0e023403680a301ce0f5c55b81ff8ca22acc514832704ee22ca073ce8714862bf432b80e7144638ec03f815f0d9a2902073c6590b26395c4a58277043a0e5c77c8a4480db3a1c2108ae7044204740ff86c907462e74036408d9ea23a1c0ca808d0146039c5238ccd0c9e0e04565821d04ee288c1c482ed1de10876456818d027e07b40f9850c81cf0f5c5c88ab714bd02367a88e870062) (ReplayFast.packedGroup 6 0x11e416880fd07fa0274087857509aa153c06c8c43100a110c422846081b311e406c80fa813b093404e410f95fa2a8447988f711fa0c045c840fd9cae03f207cc0650246007400083b501f223d207ec8c51cde230207ccdff11f20ea44794065803a0194476408188ee39fa032c01d000203e447a8081014602046e480648103233c03d8db71cae02041d688bc810323fc44b88fd07b2091c04083a515c222f458f821302262d0a07cc01d11ea000400e812301f203f40518e0502f103f647a807b08f203f45bf81ad02de225c47b8df5065a0bac0d3841b0cd60aac08788bc81fb120c47d40f98246007400080f901fa028c0bd8065123e245c2e38ab680cb2b4c31685ef1cfe246c03285771aa204cc460417b87d624ac239891881fb03f448f88d51246091c2398ad315762b242f782131242019448688c3123a372c1c086d281fb01ec0ba88f902de3cfc07e864f03da225c45e832d007505d647c847311fd03e6091801d000203e40518dff02ea05e673f88f282eb245c60f891e827b23dc47d81f51bde346207cc01d024601ec07c8b7f025b23dc6ee8cdb112d048e00e803711dd048619f864c821f032c2254037803a00dc476410387da0f12034c471142500de034883700d2007408180f11c0a00dc6db410380d220dc07cc01d1bba03c2034c069003a11c472b8ef91de207b447d88bd0196043a078cef911f501a6034801d064223ca034c01d00d201ec4794069803a23d400e80f1119e0004081806901f1040e44b88bd03e6020463c88ff0c620ca409688fb127623f2078c01d01e103e644b817911f503c60b788f901fa07d40f988bd00d223ea074ca15070e286a05fc46f143d02be72b88bc80e711ec139401d8012000600e89b1003a26b400e800100c201cc061803d136a0fa44b08ecd12c20f6405f8b97137901ce00e8001137d007600e8a11003a01cc478408d8b7a17bc057408187b2091c0d24073803a01cc000808d1e5203c40408ef9012b0adc51c866f072a03a45d14081811a0adc000801d00e603c47b58f290aca00ac065808103460252078cf2909e9038651c88371441037e1c98b07084a0b3a046c01d1466023406f4095959228e2046c01d00e600047948e57129228c40468a21060a05d4455408d803a01cc0008f291cae2524158809504f601a404640959462025451b8e571292032c6fa83470d2200ac0d38103174602a41c081ed1cf634ba039c07b003a22ac039890d0426007406f80e101e228cc0d7847b031a2ecc244894881e335845108c1702f61304014848d12f20644065894881c301cc00e890d042603c2039c01d00e628cc51a80df01c2288464788aa81c300744558001098200a441b856510d228e206fc01d000228f2039c01d000228f403988ab01be2884260802912f215941ec819106fa252451c80cb07fa1a440d38205015a02a41c080f90772354206fca3509e22882039c001003a28f42378b39169e07d40f98a391292016e1908068803b018400e807300c2037c02d8a1681bf097c50740c380520242057c62d00eb091c1ec819d01c207aa039c07500e6007660182dd02f6243417c80b5003a119403d831680e70d2c12f803d00e628945258a4d1912030a039c25f069600040398a2914c2393c4a883210852091c1ec836b14be067c31740738246393c03d8073024222642398a9f08423bc42dd8e1903da0c841c080af113e0d8c07c83d901bd01ce091813d08e610847788e1903da0e046308e4f069601ca09ecc8914b5048e517847308422b9c54f85bb1cae251c77881ed064225dc2818d5106de0672090c07b1171042e17f806081f70ff40d681a681b31344177409d8496069a01bc3af07da099c18f400180022844000825f135a018450780371436356c745805b8696286464480d9114d00de507805b03f20d2c50c8a17006e02fc50e405b807a209450a403789321082000c001136200dc03a89af136211f41f484dd03f201ec4db80bf019637d428389bd1a920b9c02d812308da06f4364405b935e00f44da89bb09d6209424c8ca8806f000412f89b08003000401b8075146239d44a44037800200dc02d8a21129207cc04e8b7f14720e3463c860d058601ec19688aa813b28844a481f305fe01ec455809d063e345c0ca838115ae16bc2ec8609027a0b0c160815f06360b9c685885d003202d469e8156813b2524510807b115607cc440803505fe14dc51983891bca16c456b821480b7000401b807b115625240f982b51ed600a44bc80fb00b628cc41b820f16720664085885680b707cc45580fb167204fc5a785db1c5216c4194809d071628e201bc25f006e0d2c01e847d129a251c02d856100e6226406cc023012100de12f834b007a00dc72780d8806f39340904001806e097c2d68a33000222ac47880370562358403d827b146a28c44bc83c707ae28dc1948a3903ea37d406583ad19da0ba451d4001806e097c01b81c91462072c0008a388397072451883210b5a05e451941c9806e0d1c01682ff0056072451c843d072e0ccc16741c9868e358451a81f509b6032c66083810392164c2f9813d17ea057c109848d02ad072633c8ebb146e04b45f38a3a82f307d426d802d0196137c539815f02f204f46f98ced0bb6084c1c08ae718a22d8201bc037039201840fc834b00f622c445988a90196)) (q (ReplayFast.packedGroup 6 0x29145098387006a20bc72f8ae512f60f440cc419b80b600d401b813c833304040108ac50cd1061610081930299033e0678013144a00d451783d51456016c2c78013144a00d451783d508b6004c51280350a162b940c0c10102a5033e0098a2280b7033c005805b00c228e202dc05b006a0e1c02081811b8e22e20c0c387006a151c1ea83d7147a261c00382df1b920782067c00b002601845104035806a033c1f68d170cde060420883fe830300d417980ce828f00f441340fd8016037a067c00b006a004c05bc03d01be02dc0a38a20816f00f45184065949628fc51986150a4202da01ac065006a033c0038315120d033e032803500160184536403b8076193a061c9830796227a034ce41069601a2032c0cf00ca00d407e89750186018207ecbdd1426037618a8f20819f00d429a4065819e042c03240cf80260582032c0cf006a0192067c01306c90196009831514d100de03d8060806b00d41bb80371e3500fe0038896806f00d401b806500c20c8418a82b3000a004c1b5803f03da081c4e28c63000e17a447b80cf11f5019601a806100260c541b2403f8196010c68680ac806f00fc01ac0dd006a10fc57f8f65040e0764005806501be38a4124803680cb002c01a8207087e03740c080fc806f00dc0cd82a900c903f60098a33144228ec56e8007048623c407e831512f22f7451841819eca057c57f818b040e004c21f84d1146a288457e8a9f0cae196c0c084bd165a35bc124833917f228c20c0c49108a215542928b62806b002c01a831301bd00d600580dd006a193c324812f002628d451c8a33030228ec6c081ed00f6032c7af8674825f004c510403581ba20a4005803501be0f947144035905206641a2800b0a0a004c54f861b006a28e45198881144228c41c3812f06461a1c22383d3030a201a0ccc013032b002c0c0c8ab147228cc1e58a20823f11c4520411d800e381206ec0dd03063d92082c1b1023d03f6012811d109a100416340dd81fa10ec009810508f220a40c082b5004e1fbc1a9882304e6152c06e84bb098a06c419b82af1a9e2f420c0c00b1466004c0058a39144239c4518417b85262d0a095c57509aa11e463581db029904160058829146628e451b810502470c5451841058026288423a8cb50bba0e8c1e883d712f20094421811d173e03cc12680a1024502de51281f111e9004e0098097002601bc082809b01e20ac405b8289014602740bd8bc1025505ee037809b136502de082800b016e004a0bcc00b1d95041612f810482ef001c6ee41059052004c08288290016037c0a7c441013d037e2388a30813f0ac45198a310222011202dc061146501161448978808301845184013802601046c38045065e0c6c294803d051e027c005805a813f25ec5098a491dde291a035cd87088205343018ac280b725e42dc8a3c808b004c0208d870666004c1d881768083004c035809f0026010402d8393056200140228ba280b7016c199809f880e037a02dc333013d0106020814f00f6016a0bbc3e10ab1010600983931631004e02081370025016e02d817a808305dc009804104be002c0bc417b862a0c8406582f482f328f451a846f0c9e05945658d7100f622aa0bbc00b02ee0e5c58c41778082097c51e8a33147211bc728855715ce05dc59c8cfb0c9505de21c841315ea119c4bc417584f625ea020c25f086a004c020882f0c9e2b2c158825f02ea05946b8800b11560b4c4134175946a290452d83d515b22be414188f682df0c6c5a9404180820ccc325404185620104002415d85ee0d54170415387022e8a08ac00911ed01fe206852a80a728c451b84d711e1004e158800700fe004c08a82d90026045412f88ff00a623d447d8e5f0642233a08ac2b1022a294c47a828905a6057208ac82f08820ac408a816f000a0a24220815282df0bc44794115822a04f20a9c2f102a625ec72f8a4482bb25f44578a3f02830c9c2dc407f81e2113407882b10512127413b807f13662acc19388a0827b002c51e4133801228f208bc14b029207b40c58116825f11c4279412d8136028a091c0fd0d95044e6d98000821f04bc000406d80da000207ec18103f503ee09b8000806300c40004071856201c207cc43f038903c646f8007000226a206cc2170281033e3248d80815f28a42398a2e803b002447a40018002007446f409d88e226ca03fc46f137d019629984c2806f008c23e83e7069e0c62000c01d11da0074032807f000200dc4778dc911e62a7c32780f10c362aa42698c368003027403f801d00ca00dc00082d100f605bc6db847b0cb2395c0788593035e04ec0af8d111179027603d801d024601fc0ba812d091202ba03fc01d11da0074000806500fe048c04e82b71c0a23cc73780f1059a23da04ec31f070201ec1f68469119e225c2408ead059101fe032801d006e000403f846911de23cc60f88f880ff019400e800100fe37fc07880af11f20574479407f800200dc00e806511de377423e83ed09b2345c03f8c170822093c2a9407f863e0e046e588f680cb0074476806502460074000809d11ea033c03f83b511e623fc10488fc819f0ed46e48e57019e22f409e88f71b960e040f240cf876a3724087409d80ca03e4091801d006e00041da88f51c0a027403f81771cae22f447e8ccd17223be41c083d111f6033c5f2409d9c0a) (ReplayFast.packedGroup 6 0xd2c6db846f026500a606f812b02a600040148173027900a609581530002037c0a28001005205845e38c0f049e03e20b0ce0f0001054e06f8f51025505162518e0e81bf04ac0878e8700c2037c72480091c0904ae0a2812a829f2ebc49e4147828627620a2c145028e27620a2c34b0289051e0a1814588e2276a0a1c3151ef104f62bc856a825711b44f0411f88da399208ec03113510446005853705fe0184080410388e23a42080c035136201bc51e408d9d0e108430f808d11d6239447383bd1199023609b808d083e276a07fca0113fa27cc64888e8811b3a1c210861f13b6023418689fe810f021c02a401f803e022c1a2810101fb03fc07e4101824e01da07fc1d1036a0a8c0cb80fd86621a3206dc18d01b503a6210860b0d9d0386173851881bb004c26e40c78cb2164c5aa8ca906360b9c136407380420fca034c43700e5010e048843f1a9e3b5c04f403b856a10fc0394035806a01ec01d80dd006b0184021800b006a2522021c0610a36010c0058069018e11ac41340d599d201e40e6830e8087002c06f8043029e209a021c8370085033e6a7817d0369031e519860514410086010808b06d102fe5aa84a5156502460bf81fc80d300ec29a404f85f6060c633864b083a0062021c035009e010c04889448087013c0488043007a013c50d8a1500d2388c1d18eed1e41010e021804e812301ec01d404f8122291401a894b018e288c1c68a13009e035405f8a3f01fe3a1c067843b14820cac52383df0426079c5b385e9074619246eb8d08819f02445098035009e252c05f8a3f01fe3a1c063839f148a288c1c680d5019e002c52380df1dfa318a067c461025613542ba8785048608341e186351e69024601a809100c21442048c091023a031c01a80bf08ae193c5548695018e0d94048c091019e0c7407e40cf818e00d405f80cf0122193c55480e114562f0c52740e195a617bc3278aa90b56115c0fb81e9048603841608e3505ce39ca070ca2519ee194c07040bf820202fa06cc26f01d1033e048800b000e284418e88ec818f00d422080cf1426013c522894b01b228fc1c580d501fe03f40638a47065635a408f40ff948a0e2c06a8cf31c46139c1098217074614943de8a4681b300d4067894b148a284c22082b101fe20bc74384d90542118452080d9148d03fe0678a13148a00d44a5804f19e6085c5238d01070216b406a40cf821611041588091006a03fc08180cf01fa002c5198111025f09ec4bc41039292002445e40cf81fe05e400580df147233cc0fb8217147634046cc838107c6033a080c46b012103fe13b809081d3007c67c40918076018429a4027804e0242070ca2b128e389c4bb40db864e03fa06aca451b362922067cd9b147902de22080ce815f0a3404fc2af1a9e05f201fc1831b9e319a01dc0350076108c220843f007e00f40308dbb08ae0d2c0bb8007112e399c477403f808600ec220843f084e00fc07e800b013e001c0688044813f00d4220800b02c202dc4a488ab015e28c201fc0fd032900ee04f80610ade027c030803b062a00fa01dc035013e01841a5803d01aa11f406d80e11c9a327c01d817681c30c5478d40db81aa00d404f803d00c2036c00380e10d06102c47740e1862a23d206ac035013e00f403080db0642001c18a80d481b70c5476040d591de23fc47a8191119d027e005831301fa035404f800b057200d44a488ab1462036c0708ad919e60f4410b8d991475036e4bc8a31022228ca06ac0fd0016027c01a8a21129222ac5188979064a3b1c51980af09b2070a057c9790aca131c51e409f864203f41908829015e0b14005809e815f0c8405782c5105102be0b080af0842182c01a800b1466252427f8a30819f060c63382fb1a422e0400c40c389b2040a022c04511e102be00588aa8077009c5774035806a002c01d803d025d00d601a800b00760adc1698146806b02bc01d803d056e00d40058a3d115628c419285b9008a209a05fc03d105102be01d803d0085023619f8ab080cb0cfc1a08a78808f101c1ce4043862a20a201dc03b062a3c6c023820715fe00ec15a80050052010a023c03b006a004c0238a0f143e03a4032862d017e2b4a032cd51064225d2023c04700f600ea023c03b006a004c0238065006a004c5178ad3056a0014014808d12ed0196057834b02c1011e023803b006a01062378040808f00d401d8041008e2b4c31683871aa20c84061405b801223ba023c007062a23ea020c31501a900ee02d8a3f00262894023803b064600d452982070b72058c4be403b806a016c7808041008e2bfc0c58207002622bc51283250075016e020804700b6081c117405b806a018409e404180160102023c047006a033c417843b084e016c00980db144a2a7c210861b0c16018403240db806a20bc213815301b6109c21d8153006a20bc210860b17ba040413d898282030e1c2ee83d514b60c8c15e80371479036e21d802d006a04dc0098093144e28ac43e8a2f141e155c54f83d50996397c32d8b030a822b94573897701b6090c1228381070a0e0c08083f70b3217142af8143028a179442c885502ce063a0a9c035148a29245098e5f02e9033e0678199149e28fc0cd805b006a145c1918a3f006a3c043278d630b7219240c5897d029a04040f6815309d106660cd80cf039e033c0cd805b030a)))) (q (q (ReplayFast.packedGroup 6 0x12d4045800300f2005c15b818f0862148c28f80b30346169c041853a80370ad405182b705620acc2ba8211081a126c3d4850b1eea15944f489eb04aa27b200bc02f002e000c045812700f1005e02a8017053a006614b84110181005e0088055002e006415b818f03660ac4159841101120bf412e80cd0035006601780110562000c21682b5003212e41988e148033074c00c4017802e01540178011056e063c001842d00fe0a9c15684c5044612e40e68411006501fe02a802f00220adc0c7842d00fe12e414d81b280ff015400884af00fe03342088089053a0a5c0604089856e10440c7842d0446344c060407f80220154257842d1a260cec02a401780aa104420c883e802b005c22f801480ab007c15b818f005e004421684bb096a35740eb8ea303660a645a18299051a0adc0c78431000610b415a80c1080e03dc2a980a3021a126c053402f8022007c15b818f08620acc21682b500fe0154049802f0112238c2078d130812105406082230516154c24d87a900121592044c35b002100be04982b500aa028c03f8011003e0adc0c782b10862000c21683bb1a26102420a8b7d018220fc25b851d0132087c1cd80a1011e00341578257005e111404483f9041e1da407687850ff61cc41428585038217f2017c4310a3a0adc213842d056a15ec017854d0a02084424d8361014f1ea438d80d30de9028615b818f0b4e355c12c405580fe00442168055011e105c0f78409010e024e0668b7c810f000c043405580fe004402a82a5054e000c2168d1303de1024043c4ed0181015604382ad0552065c0018d5300a9021e03f80110562000c21682b51a26102420a8331023603dc25b8e1517a501fe19c82b1056a105c03f808701260cc419a4093803e0ad40518093056e063c15a89da81270adc0c789dd00520f5c2778a9a810f0adc0c7841700fe05ec0d9808f01e20adc0c7841700fe0044259801f0862000c21681b31b4a074c3588051002a03ac20480a10aa6021a03fc0110126023c03f409380220adc0c782b100060ad4049835b081203dc1468da506620152049c0110006073403fc4b1056e063c216835b07ba3a8c060401185660ad4008835d00ee0ac415b818f01f901de15982b506ba022c001841700ed004600f82b7031e004415982b5011a01fc471408d856e063c001808b01aa2a9a008c0cb002102061ae807f836e015c3b2800900e706ec4ff404b8342280a008c01f056e063c15982b500e60204047808b11c6004400d815f03121114025805780ae27ec1a089fe80af0d0c19f8a02809703c403282b3056a0d7447180930f6e1b5c025831b06ce0aec3ec80570f0208a400480c880af000c0538e1300ad012e3e4804b0db602a2032c1b705660ad41ae88e3056227c41d580650ec9004615982b50102022c00f82b7031e238c07882b105ce01fc198801080ff062c02480a9015607b41c080c680230ac404082b305fa022c00882b5003e03c404780730006337c02b80a3020e0abc0468ced015a0adc0c782b105660bf44718431085a0ad426482531b262e0c03f80bd14de04a441f8b430b22099424d8f750f5102f615982b506ba1fa43e484870fc5023615b818f056210c421680a70732021c2be84c904a6364c270807f0a99021e15b82b50211020600a80031aa6021a039c2b7031e01cc05e8081011902f6553819b081e02f2040c2b7056208ec040849e811b03c400f82b7031e0ac415982b50272006c11b8f5f011a03fa09cc139030e355a09cc2ad05620acc2138d0b0992118a084c3f3093604e2063c81113dd020615882b3047e09042968d0a80430adc15883f9073e1fc200fc029003e064415b82b105660ad45088a13141e28544d6806f143e2abc04080c7128a0604051401f83220adc0c782b10042007a039c2a505c5008606f8191056e0acc15a80730042028c10881ad033a04240cf41ad8322037c010800b056e0ac415982b5150e29dc3558650834f000c03c81a5881e030200cc2b10566023c17e8018834708fc120853a833f212c3d4419d84220ad415b83f305660f5c3d48e890ac904e63c5873702721d420cdc233046214ea0ccc00305260a5403b4195856e27720c8c2b31051063e213817d9c1e00c208bc441022d05e60148ccf190d0106348804082ef00a45a3417580522bf20b6cacb02cf00a43274163871238640a94161904a054e0148420829700a432a402380520dc2000c001006a238c0a28001029623cc011803511c600a40b9864f11ee2aa430a8d6711dd052e47680d102960f6c1238001027a163c47d414b8b5a23fa011c023112d00060008dc2827b00d4471814b02e600a401e8903006a238c09e890f0b5a20dc480891109a610fc4848ad305d61a3c65483811a4a0a4407c83d11daa09fc485414b805216b401a88e3027a20dc269803d087e052c46d88dd11a2234c0a988d715a60bac3478ca90702349414880f907a23b5413f88d882a700d40b988e2829716b447f8029006a238c21f824715a617bc0f481ed022104f622c8e0e826700a45a7412b816a37c2088c171029504261238a48820304044ec40f9979a1a4415782190d2205b40ad409d8212000204dc239047a052a020c43f17b213dc3e64029805200d4020809b00de027206fc06f006a026c08889b2808320bc02080298256037c014819f1ea2) (q (ReplayFast.packedGroup 6 0x261a01fc04100420cb4045802d009625fc043817700920b9c01f896080830084196802d009601fc0bb804905ce01041908a41007e021a020c0c91365008602f832d02ee0cb417580410aaa017452b80950042062c0c68c67137501762698291080e0dea020c2eb05ce00b40a9861f0082295c043803f0016023a020c2eb05ce022c01684d305220f4402e8099086e03bc0f680bd013a0fbc00a8e6d008102f624b80868083010401a81730052278204ec97f130200fc03480a2813329041f7897e812b196c019408b8016022c04c80950b5a279c196804b02e6296a04cc00b011600b409b810f13ce0024471842b01a9022e0ea808a812b038c04e89a881170ae4196804b0016023c0458173001223dc7a88a40811f0ae41b6810f011d005e02185ef007a085c56a8099002e159404a8948810702f415b82d30016054c30f89e11146275c04180e713b502f615b82d300160c544ed81530176229405e8cd2810f002c06780cd010d03564ed807f1145033e06680cf01a7002c7bc40cf801603344eb89e10c960c5418d8cd313b503360b9810e819303c441180e2815f276c21589e680830b140784029826202bc0148837019200d401e80cd08d604f402089ee819b10fc01a8837045a275a064c43f059608b401a82c50103020447140c7801a228a061c1f51a61026610b809880bf0e0402f404982ce2b2c0c6832d00be04fc2718048817f05b459d40bd801a0c0a05dc3250c16187c69982d5100d028621f80a081730acc69f4069856a01a2059c035025902c607c809c815f00d44ed40ad80b203c201fc18308761194262803e815701ec4ed409f813e275a054cd05147d029e38a81668143080c261409f906e278a04dcd67006102660f980468127059c32484d9012e20dc52f8a5512a229740fb81e317cd023e4ee803d01162762046c9e113ba228c730816d027e07cc0fa893d13c602344ef803913b2232430f80e70286276a046cc891ad605bc4eb408b93ae021e00488e3010e022618a89da810f0c8c6d182d502ed020e41b89e30186279c4ea80150be601ac190896c80d703442bb8e3303da07dc4d4806b1279020601e8306807300e40408bcf13ad0206016832d0102300c28483a3029d0206196834d05c20b9c0bb403993b600e44ea40298052071a03fc02901d101e601480be80ef00a41e5407380520efa032c0290601018e0148f3e80bf00a4733405d80520c2a02bc02905ad01560148cf280a300a466d404d8052379a025c029193101260148c2c808f00a4563404380522b4a019c029153d00be0148492804300a424a401f8052129a00dc029157500660148f2e802f00a46644003800609ea00ac0290cb10046014845c801f052c608400d85a6000e21382b1056e063c0088137006a000c152822502fe026c62b8d2d012234a429d839f07f208ec27c87690db21cc43fa81c1079e05a42db85e08007109c0088035056e063c1588003002a003c02187cd1a9e027c010801f0306053412b82011aba09bc297839f07f201443b487a30e9a1fd4006827d037e2dbc36c400f82520064025802f002200d415b818f002e238c213842d05620acc00182b50036030413a80b916860524007804d0092101c079839b008e00cc25d806500ae1edc3e482bb0fb1011e15b82b10862000c21682b50aa6011c3d487f10fa21efc15d850a80370ad447182a3056610b41f884bb0035012e01782a7085a004401a82b7031e0ac42188003056a103c06080bb107e102420a828b001e0e6c0438553008e1efc3d487f10662142c15d87d0805f004401a82b7031e005c4718431000610b415a802f01820a4c14b828b00961024023876f0e360174360404b856610b415a84bb009500be2078011006a0adc0c788e308620acc001842d056a1044203802f008e00cc0f7804b80ae1d9435e805d0e21011e2a980f7093500be3ef871b00be1b0200bc08b024a06640d34015800600540458017020a007e00884271a9e027c06c814c802f005400b8077002a005c0458417003e06640d2401f884e004415b818f019d005e04584270022000c5538079011a0a640c2809e802b004401a82b7031e0acc15a88e3002a005c1ae81b700ae06543b2804b00e638444f34017802210c42138017005e010c3e680210306011c00f402f886210b410f858103de148a010c011084e353c68f809e803f00540088035056e063c2138003056a00840218d4f013e0534100826f003d0086218821f0b02008200bc011056e063c21384311aba027c14d821f00410056218842d005e15d400b8033002a154a00bc02f0022109c21680171072035c13581ef0bbe027a017c011056e063c0174033884e004415b818f1aba02ba00ac42700220adc0c78015005e005c6ae8299013d00be15a803511c60acc0404015856a0adc0c78011006a238c1598015002e0d7400dc0570e22018c3b24017885a15d420484ba802b0f4415a82b7031e109c0088035056210c415981b71aba15d404f821f0a460e8c07f8029171d004615b818f086210b4008802f002e005402c801b097612d40eb8ea300430eec291401f804203d424d401b802215fc00b4015802e00bc008801f056e063c00188e3011601e4674801b002200bc55381a90006022c03c82b7031e10b425a8033033602c429d8015031100ce2168011005e) (ReplayFast.packedGroup 6 0x8c01a831504c6276c062896c8047000412f80050006002e005811c802f005c5138003136e00d400c89de802f000c066801713ae00d44d74017819a005c6b4802b11c600ac13b8001000602dc08e40178006016402780ac800f000400180dd0239000e01d8005005e008c00b800302c600fa001c001004604dc01880290006001c01388f700a2225a013c03b000a009c017c001026e00c401e8028804700bc0008023026e00c4014806f145e005c511800b008600143168234805f00040118137006200a41b28001004604dc0188029000622a4017834d180e0104513403f800204dc0188029180e0be41a68ec101960212011c001026e00c40148023007b01840154023862a000409b80310052004c76080231e4100be000803c802f000409b8031007e005c01788f5000622bc00a85a304c60c544be8aa5147d00fe000802f11ea000c4578a25007600140008167155201cc51f80e11e9d00ee000803a807b001401dc1370062002c014402f800204dc01880070051000e0008137006200a4037802f008618b400a85f30b82000c03d80a3000e003447f807511d900be000807b03720014006801c8057002c0024029805e00ac002802913ae11347bc402f800200ac4ee802913ae054c30f89db1ef609dc13188a312da0c9c026402b800200bc1a589db13ba00ac4518e610052275c1a489e70652278c09981f513a900be00089dd0056228c01c89df13c2398401489d710b615bc4ed402b8052275c00089dd02a6187c0ae89e100560a044b6402b863a238c38480aa8053000401589db0052228c4ee8bdd000625b2015c02900f6228a014c137050e00a41968033002a04cc0bb865b0b2600bc09d822702d500a60168001092e02344ea4005800200ac01889d9005626c4000802b006200144558a33020200a41828a210026252415883d5000e040c0224005800a0004015803113b100ae01d8a3100562884220803d00020ac451980c5025d00f600088ab007628c4519802b14421104158803513b203144bc8289064e08b4029402b800200ec15c803d0cea034415c802a807b000401d8a31006a27645198605129205c47b2403b85fe00a2015c03d000625e2014c029146227640158001006201ec01d843f007b00045198a21115601dc51c403b800205f2015c00101362762014c123104d007e00084a10061006e21f80a48033000404d40178002253400989dc800b001c00688f0800300140058001007a23c40038005800200140404001807a005c01a820b002e002c006803d002e00d459c8001144220dc0098a39017e2522000c03d001a22ac00080491471000601e800d11560cb4000807914610006269803d001a22ac000806900a228d200bc00d0032001401e801713b1006600282b7051225b40028019106e278c00a85f302a616c400688a300d6279c04b893d08aa312200cc9d5000b0394036817300da000400283af0882136400c803d02e2056c688812b1a150016036803d000a359c7078171084a056c1bf80b51a1500161f0806d00020adc002801b0052007c724802a8053006c000806d179a39240658112803701b400c855d0596084403680010162006c0c98201020e09e200fc06d056e1a2c0008bcd00320a241168d6702e2044c212812b02b5006e0368019003e1094220801a803f383c036401b876237c200cc00109a600ec014401793ae006445140018002021c00b80e5002e00040b9806c802f00f408089d90a6e006c00b81508037054401e89d9006a26c40808a371a02006c571838114721974061401b86be000601e8001003620dc5088b2d146e28d451c81671596191c00f89d901ca01b451d852702f2113c0af82e7103a08ac6d6401f807a00d400989b11d86252200dc03d00022844000803d003e006c072806d02a6182c30f8a2102e20c5457b8c371461006e000803d13b2037c00f80010036005e01a803d1476005c4d8401b807a0edc16285650036084c09380c0803f16b4000803d146e000401e8033173628f45968a3511e23cb401e88f101ca28ec2b483fb00ce007a010c21300a90006004803f01c6000401a80e50106238a000c1530c3e00fc0718035056e00240008a5f11fa27941698f51116e039c5234001804200fc071804b001200d400082b700b6278447c82d305123d4445989811486050453080931431016e0198b9b02ce191c0a98611106e12fc02d805f089e0174293833d148a3d4447d405f88820b9c6d6831b1da635aa02ec48f05b5016e25f81670c92191c0a9861f006a027c471852702f2113c0af82e7022e36b4057831b1901012e01f80e30002016c51482b7006a275c16988a902a6187c0738f51144500fe0108001026e043c01f800b013d00fe025803f01a5012e51489e102ca004c0538950807f0adc01f89d702ca059c5658d7104b500fe13b803f0082036c044404182ca15240b3403f9146059400980a7113100860008a2714aa04540a9861f04ee22c4073844d148100060008021056e0b4c08a4021803222c4000c00100320024025889706460c5445640018002038c004803f001a008201fc16508a6059a010c0fb11c5000615b846b001201ec345800111b2307c4bd401980420cb4045802d007e0f4400c805d1e8e0fbc020896c80bb043c01f832d0116012c0b98098808300d405988491ac6))) (q (q (ReplayFast.packedGroup 4 0x20942f981ed03ce286a00cc01b11f5005e0098035002e00dc45140178002003c009803513aa001c15c802d00c200e40198153002a16ec2d88ae70be60c844b6807513ce11f400b89e3087e024405c85330142006449e81350231006610387fc802f001c0b0800e8027000c0788315021626ca007c001001e000c4da803513ba05c450a8013000a00dc030834b02b2056c6078213165201f4023401380020074007c001000626d401a89dd000e3d44724800d147e02a403088af01760012003c0010006001c4da8a25088200d44ee8a15022207b412f80051a4a05c40238009042623d40ab81ab00e1001e003800f000626bc01a8310801f001c00189af006a275c00b8445087e28ac01981750c36003c4778013144600644548121064e0d2470e800509ae28bc19c8a29166a0b841d182e71a6e144a00cc0070026288c00788ef084e00640028af907ae09ec4bb4019800e004c5118003135e109c1d9868b12ed004e0018007135e004c213803513ae3dac03d801e8027001c00189af087e28ac01a89d7128e2f8c0108a0e801f0c540038003135e00d44eb842705a622a4019861b14460c9c0268977004a0512003c00100060064220843d023a03c400389bb002626e4499800f07460b94015401984be00140118035004e00647bc40278032) (ReplayFast.packedGroup 2 0x2402b80630702005c00c88bc802f001c0078013000a05cc00480630022392400b88b514ae047c52e401782e23d945b48013000a003c0038003117a254418a81551ea900560098005000e05cc0b8807b1c76291c7378a58802700dc009801706ee003c0038061069604c45e38be3181a084c0a980151792)) (q (ReplayFast.packedGroup 1 0x31c471400f801a00d40098146801b05cc008800d00f6054c00a800f002600141d28ae70c22001c004837511ee019447940118026001400780070022) (ReplayFast.packedGroup 0 0x8013000a000c0058035001a004c0028007001e276c0a980090176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25426 : (runProg 6 (evenMask 217) (s25426,get4 s25426 0) p25426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h66 h68 h73 h75 h85 h89 h110 h111 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25426 := ⟨⟨⟨⟨⟨⟨(R u65 Z29 65),Z4686,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1350,Z7605,Z1350,Z1350⟩,(R u48 Z2362 48),Z3619⟩,⟨⟨Z353,(R (R Z6459 u21 21) u85 85),Z353,Z353⟩,⟨(R u32 Z1576 32),Z7746,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u54 Z2742 54),Z3855⟩,⟨⟨Z702,(R Z7118 u89 89),Z702,Z702⟩,Z1873,Z2997,Z4198⟩,⟨⟨Z1030,(R (R Z7430 u21 21) u85 85),Z1030,Z1030⟩,Z2136,Z3255,Z4440⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4746,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u75 Z1406 75),(R (R Z7643 u21 21) u85 85),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3670⟩,⟨⟨Z497,(R (R Z6947 u21 21) u85 85),Z497,Z497⟩,(R u32 Z1642 32),Z2796,Z3883⟩,⟨⟨Z764,Z7155,Z764,Z764⟩,Z1929,(R Z3049 u115 115),Z4246⟩,⟨⟨Z1167,Z7484,Z1167,Z1167⟩,(R (R Z2188 u108 108) u110 110),Z3378,Z4526⟩⟩,⟨⟨⟨Z277,Z4934,Z277,Z277⟩,⟨(R u96 Z1458 96),(R (R Z7661 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2558 113),Z3756⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z7045,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u54 Z2852 54),Z4032⟩,⟨⟨Z920,Z7220,Z920,Z920⟩,Z1993,(R Z3130 u57 57),Z4318⟩,⟨⟨(R u32 Z1206 32),(R Z7513 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2247 48),Z3449,Z4574⟩⟩,⟨⟨⟨Z310,Z5267,Z310,Z310⟩,⟨(R u32 Z1534 32),(R (R Z7684 u21 21) u85 85),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2674,Z3810⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z7091,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,(R (R Z1814 u67 67) u115 115),Z2962,Z4126⟩,⟨⟨Z990,(R (R Z7399 u21 21) u85 85),Z990,Z990⟩,(R u48 Z2035 48),(R (R Z3207 u110 110) u128 128),Z4386⟩,⟨⟨(R u96 Z1245 96),(R (R Z7574 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u111 Z2332 111),Z3514,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z4706,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1354 u89 89),Z7615,(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 (R u111 Z2429 111) 112),Z3637⟩,⟨⟨(R Z379 u4 4),(R (R Z6469 u21 21) u85 85),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u32 Z1582 32),Z7772,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u54 Z2749 54),Z3866⟩,⟨⟨(R Z718 u80 80),(R Z7122 u89 89),(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1894 u5 5) u33 33),Z3006,Z4212⟩,⟨⟨Z1037,(R Z7435 u89 89),Z1037,Z1037⟩,Z2145,(R u48 (R u32 Z3283 32) 48),Z4450⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4779,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1425 32),(R (R Z7648 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2510 113),Z3699⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R (R Z6972 u21 21) u85 85),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1648 96),(R Z2809 u51 51),Z3974⟩,⟨⟨(R u111 (R u75 Z769 75) 111),Z7168,(R u111 (R u75 Z769 75) 111),(R u111 (R u75 Z769 75) 111)⟩,Z1937,Z3075,Z4270⟩,⟨⟨Z1184,(R (R Z7489 u21 21) u85 85),Z1184,Z1184⟩,(R (R Z2211 u11 11) u47 47),Z3397,Z4536⟩⟩,⟨⟨⟨Z287,Z5048,Z287,Z287⟩,⟨(R Z1490 u21 21),(R (R Z7666 u21 21) u85 85),(R Z1490 u21 21),(R Z1490 u21 21)⟩,Z2646,Z3761⟩,⟨⟨(R Z591 u4 4),Z7050,(R Z591 u4 4),(R Z591 u4 4)⟩,Z1755,(R (R (R Z2890 u104 104) u118 118) u128 128),Z4054⟩,⟨⟨(R Z932 u66 66),(R (R Z7229 u21 21) u85 85),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u111 Z2014 111),Z3141,Z4336⟩,⟨⟨(R u32 Z1216 32),Z7531,(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u48 Z2254 48),Z3460,Z4592⟩⟩,⟨⟨⟨Z320,Z5800,Z320,Z320⟩,⟨(R u96 Z1548 96),(R Z7689 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2679 u115 115),Z3823⟩,⟨⟨Z653,Z7100,Z653,Z653⟩,Z1820,(R (R Z2971 u50 50) u57 57),Z4146⟩,⟨⟨(R Z1010 u4 4),Z7405,(R Z1010 u4 4),(R Z1010 u4 4)⟩,(R u48 Z2047 48),Z3222,Z4396⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7580 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u111 Z2336 111),Z3553,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z4722,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R Z1358 u89 89),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z1358 u89 89),(R Z1358 u89 89)⟩,(R u112 (R u111 Z2433 111) 112),Z3649⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z6489 u21 21) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1602 96),Z7781,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u54 (R Z2756 u50 50) 54),Z3871⟩,⟨⟨(R (R Z723 u80 80) u110 110),(R Z7127 u89 89),(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,Z1912,(R (R Z3021 u51 51) u57 57),Z4224⟩,⟨⟨Z1133,Z7445,Z1133,Z1133⟩,Z2170,Z3326,Z4466⟩⟩,⟨⟨⟨Z262,Z4915,Z262,Z262⟩,⟨(R u96 Z1444 96),(R (R Z7652 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u113 Z2518 113),Z3706⟩,⟨⟨(R u75 Z544 75),(R (R Z6976 u21 21) u85 85),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u113 (R u65 Z1695 65) 113),Z2823,Z3990⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7201,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z3101 u108 108) u128 128),Z4288⟩,⟨⟨Z1194,(R (R Z7503 u21 21) u85 85),Z1194,Z1194⟩,(R u111 (R u75 Z2228 75) 111),Z3418,Z4550⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5070,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7671 u21 21) u85 85),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R (R Z2650 u50 50) u51 51),Z3767⟩,⟨⟨Z618,Z7072,Z618,Z618⟩,Z1765,(R u113 Z2924 113),Z4078⟩,⟨⟨Z941,(R (R Z7234 u21 21) u85 85),Z941,Z941⟩,(R u111 Z2018 111),Z3156,Z4352⟩,⟨⟨(R u96 Z1229 96),Z7549,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2295,Z3465,Z4604⟩⟩,⟨⟨⟨Z336,(R (R Z6185 u21 21) u85 85),Z336,Z336⟩,⟨(R u96 Z1558 96),(R Z7702 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u54 (R u49 Z2687 49) 54),Z3832⟩,⟨⟨(R Z665 u73 73),(R (R Z7109 u21 21) u85 85),(R Z665 u73 73),(R Z665 u73 73)⟩,(R Z1843 u4 4),Z2985,Z4162⟩,⟨⟨(R u68 Z1018 68),Z7416,(R u68 Z1018 68),(R u68 Z1018 68)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3235 u47 47),Z4406⟩,⟨⟨Z1312,Z7589,Z1312,Z1312⟩,Z2340,Z3560,Z4656⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z4734,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R u75 Z1394 75),(R (R (R Z7639 u21 21) u85 85) u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 (R u111 Z2437 111) 112),Z3663⟩,⟨⟨(R Z482 u9 9),(R (R Z6905 u21 21) u85 85),(R Z482 u9 9),(R Z482 u9 9)⟩,(R u96 Z1606 96),Z2789,Z3878⟩,⟨⟨(R Z748 u47 47),Z7148,(R Z748 u47 47),(R Z748 u47 47)⟩,Z1923,Z3032,Z4234⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z7454,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R (R Z2183 u108 108) u110 110),Z3337,Z4498⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4922,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1451 96),(R (R Z7657 u21 21) u85 85),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u113 Z2551 113),Z3721⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R (R Z6981 u21 21) u85 85),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,Z1712,(R Z2836 u115 115),Z4006⟩,⟨⟨Z894,Z7208,Z894,Z894⟩,Z1977,Z3108,Z4298⟩,⟨⟨(R Z1198 u85 85),(R (R Z7508 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u111 (R u75 Z2233 75) 111),Z3439,Z4562⟩⟩,⟨⟨⟨Z300,Z5100,Z300,Z300⟩,⟨(R u32 Z1520 32),(R (R Z7676 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2669,Z3774⟩,⟨⟨Z634,Z7078,Z634,Z634⟩,(R u3 Z1783 3),(R u113 Z2936 113),Z4096⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7239 u89 89),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,Z2022,Z3181,Z4370⟩,⟨⟨(R u96 Z1238 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2314,Z3493,Z4624⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R (R Z6449 u21 21) u85 85) u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1570,Z7737,Z1570,Z1570⟩,(R u113 Z2718 113),Z3849⟩,⟨⟨Z671,(R (R Z7114 u21 21) u85 85),Z671,Z671⟩,(R u68 Z1854 68),Z2993,Z4182⟩,⟨⟨(R u68 Z1023 68),(R (R Z7425 u21 21) u85 85),(R u68 Z1023 68),(R u68 Z1023 68)⟩,(R Z2131 u73 73),(R u111 Z3251 111),Z4426⟩,⟨⟨Z1327,Z7595,Z1327,Z1327⟩,(R u48 Z2351 48),Z3613,Z4670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4690,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1351,Z7608,Z1351,Z1351⟩,(R u48 Z2363 48),Z3620⟩,⟨⟨(R Z374 u4 4),(R (R Z6461 u21 21) u85 85),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u32 Z1578 32),Z7747,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u54 Z2743 54),Z3856⟩,⟨⟨Z703,(R Z7119 u89 89),Z703,Z703⟩,Z1879,Z2998,Z4202⟩,⟨⟨(R u68 Z1031 68),(R (R Z7431 u21 21) u85 85),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z2139,(R Z3259 u128 128),Z4442⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4748,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1408 u89 89),(R (R Z7644 u21 21) u85 85),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u113 Z2507 113),Z3682⟩,⟨⟨Z498,(R (R Z6959 u21 21) u85 85),Z498,Z498⟩,(R u96 Z1643 96),Z2797,Z3884⟩,⟨⟨(R u111 Z765 111),Z7157,(R u111 Z765 111),(R u111 Z765 111)⟩,(R u54 Z1930 54),(R Z3051 u115 115),Z4250⟩,⟨⟨(R Z1174 u21 21),Z7485,(R Z1174 u21 21),(R Z1174 u21 21)⟩,Z2189,Z3380,Z4528⟩⟩,⟨⟨⟨Z281,Z4935,Z281,Z281⟩,⟨Z1466,(R (R Z7663 u21 21) u85 85),Z1466,Z1466⟩,(R Z2574 u118 118),Z3758⟩,⟨⟨Z565,Z7046,Z565,Z565⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2865,Z4046⟩,⟨⟨Z924,Z7224,Z924,Z924⟩,Z1996,(R Z3131 u57 57),Z4326⟩,⟨⟨(R u32 Z1209 32),(R Z7519 u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2248 48),Z3451,Z4578⟩⟩,⟨⟨⟨(R u3 Z317 3),Z5537,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u32 Z1535 32),(R (R Z7685 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2676 u115 115),Z3813⟩,⟨⟨Z646,(R (R Z7095 u21 21) u85 85),Z646,Z646⟩,(R (R Z1815 u67 67) u115 115),Z2965,Z4130⟩,⟨⟨Z991,Z7402,Z991,Z991⟩,(R u48 Z2038 48),(R (R (R Z3208 u110 110) u118 118) u128 128),Z4390⟩,⟨⟨(R u96 Z1247 96),(R (R Z7575 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u111 Z2333 111),Z3515,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4710,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R Z1355 u89 89),Z7617,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 (R u111 Z2430 111) 112),Z3639⟩,⟨⟨(R u68 Z380 68),(R (R Z6477 u21 21) u85 85),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1599 96),Z7773,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u54 Z2750 54),Z3868⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z7124 u89 89),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R (R Z1896 u5 5) u33 33),Z3009,Z4214⟩,⟨⟨Z1095,(R Z7437 u89 89),Z1095,Z1095⟩,Z2146,(R u48 (R u32 Z3284 32) 48),Z4452⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4854,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u32 Z1426 32),(R (R Z7649 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u113 Z2515 113),Z3701⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R (R Z6973 u21 21) u85 85),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R u96 Z1649 96),(R Z2810 u51 51),Z3976⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7169,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u54 Z1941 54),Z3080,Z4274⟩,⟨⟨Z1191,Z7493,Z1191,Z1191⟩,(R (R Z2212 u11 11) u47 47),Z3412,Z4538⟩⟩,⟨⟨⟨Z288,Z5060,Z288,Z288⟩,⟨Z1502,(R (R Z7667 u21 21) u85 85),Z1502,Z1502⟩,Z2647,Z3762⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z7068,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,(R Z1761 u66 66),(R (R Z2891 u104 104) u128 128),Z4056⟩,⟨⟨(R Z933 u66 66),(R (R Z7230 u21 21) u85 85),(R Z933 u66 66),(R Z933 u66 66)⟩,Z2015,Z3143,Z4338⟩,⟨⟨(R u32 Z1218 32),Z7536,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2259 48),Z3462,Z4594⟩⟩,⟨⟨⟨Z328,(R (R Z6053 u21 21) u85 85),Z328,Z328⟩,⟨(R u96 Z1549 96),(R Z7697 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2681,Z3829⟩,⟨⟨Z654,Z7103,Z654,Z654⟩,Z1821,Z2973,Z4150⟩,⟨⟨(R Z1014 u4 4),Z7410,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R u48 Z2050 48),(R Z3232 u47 47),Z4398⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7581 u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u111 Z2337 111),Z3555,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z4726,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1360,(R (R (R Z7635 u21 21) u85 85) u89 89),Z1360,Z1360⟩,(R u112 (R u111 Z2434 111) 112),Z3656⟩,⟨⟨Z459,(R Z6497 u89 89),Z459,Z459⟩,(R u96 Z1603 96),(R u54 (R Z2757 u50 50) 54),Z3874⟩,⟨⟨Z724,Z7129,Z724,Z724⟩,Z1918,(R (R Z3023 u51 51) u57 57),Z4226⟩,⟨⟨Z1138,Z7446,Z1138,Z1138⟩,Z2171,Z3328,Z4470⟩⟩,⟨⟨⟨Z263,Z4916,Z263,Z263⟩,⟨(R u96 Z1445 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u113 Z2519 113),Z3708⟩,⟨⟨(R u75 Z545 75),(R (R Z6978 u21 21) u85 85),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u113 (R u65 Z1701 65) 113),Z2833,Z3994⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7203 u21 21) u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R Z3103 u108 108) u128 128),Z4290⟩,⟨⟨(R Z1195 u85 85),(R (R Z7504 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2229,Z3420,Z4554⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5071,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7672 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R (R Z2651 u50 50) u51 51),Z3769⟩,⟨⟨Z621,Z7073,Z621,Z621⟩,Z1770,(R u113 Z2927 113),Z4080⟩,⟨⟨(R u3 Z944 3),(R (R Z7235 u21 21) u85 85),(R u3 Z944 3),(R u3 Z944 3)⟩,Z2019,Z3157,Z4354⟩,⟨⟨(R u96 Z1232 96),Z7551,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2300,Z3467,Z4606⟩⟩,⟨⟨⟨Z340,(R (R Z6301 u21 21) u85 85),Z340,Z340⟩,⟨(R u96 Z1559 96),(R Z7708 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2692 49),Z3842⟩,⟨⟨(R Z666 u73 73),(R (R Z7110 u21 21) u85 85),(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1844 u4 4),Z2986,Z4166⟩,⟨⟨Z1019,Z7422,Z1019,Z1019⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3236 u47 47),Z4410⟩,⟨⟨Z1315,Z7590,Z1315,Z1315⟩,(R Z2346 u110 110),Z3561,Z4662⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z4738,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R u75 Z1396 75),(R (R (R Z7640 u21 21) u85 85) u89 89),(R u75 Z1396 75),(R u75 Z1396 75)⟩,(R u111 Z2453 111),Z3665⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6907,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1607 96),Z2790,Z3880⟩,⟨⟨(R (R Z749 u11 11) u47 47),Z7151,(R (R Z749 u11 11) u47 47),(R (R Z749 u11 11) u47 47)⟩,Z1924,Z3035,Z4236⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z7460,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R (R Z2184 u108 108) u110 110),Z3339,Z4510⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4924,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1452 96),(R (R Z7658 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2552 113),Z3722⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z6998,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,Z1723,(R Z2839 u115 115),Z4018⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7212,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1978,Z3109,Z4302⟩,⟨⟨(R Z1200 u85 85),(R (R Z7509 u21 21) u85 85),(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u111 (R u75 Z2234 75) 111),Z3445,Z4566⟩⟩,⟨⟨⟨(R u3 Z307 3),Z5158,(R u3 Z307 3),(R u3 Z307 3)⟩,⟨(R u32 Z1521 32),(R (R Z7677 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2671,Z3793⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z7080,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R Z1786 u33 33) u51 51),Z2946,Z4110⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7249,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R u111 Z2023 111),Z3191,Z4374⟩,⟨⟨(R u96 Z1241 96),(R (R Z7570 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2315,Z3495,Z4626⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z6453 u21 21) u85 85),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1572,Z7741,Z1572,Z1572⟩,(R u113 Z2719 113),Z3850⟩,⟨⟨Z676,(R (R Z7115 u21 21) u85 85),Z676,Z676⟩,(R u68 Z1860 68),Z2994,Z4186⟩,⟨⟨(R u68 Z1025 68),(R (R Z7426 u21 21) u85 85),(R u68 Z1025 68),(R u68 Z1025 68)⟩,(R Z2133 u73 73),Z3252,Z4430⟩,⟨⟨Z1347,Z7597,Z1347,Z1347⟩,(R u48 Z2359 48),Z3614,Z4672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4698,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1352,Z7609,Z1352,Z1352⟩,(R u48 Z2364 48),Z3632⟩,⟨⟨Z377,(R (R Z6463 u21 21) u85 85),Z377,Z377⟩,⟨(R u32 Z1580 32),Z7753,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u54 Z2744 54),Z3860⟩,⟨⟨Z705,(R Z7120 u89 89),Z705,Z705⟩,Z1885,Z2999,Z4206⟩,⟨⟨(R u68 Z1034 68),(R (R Z7432 u21 21) u85 85),(R u68 Z1034 68),(R u68 Z1034 68)⟩,Z2142,(R u48 (R u32 Z3274 32) 48),Z4444⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4751,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1413,(R (R Z7645 u21 21) u85 85),Z1413,Z1413⟩,(R u113 Z2508 113),Z3684⟩,⟨⟨Z501,Z6967,Z501,Z501⟩,(R u96 Z1644 96),Z2807,Z3885⟩,⟨⟨(R u75 Z767 75),Z7159,(R u75 Z767 75),(R u75 Z767 75)⟩,Z1931,Z3052,Z4254⟩,⟨⟨Z1180,Z7486,Z1180,Z1180⟩,Z2203,Z3392,Z4530⟩⟩,⟨⟨⟨Z282,Z4960,Z282,Z282⟩,⟨Z1473,(R (R Z7664 u21 21) u85 85),Z1473,Z1473⟩,Z2628,Z3759⟩,⟨⟨(R Z588 u11 11),Z7047,(R Z588 u11 11),(R Z588 u11 11)⟩,Z1749,Z2873,Z4050⟩,⟨⟨Z927,(R (R (R Z7227 u21 21) u85 85) u89 89),Z927,Z927⟩,(R Z2001 u47 47),Z3134,Z4330⟩,⟨⟨(R u32 Z1210 32),Z7524,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2249 48),Z3452,Z4582⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5743,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R u96 Z1546 96),(R (R Z7686 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2677 u115 115),Z3820⟩,⟨⟨Z647,Z7098,Z647,Z647⟩,(R (R Z1817 u67 67) u115 115),(R (R Z2967 u50 50) u57 57),Z4134⟩,⟨⟨Z993,Z7403,Z993,Z993⟩,(R u48 Z2039 48),(R (R (R Z3210 u110 110) u118 118) u128 128),Z4392⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z7576 u21 21) u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u111 Z2334 111),Z3533,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z4714,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1356 u89 89),Z7622,(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u112 (R u111 Z2431 111) 112),Z3641⟩,⟨⟨(R u68 Z385 68),(R (R Z6481 u21 21) u85 85),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨(R u96 Z1600 96),Z7774,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u54 Z2754 54),Z3869⟩,⟨⟨(R (R Z720 u80 80) u110 110),(R Z7125 u89 89),(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R (R Z1897 u5 5) u33 33),Z3018,Z4218⟩,⟨⟨(R u54 Z1114 54),(R Z7441 u89 89),(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2156,Z3318,Z4458⟩⟩,⟨⟨⟨Z247,Z4904,Z247,Z247⟩,⟨(R u32 Z1432 32),(R (R Z7650 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u113 Z2516 113),Z3703⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R Z6974 u21 21) u85 85),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u96 Z1652 96),(R Z2813 u51 51),Z3982⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7190 u21 21) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u54 Z1943 54),Z3093,Z4278⟩,⟨⟨Z1192,(R (R (R Z7501 u21 21) u85 85) u89 89),Z1192,Z1192⟩,(R (R Z2214 u11 11) u47 47),Z3415,Z4542⟩⟩,⟨⟨⟨Z289,Z5062,Z289,Z289⟩,⟨Z1508,(R (R Z7669 u21 21) u85 85),Z1508,Z1508⟩,Z2648,Z3763⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z7069,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,(R Z1762 u66 66),(R (R (R Z2892 u104 104) u118 118) u128 128),Z4066⟩,⟨⟨(R Z934 u66 66),(R (R Z7231 u21 21) u85 85),(R Z934 u66 66),(R Z934 u66 66)⟩,Z2016,Z3152,Z4344⟩,⟨⟨(R u32 Z1219 32),Z7539,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2260 48),Z3463,Z4598⟩⟩,⟨⟨⟨Z329,Z6115,Z329,Z329⟩,⟨(R u96 Z1556 96),(R Z7698 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u54 (R u49 Z2682 49) 54),Z3830⟩,⟨⟨Z658,(R (R (R Z7107 u21 21) u85 85) u89 89),Z658,Z658⟩,Z1824,Z2983,Z4154⟩,⟨⟨Z1016,(R (R Z7411 u21 21) u85 85),Z1016,Z1016⟩,Z2083,Z3233,Z4402⟩,⟨⟨Z1307,(R Z7587 u89 89),Z1307,Z1307⟩,Z2338,Z3557,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z4730,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨Z1371,(R (R (R Z7636 u21 21) u85 85) u89 89),Z1371,Z1371⟩,(R u112 (R u111 Z2435 111) 112),Z3660⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6499 u89 89),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u96 Z1604 96),(R u54 (R Z2759 u50 50) 54),Z3875⟩,⟨⟨(R (R Z746 u11 11) u47 47),Z7141,(R (R Z746 u11 11) u47 47),(R (R Z746 u11 11) u47 47)⟩,Z1920,(R (R Z3025 u51 51) u57 57),Z4228⟩,⟨⟨(R Z1142 u85 85),Z7452,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2172,Z3333,Z4482⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4919,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u96 Z1446 96),(R (R Z7654 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R u113 Z2521 113) u115 115),Z3716⟩,⟨⟨(R u75 Z548 75),(R (R Z6979 u21 21) u85 85),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2834 u115 115),Z3998⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7205,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1975 u110 110) u118 118),(R (R Z3104 u108 108) u128 128),Z4294⟩,⟨⟨(R Z1196 u85 85),(R (R Z7505 u21 21) u85 85),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u75 Z2230 75),Z3434,Z4556⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5086,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7674 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R (R Z2652 u50 50) u51 51),Z3771⟩,⟨⟨Z622,Z7075,Z622,Z622⟩,(R u3 Z1772 3),(R u113 Z2930 113),Z4086⟩,⟨⟨Z967,(R (R Z7236 u21 21) u85 85),Z967,Z967⟩,(R u111 Z2020 111),Z3158,Z4362⟩,⟨⟨(R u96 Z1235 96),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2312,Z3488,Z4614⟩⟩,⟨⟨⟨Z342,(R (R Z6353 u21 21) u85 85),Z342,Z342⟩,⟨(R u96 Z1560 96),(R Z7709 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u49 Z2693 49),Z3847⟩,⟨⟨(R Z669 u73 73),(R (R Z7111 u21 21) u85 85),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1847,Z2988,Z4172⟩,⟨⟨(R u68 Z1021 68),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u68 Z1021 68),(R u68 Z1021 68)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3248,Z4414⟩,⟨⟨Z1316,Z7591,Z1316,Z1316⟩,(R u48 Z2349 48),Z3589,Z4664⟩⟩⟩,⟨⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z4744,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u75 Z1403 75),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u48 Z2461 48),Z3666⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6932,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1608 96),Z2791,Z3881⟩,⟨⟨(R u75 Z761 75),Z7152,(R u75 Z761 75),(R u75 Z761 75)⟩,Z1925,(R Z3046 u115 115),Z4238⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z7468,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R (R Z2185 u108 108) u110 110),Z3372,Z4514⟩⟩,⟨⟨⟨Z275,Z4926,Z275,Z275⟩,⟨(R u96 Z1456 96),(R (R Z7659 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7041 u21 21) u85 85),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R (R Z1733 u33 33) u50 50),Z2840,Z4020⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7215 u21 21) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1989,Z3115,Z4310⟩,⟨⟨Z1201,(R (R Z7510 u21 21) u85 85),Z1201,Z1201⟩,(R u75 Z2235 75),Z3446,Z4570⟩⟩,⟨⟨⟨Z308,Z5163,Z308,Z308⟩,⟨(R u32 Z1522 32),(R (R Z7682 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2672,Z3794⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z7081,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,Z1796,Z2958,Z4118⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z7262,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R Z2026 u104 104),(R (R (R Z3205 u110 110) u118 118) u128 128),Z4378⟩,⟨⟨(R u96 Z1242 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2318 u47 47),Z3496,Z4630⟩⟩,⟨⟨⟨(R Z351 u67 67),(R (R Z6455 u21 21) u85 85),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1574 32),Z7742,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2724 113),Z3852⟩,⟨⟨Z694,(R (R Z7116 u21 21) u85 85),Z694,Z694⟩,(R (R Z1865 u104 104) u108 108),Z2995,Z4190⟩,⟨⟨(R u68 Z1027 68),(R (R Z7427 u21 21) u85 85),(R u68 Z1027 68),(R u68 Z1027 68)⟩,(R Z2134 u73 73),(R u111 Z3253 111),Z4434⟩,⟨⟨Z1348,Z7598,Z1348,Z1348⟩,(R u48 Z2360 48),Z3616,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4702,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1353,Z7611,Z1353,Z1353⟩,(R u112 (R u111 Z2428 111) 112),Z3635⟩,⟨⟨(R Z378 u4 4),(R (R Z6465 u21 21) u85 85),(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u32 Z1581 32),Z7769,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u54 Z2748 54),Z3861⟩,⟨⟨Z714,(R Z7121 u89 89),Z714,Z714⟩,(R Z1892 u33 33),Z3005,Z4210⟩,⟨⟨(R u68 Z1035 68),(R (R Z7433 u21 21) u85 85),(R u68 Z1035 68),(R u68 Z1035 68)⟩,Z2144,(R u48 (R u32 Z3280 32) 48),Z4446⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4778,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1424 32),(R (R Z7646 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2509 113),Z3697⟩,⟨⟨Z504,(R (R (R Z6971 u21 21) u85 85) u89 89),Z504,Z504⟩,(R u96 Z1645 96),(R Z2808 u51 51),Z3886⟩,⟨⟨(R u111 (R u75 Z768 75) 111),Z7167,(R u111 (R u75 Z768 75) 111),(R u111 (R u75 Z768 75) 111)⟩,(R u54 Z1934 54),Z3054,Z4258⟩,⟨⟨Z1181,Z7488,Z1181,Z1181⟩,(R Z2210 u47 47),Z3395,Z4534⟩⟩,⟨⟨⟨Z283,Z5044,Z283,Z283⟩,⟨Z1485,(R (R Z7665 u21 21) u85 85),Z1485,Z1485⟩,Z2645,Z3760⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z7049,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,Z1752,(R (R (R Z2887 u104 104) u118 118) u128 128),Z4052⟩,⟨⟨(R Z930 u66 66),(R (R Z7228 u21 21) u85 85),(R Z930 u66 66),(R Z930 u66 66)⟩,(R Z2002 u47 47),Z3135,Z4334⟩,⟨⟨(R u32 Z1212 32),Z7528,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u48 Z2253 48),Z3456,Z4586⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5746,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1547 96),(R (R Z7687 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2678 u115 115),Z3821⟩,⟨⟨Z652,Z7099,Z652,Z652⟩,Z1818,(R (R Z2970 u50 50) u57 57),Z4138⟩,⟨⟨Z996,Z7404,Z996,Z996⟩,(R u48 Z2041 48),Z3211,Z4394⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7577 u21 21) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u111 Z2335 111),Z3542,Z4642⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z4718,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R Z1357 u89 89),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u112 (R u111 Z2432 111) 112),Z3644⟩,⟨⟨(R u68 Z391 68),(R (R Z6485 u21 21) u85 85),(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u96 Z1601 96),Z7775,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u54 (R Z2755 u50 50) 54),Z3870⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R Z7126 u89 89),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,Z1899,(R (R Z3020 u51 51) u57 57),Z4222⟩,⟨⟨(R Z1116 u21 21),(R Z7443 u89 89),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2162,Z3322,Z4462⟩⟩,⟨⟨⟨Z261,Z4910,Z261,Z261⟩,⟨(R u96 Z1440 96),(R (R Z7651 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u113 Z2517 113),Z3704⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6975 u21 21) u85 85),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2822,Z3986⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7193,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1957,(R Z3100 u128 128),Z4282⟩,⟨⟨Z1193,(R (R Z7502 u21 21) u85 85),Z1193,Z1193⟩,(R u111 Z2226 111),Z3417,Z4546⟩⟩,⟨⟨⟨Z293,Z5063,Z293,Z293⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z7670 u21 21) u85 85),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R (R Z2649 u50 50) u51 51),Z3765⟩,⟨⟨(R u68 Z605 68),(R (R Z7070 u21 21) u85 85),(R u68 Z605 68),(R u68 Z605 68)⟩,(R Z1763 u66 66),(R u113 Z2921 113),Z4070⟩,⟨⟨Z936,(R (R Z7232 u21 21) u85 85),Z936,Z936⟩,(R u111 Z2017 111),Z3153,Z4346⟩,⟨⟨(R u32 Z1221 32),Z7545,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2261 48),Z3464,Z4602⟩⟩,⟨⟨⟨Z330,(R (R Z6121 u21 21) u85 85),Z330,Z330⟩,⟨(R u96 Z1557 96),(R Z7701 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u54 (R u49 Z2686 49) 54),Z3831⟩,⟨⟨Z659,(R (R Z7108 u21 21) u85 85),Z659,Z659⟩,Z1826,Z2984,Z4158⟩,⟨⟨Z1017,Z7415,Z1017,Z1017⟩,Z2084,(R Z3234 u47 47),Z4404⟩,⟨⟨Z1309,Z7588,Z1309,Z1309⟩,Z2339,Z3559,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z4733,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨Z1375,(R (R (R Z7637 u21 21) u85 85) u89 89),Z1375,Z1375⟩,(R u112 (R u111 Z2436 111) 112),Z3661⟩,⟨⟨(R (R Z481 u2 2) u9 9),(R (R Z6889 u21 21) u85 85),(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,(R u96 Z1605 96),Z2787,Z3876⟩,⟨⟨(R (R Z747 u11 11) u47 47),Z7145,(R (R Z747 u11 11) u47 47),(R (R Z747 u11 11) u47 47)⟩,Z1922,Z3031,Z4230⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z7453,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2182,Z3335,Z4490⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4921,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),(R (R Z7656 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u113 Z2550 113),Z3719⟩,⟨⟨(R u75 Z557 75),(R (R Z6980 u21 21) u85 85),(R u75 Z557 75),(R u75 Z557 75)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2835 u115 115),Z4002⟩,⟨⟨Z883,Z7206,Z883,Z883⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3105,Z4296⟩,⟨⟨(R Z1197 u85 85),(R (R Z7506 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u75 Z2231 75),Z3437,Z4560⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5089,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1519,(R (R Z7675 u21 21) u85 85),Z1519,Z1519⟩,Z2665,Z3773⟩,⟨⟨Z628,Z7076,Z628,Z628⟩,(R u3 Z1774 3),(R u113 Z2933 113),Z4092⟩,⟨⟨(R Z984 u115 115),(R (R Z7237 u21 21) u85 85),(R Z984 u115 115),(R Z984 u115 115)⟩,(R u111 Z2021 111),(R u54 Z3163 54),Z4366⟩,⟨⟨(R u96 Z1236 96),(R (R Z7568 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2313,Z3491,Z4618⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R Z6401 u21 21) u85 85),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1561 96),Z7734,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u49 Z2698 49),Z3848⟩,⟨⟨(R Z670 u73 73),(R (R Z7112 u21 21) u85 85),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u68 Z1848 68),Z2991,Z4178⟩,⟨⟨Z1022,(R (R Z7424 u21 21) u85 85),Z1022,Z1022⟩,Z2110,(R u111 Z3249 111),Z4418⟩,⟨⟨Z1317,Z7594,Z1317,Z1317⟩,(R u48 Z2350 48),Z3595,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z4745,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u75 Z1405 75),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,(R u48 (R Z2471 u47 47) 48),Z3668⟩,⟨⟨(R Z485 u2 2),(R (R Z6934 u21 21) u85 85),(R Z485 u2 2),(R Z485 u2 2)⟩,(R u32 Z1631 32),Z2795,Z3882⟩,⟨⟨(R u111 (R u75 Z763 75) 111),Z7154,(R u111 (R u75 Z763 75) 111),(R u111 (R u75 Z763 75) 111)⟩,(R u54 Z1927 54),(R Z3047 u115 115),Z4242⟩,⟨⟨Z1148,Z7477,Z1148,Z1148⟩,(R Z2187 u110 110),Z3375,Z4522⟩⟩,⟨⟨⟨Z276,Z4932,Z276,Z276⟩,⟨(R u96 Z1457 96),(R (R Z7660 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2557 113),Z3737⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z7042 u89 89),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u54 Z2841 54),Z4022⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7217,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1990,(R Z3126 u57 57),Z4314⟩,⟨⟨(R u32 Z1203 32),(R (R Z7511 u21 21) u85 85),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2243 48),Z3447,Z4572⟩⟩,⟨⟨⟨Z309,Z5176,Z309,Z309⟩,⟨(R u32 Z1530 32),(R (R Z7683 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,Z2673,Z3799⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7083 u21 21) u85 85),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R Z1812 u115 115),Z2959,Z4122⟩,⟨⟨Z989,Z7269,Z989,Z989⟩,(R u48 Z2032 48),(R (R Z3206 u118 118) u128 128),Z4382⟩,⟨⟨(R u96 Z1244 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2319 u47 47),Z3510,Z4632⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z6457 u21 21) u85 85),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1575 32),Z7744,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2731 u85 85) u118 118),Z3854⟩,⟨⟨Z697,(R (R Z7117 u21 21) u85 85),Z697,Z697⟩,Z1871,Z2996,Z4194⟩,⟨⟨(R u68 Z1029 68),(R (R Z7428 u21 21) u85 85),(R u68 Z1029 68),(R u68 Z1029 68)⟩,(R Z2135 u73 73),(R u111 Z3254 111),Z4438⟩,⟨⟨Z1349,Z7601,Z1349,Z1349⟩,(R u48 Z2361 48),Z3618,Z4682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25426 ok25426)
